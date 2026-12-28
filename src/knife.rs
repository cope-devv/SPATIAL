use mod_api::{BlockEntityDrawContext, ModelPart, WorldDepth, WorldLine, WorldQuad};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Karambit,
    Butterfly,
    Bayonet,
}

struct Anim {
    drawn: Option<(Instant, Kind)>,
    deploy: Option<Instant>,
    inspect: Option<Instant>,
    swing: f32,
    variant: usize,
    struck: Option<Instant>,
}

static ANIM: Mutex<Anim> = Mutex::new(Anim { drawn: None, deploy: None, inspect: None, swing: 0.0, variant: 0, struck: None });
static CLOCK: Mutex<Option<Instant>> = Mutex::new(None);

pub fn hide() {
    let mut anim = ANIM.lock().unwrap_or_else(|e| e.into_inner());
    anim.drawn = None;
    anim.inspect = None;
    anim.struck = None;
}

pub fn inspect() {
    let mut anim = ANIM.lock().unwrap_or_else(|e| e.into_inner());
    if anim.drawn.is_some_and(|(at, _)| at.elapsed().as_secs_f32() < 0.3) {
        anim.inspect = Some(Instant::now());
    }
}

type V = [f32; 3];
fn add(a: V, b: V) -> V { [a[0] + b[0], a[1] + b[1], a[2] + b[2]] }
fn sub(a: V, b: V) -> V { [a[0] - b[0], a[1] - b[1], a[2] - b[2]] }
fn mul(a: V, k: f32) -> V { [a[0] * k, a[1] * k, a[2] * k] }
fn dot(a: V, b: V) -> f32 { a[0] * b[0] + a[1] * b[1] + a[2] * b[2] }
fn cross(a: V, b: V) -> V {
    [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
}
fn unit(a: V) -> V { mul(a, 1.0 / dot(a, a).sqrt().max(0.000001)) }

#[derive(Clone, Copy)]
struct Pose {
    x: V,
    y: V,
    z: V,
    at: V,
}

impl Pose {
    fn shift(at: V) -> Pose {
        Pose { x: [1.0, 0.0, 0.0], y: [0.0, 1.0, 0.0], z: [0.0, 0.0, 1.0], at }
    }
    fn scaled(k: f32) -> Pose {
        Pose { x: [k, 0.0, 0.0], y: [0.0, k, 0.0], z: [0.0, 0.0, k], at: [0.0; 3] }
    }
    fn turn(axis: usize, degrees: f32) -> Pose {
        let (s, c) = degrees.to_radians().sin_cos();
        let mut p = Pose::shift([0.0; 3]);
        match axis {
            0 => { p.y = [0.0, c, s]; p.z = [0.0, -s, c]; }
            1 => { p.x = [c, 0.0, -s]; p.z = [s, 0.0, c]; }
            _ => { p.x = [c, s, 0.0]; p.y = [-s, c, 0.0]; }
        }
        p
    }
    fn spin(self, p: V) -> V { add(add(mul(self.x, p[0]), mul(self.y, p[1])), mul(self.z, p[2])) }
    fn point(self, p: V) -> V { add(self.spin(p), self.at) }
    fn then(self, o: Pose) -> Pose {
        Pose { x: self.spin(o.x), y: self.spin(o.y), z: self.spin(o.z), at: self.point(o.at) }
    }
    fn around(pivot: V, axis: usize, degrees: f32) -> Pose {
        Pose::shift(pivot).then(Pose::turn(axis, degrees)).then(Pose::shift(mul(pivot, -1.0)))
    }
}

struct Brush<'a> {
    draw: &'a mut dyn BlockEntityDrawContext,
    faces: Vec<[V; 4]>,
    mirror: bool,
}

#[derive(Clone, Copy)]
struct Paint {
    color: V,
    shine: f32,
}

const fn matte(r: f32, g: f32, b: f32) -> Paint { Paint { color: [r, g, b], shine: 0.08 } }
const fn metal(r: f32, g: f32, b: f32) -> Paint { Paint { color: [r, g, b], shine: 0.75 } }
const GRIP: Paint = matte(26.0, 26.0, 30.0);
const GRIP_LIGHT: Paint = matte(48.0, 48.0, 54.0);
const STEEL: Paint = metal(176.0, 182.0, 192.0);
const DARK_STEEL: Paint = metal(78.0, 82.0, 92.0);

impl Brush<'_> {
    fn face(&mut self, mut c: [V; 4], _paint: Paint) {
        if self.mirror {
            c = c.map(|p| [-p[0], p[1], p[2]]);
        }
        self.faces.push(c);
    }

    fn solid(&mut self, a: [V; 4], b: [V; 4], paint: Paint) {
        self.face(a, paint);
        self.face(b, paint);
        for i in 0..4 {
            let j = (i + 1) % 4;
            self.face([a[i], a[j], b[j], b[i]], paint);
        }
    }

    fn block(&mut self, pose: Pose, low: V, high: V, paint: Paint) {
        let end = |y: f32| [[low[0], y, low[2]], [high[0], y, low[2]], [high[0], y, high[2]], [low[0], y, high[2]]]
            .map(|p| pose.point(p));
        self.solid(end(low[1]), end(high[1]), paint);
    }

    fn ring(&mut self, pose: Pose, parts: usize, centre: [f32; 2], inner: f32, outer: f32, half: f32, paint: Paint) {
        for i in 0..parts {
            let end = |n: usize| {
                let (s, c) = (n as f32 * std::f32::consts::TAU / parts as f32).sin_cos();
                let p = |r: f32, z: f32| pose.point([centre[0] + c * r, centre[1] + s * r, z]);
                [p(inner, -half), p(outer, -half), p(outer, half), p(inner, half)]
            };
            let (a, b) = (end(i), end(i + 1));
            for side in 0..4 {
                let next = (side + 1) % 4;
                self.face([a[side], a[next], b[next], b[side]], paint);
            }
        }
    }

    fn bar(&mut self, pose: Pose, slices: &[[f32; 4]], paint: Paint) {
        let ring = |[y, x, w, d]: [f32; 4]| {
            [[-1.0, -0.55], [-0.6, -1.0], [0.6, -1.0], [1.0, -0.55], [1.0, 0.55], [0.6, 1.0], [-0.6, 1.0], [-1.0, 0.55]]
                .map(|[a, b]: [f32; 2]| pose.point([x + a * w, y, b * d]))
        };
        for pair in slices.windows(2) {
            let (a, b) = (ring(pair[0]), ring(pair[1]));
            for i in 0..8 {
                let j = (i + 1) % 8;
                self.face([a[i], a[j], b[j], b[i]], paint);
            }
        }
        for end in [slices.first(), slices.last()].into_iter().flatten() {
            let r = ring(*end);
            self.face([r[0], r[1], r[2], r[3]], paint);
            self.face([r[0], r[3], r[4], r[7]], paint);
            self.face([r[4], r[5], r[6], r[7]], paint);
        }
    }

    fn screw(&mut self, pose: Pose, at: [f32; 2], half: f32) {
        for z in [-half, half] {
            let p = pose.then(Pose::shift([0.0, 0.0, z]));
            self.ring(p, 6, at, 0.0015, 0.0065, 0.0016, STEEL);
        }
    }

    fn blade(&mut self, pose: Pose, stations: &[[[f32; 2]; 3]], finish: &dyn Fn(f32) -> Paint) {
        const HALF: f32 = 0.0075;
        const STEPS: usize = 3;
        let last = stations.len() - 1;
        let mut smooth = Vec::with_capacity(last * STEPS + 1);
        for i in 0..last {
            for step in 0..STEPS {
                let t = step as f32 / STEPS as f32;
                let at = |n: usize, k: usize, c: usize| stations[n][k][c];
                let point = |k: usize, c: usize| {
                    let (a, b) = (at(i.saturating_sub(1), k, c), at(i, k, c));
                    let (d, e) = (at(i + 1, k, c), at((i + 2).min(last), k, c));
                    0.5 * (2.0 * b + (d - a) * t + (2.0 * a - 5.0 * b + 4.0 * d - e) * t * t
                        + (3.0 * b - a - 3.0 * d + e) * t * t * t)
                };
                smooth.push([0, 1, 2].map(|k| [point(k, 0), point(k, 1)]));
            }
        }
        smooth.push(stations[last]);
        let count = smooth.len() - 1;
        for (i, pair) in smooth.windows(2).enumerate() {
            let t = (i as f32 + 0.5) / count as f32;
            let base = finish(t);
            let tone = |k: f32, lift: f32, shine: f32| Paint { color: base.color.map(|v| (v * k + lift).min(255.0)), shine };
            let p = |s: usize, k: usize, m: f32, z: f32| {
                let (a, b) = (pair[s][k], pair[s][(k + 1).min(2)]);
                pose.point([a[0] + (b[0] - a[0]) * m, a[1] + (b[1] - a[1]) * m, z])
            };
            for side in [-1.0f32, 1.0] {
                let strip = |brush: &mut Self, k: usize, from: (f32, f32), to: (f32, f32), paint: Paint| {
                    brush.face([p(0, k, from.0, from.1 * side), p(0, k, to.0, to.1 * side),
                        p(1, k, to.0, to.1 * side), p(1, k, from.0, from.1 * side)], paint);
                };
                strip(self, 0, (0.0, HALF * 0.72), (0.5, HALF), tone(0.70, 0.0, 0.6));
                strip(self, 0, (0.5, HALF), (1.0, HALF), tone(0.88, 0.0, 0.85));
                strip(self, 1, (0.0, HALF), (0.72, HALF * 0.3), tone(1.18, 14.0, 0.95));
                strip(self, 1, (0.72, HALF * 0.3), (1.0, 0.0), tone(1.45, 48.0, 1.0));
                if t > 0.08 && t < 0.58 {
                    strip(self, 0, (0.34, HALF * 1.1), (0.44, HALF * 1.12), tone(1.25, 20.0, 0.9));
                    strip(self, 0, (0.44, HALF * 1.12), (0.68, HALF * 1.1), tone(0.48, 0.0, 0.3));
                }
            }
            self.face([p(0, 0, 0.0, -HALF * 0.72), p(0, 0, 0.0, HALF * 0.72),
                p(1, 0, 0.0, HALF * 0.72), p(1, 0, 0.0, -HALF * 0.72)], tone(0.7, 0.0, 0.5));
        }
    }
}

fn track(t: f32, keys: &[(f32, f32)]) -> f32 {
    for pair in keys.windows(2) {
        let ((a, from), (b, to)) = (pair[0], pair[1]);
        if t < b {
            let x = ((t - a) / (b - a)).clamp(0.0, 1.0);
            return from + (to - from) * x * x * (3.0 - 2.0 * x);
        }
    }
    keys.last().map_or(0.0, |k| k.1)
}

pub struct Hand {
    pub kind: Kind,
    pub tint: Option<u32>,
    pub swing: f32,
    pub equip: f32,
    pub left: bool,
    pub light: u32,
    pub arm: Option<(ModelPart, String, bool)>,
}

const SWING_SECONDS: f32 = 0.55;
// Every knife has three or four swings; twelve keeps both cycles even.
const VARIANTS: usize = 12;

#[derive(Clone, Copy)]
enum Cut {
    Forehand,
    Backhand,
    Stab,
    Chop,
    Uppercut,
    Spin,
    Fan,
    Toss,
}

#[derive(Clone, Copy, Default)]
struct Move {
    shift: V,
    turns: V,
    flick: f32,
    air: f32,
}

fn swing_move(kind: Kind, variant: usize, p: f32) -> Move {
    if !(0.0..1.0).contains(&p) {
        return Move::default();
    }
    let cuts: &[Cut] = match kind {
        Kind::Karambit => &[Cut::Forehand, Cut::Uppercut, Cut::Spin],
        Kind::Butterfly => &[Cut::Stab, Cut::Fan, Cut::Backhand],
        Kind::Bayonet => &[Cut::Forehand, Cut::Chop, Cut::Toss, Cut::Stab],
    };
    let cut = cuts[variant % cuts.len()];
    const REST: [f32; 6] = [0.0; 6];
    let keys: &[(f32, [f32; 6])] = match cut {
        Cut::Forehand => &[(0.0, REST),
            (0.20, [0.16, 0.08, 0.06, 10.0, 50.0, -75.0]),
            (0.36, [-0.30, 0.01, -0.22, -60.0, -10.0, 95.0]),
            (0.52, [-0.58, -0.10, -0.06, -40.0, -55.0, 150.0]),
            (0.74, [-0.22, -0.08, 0.02, -10.0, -20.0, 60.0]),
            (1.0, REST)],
        Cut::Backhand => &[(0.0, REST),
            (0.20, [-0.40, 0.06, 0.02, -20.0, -70.0, 125.0]),
            (0.36, [-0.14, 0.07, -0.24, -70.0, 15.0, 0.0]),
            (0.52, [0.22, 0.05, -0.06, -30.0, 65.0, -105.0]),
            (0.74, [0.08, -0.04, 0.02, -5.0, 20.0, -35.0]),
            (1.0, REST)],
        Cut::Stab => &[(0.0, REST),
            (0.24, [0.12, -0.02, 0.20, -60.0, 15.0, -30.0]),
            (0.38, [-0.28, 0.10, -0.46, -80.0, 30.0, 35.0]),
            (0.52, [-0.24, 0.08, -0.36, -74.0, 45.0, 60.0]),
            (0.66, [-0.27, 0.09, -0.44, -80.0, 30.0, -20.0]),
            (1.0, REST)],
        Cut::Chop => &[(0.0, REST),
            (0.24, [-0.02, 0.26, 0.0, 48.0, 0.0, -25.0]),
            (0.40, [-0.22, 0.02, -0.34, -72.0, 0.0, 25.0]),
            (0.54, [-0.26, -0.18, -0.34, -102.0, 0.0, 40.0]),
            (0.72, [-0.14, -0.10, -0.14, -60.0, 0.0, 20.0]),
            (1.0, REST)],
        Cut::Uppercut => &[(0.0, REST),
            (0.22, [0.04, -0.18, 0.03, -130.0, -25.0, -40.0]),
            (0.38, [-0.24, 0.05, -0.26, -45.0, 0.0, 45.0]),
            (0.54, [-0.20, 0.28, -0.08, 65.0, 30.0, 65.0]),
            (0.76, [-0.06, 0.12, 0.0, 25.0, 10.0, 25.0]),
            (1.0, REST)],
        Cut::Spin => &[(0.0, REST),
            (0.20, [0.08, 0.07, 0.0, -20.0, 0.0, -45.0]),
            (0.40, [-0.22, 0.08, -0.18, -40.0, -20.0, 70.0]),
            (0.60, [-0.34, 0.02, -0.08, -25.0, 0.0, 80.0]),
            (1.0, REST)],
        Cut::Fan => &[(0.0, REST),
            (0.22, [-0.10, 0.10, -0.06, -15.0, 20.0, 20.0]),
            (0.45, [-0.24, 0.12, -0.16, -35.0, -15.0, 55.0]),
            (0.68, [-0.14, 0.05, -0.12, -30.0, 25.0, -20.0]),
            (1.0, REST)],
        Cut::Toss => &[(0.0, REST),
            (0.14, [-0.06, -0.08, -0.04, -20.0, 0.0, 10.0]),
            (0.34, [-0.18, 0.10, -0.12, -5.0, 10.0, 35.0]),
            (0.66, [-0.20, 0.08, -0.14, -10.0, 10.0, 35.0]),
            (0.82, [-0.18, -0.04, -0.20, -55.0, 0.0, 50.0]),
            (1.0, REST)],
    };
    let mut pose = [0.0; 6];
    let mut points = [(0.0, 0.0); 8];
    for (i, value) in pose.iter_mut().enumerate() {
        for (slot, (time, key)) in points.iter_mut().zip(keys) {
            *slot = (*time, key[i]);
        }
        *value = flow(p, &points[..keys.len()]);
    }
    let flick = match cut {
        Cut::Spin => track(p, &[(0.08, 0.0), (0.82, 1.0)]),
        Cut::Fan => track(p, &[(0.06, 0.0), (0.88, 1.0)]),
        _ => 0.0,
    };
    let air = if matches!(cut, Cut::Toss) { ((p - 0.16) / 0.62).clamp(0.0, 1.0) } else { 0.0 };
    Move { shift: [pose[0], pose[1], pose[2]], turns: [pose[3], pose[4], pose[5]], flick, air }
}

fn arc(air: f32) -> f32 {
    4.0 * air * (1.0 - air)
}

const REST_AT: V = [0.40, -0.20, -0.68];
const SHOWN_AT: V = [0.16, -0.10, -0.60];
const BUTTERFLY_PIVOT: V = [0.0, 0.072, 0.0];
const BAYONET_CENTRE: V = [0.0, 0.08, 0.0];
const DEPLOY_SECONDS: f32 = 0.75;

fn inspect_length(kind: Kind) -> f32 {
    match kind {
        Kind::Karambit | Kind::Bayonet => 5.2,
        Kind::Butterfly => 5.4,
    }
}

#[derive(Clone, Copy)]
struct Moment {
    swung: f32,
    inspect: f32,
    deploy: f32,
    variant: usize,
}

impl Moment {
    fn earlier(self, kind: Kind, seconds: f32) -> Option<Moment> {
        let mut m = self;
        let mut moving = false;
        if self.swung < 1.0 {
            m.swung -= seconds / SWING_SECONDS;
            if m.swung < 0.0 { return None; }
            moving = true;
        }
        if self.inspect < inspect_length(kind) {
            m.inspect -= seconds;
            if m.inspect < 0.0 { return None; }
            moving = true;
        }
        if self.deploy < DEPLOY_SECONDS {
            m.deploy -= seconds;
            if m.deploy < 0.0 { return None; }
            moving = true;
        }
        moving.then_some(m)
    }
}

struct Rig {
    wrist: Pose,
    knife: Pose,
    blade: Pose,
    loose: Pose,
    shift: V,
    hold: f32,
}

fn rig(kind: Kind, m: Moment, time: f32) -> Rig {
    let length = inspect_length(kind);
    let t = m.inspect;
    let looking = t < length;
    let lift = if looking { track(t, &[(0.0, 0.0), (0.45, 1.0), (length - 0.45, 1.0), (length, 0.0)]) } else { 0.0 };
    let swing = swing_move(kind, m.variant, m.swung);
    let [mut turn_x, turn_y, mut turn_z] = swing.turns;

    let mut at = add(REST_AT, mul(sub(SHOWN_AT, REST_AT), lift));
    at = add(at, swing.shift);
    at[1] += (time * 1.7).sin() * 0.004;
    at[0] += (time * 0.9).sin() * 0.002;
    at[1] -= track(m.deploy, &[(0.0, 0.30), (0.3, -0.03), (0.5, 0.0)]);

    if looking {
        match kind {
            Kind::Karambit => turn_x += flow(t, &[(0.0, 0.0), (2.2, 0.0), (2.7, -55.0), (3.2, -50.0), (3.6, 0.0), (length, 0.0)]),
            Kind::Butterfly => turn_z += flow(t, &[(0.0, 0.0), (0.4, 0.0), (0.9, 14.0), (1.5, -12.0), (2.1, 16.0), (2.8, -8.0), (3.3, 0.0), (length, 0.0)]),
            Kind::Bayonet => turn_x += flow(t, &[(0.0, 0.0), (0.5, 12.0), (1.3, -8.0), (2.2, 6.0), (3.0, 0.0), (length, 0.0)]),
        }
        at[1] += flow(t, &[(0.0, 0.0), (4.15, 0.0), (4.3, -0.04), (4.55, 0.008), (4.8, 0.0), (length, 0.0)]);
    }

    let wrist = Pose::shift(at)
        .then(Pose::turn(2, 6.0 + turn_z + lift * 52.0))
        .then(Pose::turn(0, -20.0 + turn_x + lift * 18.0))
        .then(Pose::turn(1, -25.0 + turn_y + lift * 25.0))
        .then(Pose::scaled(1.3));

    let mut toss = 0.17 * arc(swing.air);
    let mut roll = 0.0;
    match kind {
        Kind::Karambit => {
            let mut spin = track(m.deploy, &[(0.0, -720.0), (0.6, 0.0)]) + swing.flick * 720.0;
            let mut flip = 0.0;
            if looking {
                roll = flow(t, &[(0.0, 0.0), (0.7, 0.0), (1.0, -40.0), (1.45, -25.0), (1.85, 165.0), (2.15, 190.0), (2.5, 0.0), (length, 0.0)]);
                spin += flow(t, &[(0.0, 0.0), (0.15, -50.0), (0.75, 720.0), (1.0, 755.0), (1.2, 720.0), (2.2, 720.0),
                    (2.45, 680.0), (3.0, 1440.0), (3.4, 2190.0), (3.6, 2160.0), (4.45, 2160.0), (4.65, 2110.0), (5.0, 2545.0), (length, 2520.0)]);
                let air = ((t - 3.55) / 0.8).clamp(0.0, 1.0);
                toss += 0.22 * arc(air);
                flip = -720.0 * air;
            }
            let knife = wrist
                .then(Pose::shift([0.0, toss, 0.0]))
                .then(Pose::around([-0.04, -0.06, 0.0], 2, flip))
                .then(Pose::around(KARAMBIT_RING, 2, spin))
                .then(Pose::turn(1, roll));
            let ringed = if looking {
                track(t, &[(0.0, 0.0), (0.15, 1.0), (1.1, 1.0), (1.35, 0.0), (2.15, 0.0), (2.4, 1.0), (3.4, 1.0), (3.6, 0.0),
                    (4.5, 0.0), (4.65, 1.0), (4.95, 1.0), (5.2, 0.0)])
            } else {
                (swing.flick * std::f32::consts::PI).sin()
            };
            let hold = 0.10 * ringed.max(track(m.deploy, &[(0.0, 1.0), (0.5, 1.0), (0.68, 0.0)]));
            Rig { wrist, knife, blade: knife, loose: knife, shift: swing.shift, hold }
        }
        Kind::Butterfly => {
            let mut blade = flow(m.deploy, &[(0.0, 180.0), (0.14, 180.0), (0.44, -12.0), (0.62, 0.0)]) - swing.flick * 360.0;
            let mut loose = flow(m.deploy, &[(0.0, 0.0), (0.22, -180.0), (0.38, -225.0), (0.62, -360.0)])
                - swing.flick * 720.0;
            let mut flip = -360.0 * swing.air;
            if looking {
                blade += track(t, &[(0.5, 0.0), (0.8, 180.0), (1.05, 180.0), (1.3, 0.0), (1.55, 180.0), (1.8, 0.0),
                    (2.0, 0.0), (2.35, -180.0), (2.7, -180.0), (3.0, 0.0), (4.35, 0.0), (4.6, 180.0), (4.95, 360.0)]);
                loose += flow(t, &[(0.0, 0.0), (0.35, 30.0), (0.65, -180.0), (0.95, -360.0), (1.2, -540.0), (1.45, -720.0),
                    (1.7, -900.0), (1.95, -1080.0), (2.35, -1120.0), (2.65, -1260.0), (2.95, -1440.0), (4.35, -1440.0),
                    (4.7, -1660.0), (5.05, -1800.0), (length, -1800.0)]);
                let air = ((t - 3.15) / 1.0).clamp(0.0, 1.0);
                toss += 0.25 * arc(air);
                flip += -1080.0 * air;
                roll = flow(t, &[(0.0, 0.0), (0.6, -35.0), (1.2, 30.0), (1.8, -35.0), (2.3, 60.0), (2.9, 0.0),
                    (4.35, 0.0), (4.7, -45.0), (5.1, 10.0), (length, 0.0)]);
            }
            let knife = wrist
                .then(Pose::shift([0.0, toss, 0.0]))
                .then(Pose::around(BUTTERFLY_PIVOT, 2, flip))
                .then(Pose::turn(1, roll));
            Rig {
                wrist,
                knife,
                blade: knife.then(Pose::around(BUTTERFLY_PIVOT, 2, blade)),
                loose: knife.then(Pose::around(BUTTERFLY_PIVOT, 2, loose)),
                shift: swing.shift,
                hold: -0.065,
            }
        }
        Kind::Bayonet => {
            let mut spin = track(m.deploy, &[(0.0, -360.0), (0.45, 14.0), (0.65, 0.0)]);
            let mut flip = -360.0 * swing.air;
            let mut tilt = 0.0;
            if looking {
                spin += flow(t, &[(0.0, 0.0), (0.2, 45.0), (0.9, -720.0), (1.15, -745.0), (1.35, -720.0), (4.2, -720.0),
                    (4.45, -680.0), (4.7, -905.0), (4.85, -895.0), (5.05, -1080.0), (length, -1080.0)]);
                roll = flow(t, &[(0.0, 0.0), (1.2, 0.0), (1.6, -60.0), (2.0, -40.0), (2.45, 165.0), (2.75, 190.0), (3.05, 0.0), (length, 0.0)]);
                tilt = flow(t, &[(0.0, 0.0), (1.2, 0.0), (1.7, 18.0), (2.2, -10.0), (2.6, 16.0), (3.0, 0.0), (length, 0.0)]);
                let air = ((t - 3.05) / 1.05).clamp(0.0, 1.0);
                toss += 0.26 * arc(air);
                flip += 1080.0 * air;
            }
            let knife = wrist
                .then(Pose::shift([0.0, toss, 0.0]))
                .then(Pose::around(BAYONET_CENTRE, 2, spin + tilt + flip))
                .then(Pose::turn(1, roll));
            Rig { wrist, knife, blade: knife, loose: knife, shift: swing.shift, hold: -0.038 }
        }
    }
}

const TRAIL_SAMPLES: usize = 14;
const TRAIL_STEP: f32 = 0.013;

type Sample = [V; BLADE_POINTS];

fn trail(kind: Kind, moment: Moment, time: f32, side: f32, points: Sample, loose: bool) -> Vec<(Sample, f32)> {
    let mut places: Vec<Sample> = Vec::with_capacity(TRAIL_SAMPLES);
    for i in 0..TRAIL_SAMPLES {
        let back = i as f32 * TRAIL_STEP;
        let Some(m) = moment.earlier(kind, back) else { break };
        let rig = rig(kind, m, time - back);
        let pose = if loose { rig.loose } else { rig.blade };
        places.push(points.map(|v| {
            let q = pose.point(v);
            [q[0] * side, q[1], q[2]]
        }));
    }
    let mut streak = Vec::with_capacity(places.len());
    for (i, pair) in places.windows(2).enumerate() {
        let moved = sub(pair[0][BLADE_POINTS - 1], pair[1][BLADE_POINTS - 1]);
        let speed = dot(moved, moved).sqrt() / TRAIL_STEP;
        let strength = ((speed - 1.3) / 1.8).clamp(0.0, 1.0) * (1.0 - i as f32 / TRAIL_SAMPLES as f32);
        streak.push((pair[0], strength));
    }
    if let Some(last) = places.last() {
        if places.len() > 1 {
            streak.push((*last, 0.0));
        }
    }
    streak
}

fn flow(t: f32, keys: &[(f32, f32)]) -> f32 {
    let last = keys.len() - 1;
    for i in 0..last {
        let ((a, from), (b, to)) = (keys[i], keys[i + 1]);
        if t < b {
            let x = ((t - a) / (b - a)).clamp(0.0, 1.0);
            let slope = |n: usize| {
                if n == 0 || n == last { return 0.0; }
                (keys[n + 1].1 - keys[n - 1].1) / (keys[n + 1].0 - keys[n - 1].0) * (b - a)
            };
            let (m, n) = (slope(i), slope(i + 1));
            let (x2, x3) = (x * x, x * x * x);
            return from * (2.0 * x3 - 3.0 * x2 + 1.0) + m * (x3 - 2.0 * x2 + x)
                + to * (3.0 * x2 - 2.0 * x3) + n * (x3 - x2);
        }
    }
    keys[last].1
}

pub struct Glass {
    faces: Vec<[V; 4]>,
    streaks: Vec<Vec<([V; BLADE_POINTS], f32)>>,
}

static GLASS: Mutex<Vec<Glass>> = Mutex::new(Vec::new());

pub fn submit(glass: Glass) {
    let mut frame = GLASS.lock().unwrap_or_else(|e| e.into_inner());
    if frame.len() >= 2 {
        frame.remove(0);
    }
    frame.push(glass);
}

pub fn world(place: &dyn Fn([f32; 3]) -> [f64; 3], glow: f64,
    lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
    let frame = std::mem::take(&mut *GLASS.lock().unwrap_or_else(|e| e.into_inner()));
    for glass in &frame {
        draw_glass(glass, place, glow, lines, quads);
    }
}

fn draw_glass(glass: &Glass, place: &dyn Fn([f32; 3]) -> [f64; 3], glow: f64,
    lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
    let depth = WorldDepth::ThroughWalls;
    type Key = [i32; 3];
    let key = |p: V| p.map(|v| (v * 4000.0).round() as i32);
    let mut edges: BTreeMap<(Key, Key), (V, V, V, bool)> = BTreeMap::new();
    for c in &glass.faces {
        let normal = unit(cross(sub(c[2], c[0]), sub(c[3], c[1])));
        let (shade, strength) = if normal[2].abs() > 0.7 {
            (245.0, 0.66)
        } else if normal[1].abs() > 0.7 {
            (245.0, 0.78)
        } else {
            (215.0, 0.58)
        };
        quads.push(WorldQuad::new(c.map(place), crate::theme::shade(shade, glow * strength * 0.45), depth));
        for i in 0..4 {
            let (a, b) = (c[i], c[(i + 1) % 4]);
            let (ka, kb) = (key(a), key(b));
            if ka == kb {
                continue;
            }
            edges.entry(if ka < kb { (ka, kb) } else { (kb, ka) })
                .and_modify(|edge| edge.3 |= dot(edge.2, normal).abs() > 0.96)
                .or_insert((a, b, normal, false));
        }
    }
    let length = |(a, b): &(V, V)| dot(sub(*b, *a), sub(*b, *a));
    let mut shown: Vec<(V, V)> = edges.into_values().filter(|e| !e.3).map(|e| (e.0, e.1))
        .filter(|e| length(e) > 0.005 * 0.005).collect();
    shown.sort_by(|a, b| length(b).total_cmp(&length(a)));
    for edge in shown {
        let long = length(&edge) > 0.03 * 0.03;
        let (a, b) = (place(edge.0), place(edge.1));
        lines.push(WorldLine::new(a, b, crate::theme::shade(255.0, glow), 1.3, depth));
        if long {
            lines.push(WorldLine::new(a, b, crate::theme::shade(255.0, glow * 0.14), 5.0, depth));
        }
    }
    for streak in &glass.streaks {
        for pair in streak.windows(2) {
            let ((now, strength), (before, _)) = (pair[0], pair[1]);
            if strength < 0.02 {
                continue;
            }
            let strength = f64::from(strength);
            let parts = BLADE_POINTS - 1;
            for i in 0..parts {
                let outer = 0.5 + 0.5 * (i + 1) as f64 / parts as f64;
                quads.push(WorldQuad::new([now[i], now[i + 1], before[i + 1], before[i]].map(place),
                    crate::theme::shade(245.0, glow * 0.5 * strength * outer), depth));
            }
            let (a, b) = (place(now[parts]), place(before[parts]));
            lines.push(WorldLine::new(a, b, crate::theme::shade(255.0, glow * strength), 2.5, depth));
            lines.push(WorldLine::new(a, b, crate::theme::shade(255.0, glow * 0.2 * strength), 10.0, depth));
            lines.push(WorldLine::new(place(now[0]), place(before[0]),
                crate::theme::shade(255.0, glow * 0.45 * strength), 1.5, depth));
        }
    }
}

const BLADE_POINTS: usize = 5;

fn blade_points(kind: Kind) -> [V; BLADE_POINTS] {
    match kind {
        Kind::Karambit => [[-0.024, -0.090, 0.0], [-0.042, -0.130, 0.0], [-0.073, -0.165, 0.0],
            [-0.110, -0.208, 0.0], [-0.142, -0.228, 0.0]],
        Kind::Butterfly => [[-0.012, 0.070, 0.0], [-0.025, 0.130, 0.0], [-0.027, 0.190, 0.0],
            [-0.027, 0.250, 0.0], [-0.014, 0.306, 0.0]],
        Kind::Bayonet => [[-0.027, 0.085, 0.0], [-0.029, 0.175, 0.0], [-0.030, 0.265, 0.0],
            [-0.029, 0.350, 0.0], [-0.012, 0.432, 0.0]],
    }
}

struct Sway {
    yaw: f32,
    bob: [f32; 2],
    before: [f32; 2],
}

static SWAY: Mutex<Sway> = Mutex::new(Sway { yaw: 0.0, bob: [0.0; 2], before: [0.0; 2] });

fn wrap(degrees: f32) -> f32 {
    (degrees + 180.0).rem_euclid(360.0) - 180.0
}

pub fn tick(yaw: f32, pitch: f32) {
    let mut s = SWAY.lock().unwrap_or_else(|e| e.into_inner());
    let turned = wrap(yaw - s.yaw);
    s.yaw += turned;
    let target = [pitch, s.yaw];
    s.before = s.bob;
    for i in 0..2 {
        s.bob[i] += (target[i] - s.bob[i]) * 0.5;
    }
}

pub fn sway([x, y, z]: [f32; 3], partial: f32, yaw: f32, pitch: f32) -> [f32; 3] {
    let s = SWAY.lock().unwrap_or_else(|e| e.into_inner());
    let lag = |i: usize| s.before[i] + (s.bob[i] - s.before[i]) * partial;
    let (sin_x, cos_x) = ((pitch - lag(0)) * 0.1).to_radians().sin_cos();
    let (sin_y, cos_y) = (wrap(yaw - lag(1)) * 0.1).to_radians().sin_cos();
    let (x, z) = (x * cos_y + z * sin_y, z * cos_y - x * sin_y);
    [x, y * cos_x - z * sin_x, y * sin_x + z * cos_x]
}

pub fn draw(draw: &mut dyn BlockEntityDrawContext, hand: Hand) {
    let now = Instant::now();
    let time = CLOCK.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert(now).elapsed().as_secs_f32();
    let (deploy, inspect, (variant, swung)) = {
        let mut anim = ANIM.lock().unwrap_or_else(|e| e.into_inner());
        let fresh = !anim.drawn.is_some_and(|(at, kind)| kind == hand.kind && at.elapsed().as_secs_f32() < 0.25);
        if fresh {
            anim.deploy = Some(now);
            anim.inspect = None;
        }
        let clicked = hand.swing > 0.0 && (anim.swing == 0.0 || hand.swing + 0.3 < anim.swing);
        if clicked && anim.struck.is_none_or(|at| at.elapsed().as_secs_f32() > SWING_SECONDS * 0.7) {
            anim.variant = (anim.variant + 1) % VARIANTS;
            anim.struck = Some(now);
            anim.inspect = None;
        }
        anim.swing = hand.swing;
        anim.drawn = Some((now, hand.kind));
        let age = |from: Option<Instant>| from.map_or(100.0, |at| at.elapsed().as_secs_f32());
        (age(anim.deploy), age(anim.inspect), (anim.variant, age(anim.struck) / SWING_SECONDS))
    };

    let moment = Moment { swung, inspect, deploy, variant };
    let posed = rig(hand.kind, moment, time);
    let _ = hand.equip;

    let mut brush = Brush { draw, faces: Vec::new(), mirror: hand.left };
    brush.draw.push();
    if let Some((part, sprite, slim)) = &hand.arm {
        let elbow = add([0.87, -0.48, -0.40], mul(posed.shift, 0.25));
        skin_arm(&mut *brush.draw, part, sprite, *slim, hand.left, posed.wrist.point([0.0, posed.hold, 0.0]), elbow);
    }
    brush.draw.unlit(true);

    let accent = hand.tint.map(|c| [((c >> 16) & 255) as f32, ((c >> 8) & 255) as f32, (c & 255) as f32]);
    let finish = move |t: f32| {
        let base = accent.map_or(STEEL.color, |a| std::array::from_fn(|i| {
            let fade = (t * 1.5 - 0.15).clamp(0.0, 1.0);
            STEEL.color[i] * (1.0 - fade) + a[i] * 0.86 * fade
        }));
        let sweep = (time * 0.55).fract() * 3.0 - 0.5;
        let glint = (-((t - sweep) * 7.0).powi(2)).exp() * 70.0;
        let glint = glint + (t * 31.0).sin() * (t * 13.0 + 1.7).sin() * 14.0;
        Paint { color: base.map(|v| v + glint), shine: 0.8 }
    };
    let trim = Paint { color: accent.unwrap_or([150.0, 155.0, 165.0]).map(|v| v * 0.85), shine: 0.6 };

    match hand.kind {
        Kind::Karambit => karambit(&mut brush, posed.knife, &finish, trim),
        Kind::Butterfly => butterfly(&mut brush, &posed, &finish, trim),
        Kind::Bayonet => bayonet(&mut brush, posed.knife, &finish, trim),
    }

    let side = if hand.left { -1.0 } else { 1.0 };
    let mut streaks = vec![trail(hand.kind, moment, time, side, blade_points(hand.kind), false)];
    if hand.kind == Kind::Butterfly {
        streaks.push(trail(hand.kind, moment, time, side, LOOSE_POINTS, true));
    }
    submit(Glass { faces: std::mem::take(&mut brush.faces), streaks });

    brush.draw.unlit(false);
    brush.draw.pop();
}

fn skin_arm(draw: &mut dyn BlockEntityDrawContext, part: &ModelPart, sprite: &str, slim: bool,
    left: bool, fist: V, elbow: V) {
    let side = if left { -1.0 } else { 1.0 };
    let fist = [fist[0] * side, fist[1], fist[2]];
    let along = unit(sub(fist, [elbow[0] * side, elbow[1], elbow[2]]));
    let axis = unit([along[2], 0.0, -along[0]]);
    let across = match (left, slim) {
        (false, false) => -1.0,
        (false, true) => -0.5,
        (true, false) => 1.0,
        (true, true) => 0.5,
    };
    let grip = [(part.x + across) / 16.0, (part.y + 8.6) / 16.0, part.z / 16.0];
    draw.push();
    draw.translate(fist);
    draw.rotate_about(axis, along[1].clamp(-1.0, 1.0).acos().to_degrees(), [0.0; 3]);
    draw.rotate_about([0.0, 1.0, 0.0], 40.0 * side, [0.0; 3]);
    draw.scale([0.5, 1.3, 0.5]);
    draw.translate(mul(grip, -1.0));
    draw.model_part(part, sprite, 0xFF_FFFF);
    draw.pop();
}

const KARAMBIT_RING: V = [0.004, 0.100, 0.0];
const LOOSE_POINTS: [V; BLADE_POINTS] = [[-0.012, -0.090, 0.0], [-0.012, -0.112, 0.0], [-0.012, -0.135, 0.0],
    [-0.012, -0.158, 0.0], [-0.012, -0.182, 0.0]];

fn karambit(b: &mut Brush, knife: Pose, finish: &dyn Fn(f32) -> Paint, trim: Paint) {
    const RING: V = KARAMBIT_RING;
    b.ring(knife, 12, [RING[0], RING[1]], 0.022, 0.036, 0.0095, DARK_STEEL);
    b.ring(knife, 12, [RING[0], RING[1]], 0.022, 0.025, 0.0115, STEEL);
    let grip = [
        [0.072, 0.003, 0.015, 0.012], [0.058, 0.001, 0.024, 0.016], [0.040, 0.004, 0.019, 0.015],
        [0.020, 0.000, 0.025, 0.016], [0.000, 0.003, 0.020, 0.015], [-0.020, -0.001, 0.025, 0.016],
        [-0.042, 0.002, 0.020, 0.015], [-0.062, -0.001, 0.026, 0.016], [-0.078, 0.000, 0.023, 0.014],
    ];
    b.bar(knife, &grip, GRIP);
    b.bar(knife, &grip.map(|[y, x, w, _]| [y, x, w * 1.08, 0.004]), STEEL);
    for y in [0.048, 0.010, -0.031, -0.068] {
        b.block(knife, [-0.012, y, -0.0172], [0.012, y + 0.004, 0.0172], GRIP_LIGHT);
    }
    b.screw(knife, [0.002, 0.040], 0.017);
    b.screw(knife, [0.001, -0.052], 0.017);
    b.bar(knife, &[[-0.078, 0.0, 0.027, 0.016], [-0.086, 0.0, 0.029, 0.014], [-0.092, -0.001, 0.025, 0.010]], trim);
    for i in 0..4 {
        let y = -0.098 - i as f32 * 0.008;
        b.block(knife, [0.020, y - 0.0025, -0.006], [0.027 - i as f32 * 0.001, y + 0.0025, 0.006], DARK_STEEL);
    }
    b.blade(knife, &[
        [[0.022, -0.090], [-0.002, -0.092], [-0.024, -0.090]],
        [[0.025, -0.122], [-0.008, -0.120], [-0.032, -0.111]],
        [[0.016, -0.160], [-0.019, -0.148], [-0.042, -0.130]],
        [[-0.004, -0.192], [-0.037, -0.175], [-0.056, -0.149]],
        [[-0.032, -0.218], [-0.058, -0.197], [-0.073, -0.165]],
        [[-0.066, -0.234], [-0.081, -0.215], [-0.091, -0.184]],
        [[-0.102, -0.238], [-0.106, -0.228], [-0.110, -0.208]],
        [[-0.142, -0.228], [-0.142, -0.228], [-0.142, -0.228]],
    ], finish);
}

fn butterfly(b: &mut Brush, posed: &Rig, finish: &dyn Fn(f32) -> Paint, trim: Paint) {
    const PIVOT: V = BUTTERFLY_PIVOT;
    let knife = posed.knife;
    for (handle, x, latch) in [(knife, 0.012, false), (posed.loose, -0.012, true)] {
        for z in [-0.0085, 0.0085] {
            let plate = handle.then(Pose::shift([0.0, 0.0, z]));
            b.bar(plate, &[
                [0.086, x, 0.006, 0.003], [0.074, x, 0.0115, 0.0042], [0.030, x, 0.0095, 0.0042],
                [-0.070, x, 0.0105, 0.0042], [-0.152, x, 0.0118, 0.0042], [-0.168, x, 0.007, 0.003],
            ], DARK_STEEL);
        }
        for i in 0..4 {
            let y = -0.118 + i as f32 * 0.042;
            b.ring(handle, 8, [x, y], 0.0035, 0.0072, 0.0132, if latch { trim } else { STEEL });
        }
        b.block(handle, [x - 0.008, -0.160, -0.006], [x + 0.008, -0.152, 0.006], STEEL);
        b.screw(handle, [x, PIVOT[1]], 0.0128);
        b.screw(handle, [x, -0.156], 0.0128);
        if latch {
            b.block(handle, [x - 0.003, -0.184, -0.004], [x + 0.003, -0.168, 0.004], STEEL);
            b.block(handle, [x - 0.008, -0.190, -0.004], [x + 0.008, -0.184, 0.004], STEEL);
        }
    }
    let stud = posed.blade;
    b.block(stud, [-0.027, 0.086, -0.0055], [-0.019, 0.094, 0.0055], DARK_STEEL);
    b.screw(stud, [0.004, 0.100], 0.008);
    let tip = posed.blade;
    b.blade(tip, &[
        [[0.012, 0.062], [0.000, 0.062], [-0.012, 0.062]],
        [[0.019, 0.098], [-0.002, 0.098], [-0.023, 0.102]],
        [[0.019, 0.150], [-0.003, 0.150], [-0.025, 0.150]],
        [[0.019, 0.206], [-0.004, 0.206], [-0.027, 0.200]],
        [[0.017, 0.250], [-0.006, 0.248], [-0.028, 0.240]],
        [[0.006, 0.282], [-0.009, 0.277], [-0.023, 0.266]],
        [[-0.014, 0.306], [-0.014, 0.306], [-0.014, 0.306]],
    ], finish);
}

fn bayonet(b: &mut Brush, knife: Pose, finish: &dyn Fn(f32) -> Paint, trim: Paint) {
    let shape = |i: usize| {
        let y = -0.082 + i as f32 * 0.0092;
        let swell = (i as f32 / 16.0 * std::f32::consts::PI).sin() * 0.004;
        let ridge = if i % 2 == 0 { 0.0022 } else { 0.0 };
        [y, 0.0, 0.0155 + swell + ridge, 0.0125 + swell * 0.6 + ridge * 0.7]
    };
    for i in 0..16 {
        b.bar(knife, &[shape(i), shape(i + 1)], if i % 2 == 0 { GRIP } else { GRIP_LIGHT });
    }
    b.bar(knife, &[[-0.122, 0.0, 0.016, 0.011], [-0.112, 0.0, 0.025, 0.017], [-0.090, 0.0, 0.022, 0.016], [-0.082, 0.0, 0.019, 0.014]], DARK_STEEL);
    b.screw(knife, [0.0, -0.103], 0.017);
    b.block(knife, [-0.007, -0.129, -0.008], [0.009, -0.120, 0.008], trim);
    b.bar(knife, &[[0.064, -0.006, 0.040, 0.012], [0.070, -0.004, 0.046, 0.017], [0.079, -0.004, 0.042, 0.015], [0.083, 0.0, 0.026, 0.011]], DARK_STEEL);
    b.ring(knife, 12, [0.050, 0.076], 0.012, 0.022, 0.0095, DARK_STEEL);
    b.ring(knife, 12, [0.050, 0.076], 0.012, 0.0145, 0.011, STEEL);
    b.block(knife, [-0.050, 0.058, -0.006], [-0.040, 0.070, 0.006], DARK_STEEL);
    b.screw(knife, [-0.012, 0.074], 0.0165);
    for i in 0..9 {
        let y = 0.105 + i as f32 * 0.0135;
        let tooth = |x: f32, y: f32, z: f32| knife.point([x, y, z]);
        b.solid(
            [tooth(0.020, y, -0.0048), tooth(0.020, y + 0.012, -0.0048), tooth(0.020, y + 0.012, 0.0048), tooth(0.020, y, 0.0048)],
            [tooth(0.031, y + 0.010, -0.002), tooth(0.031, y + 0.012, -0.002), tooth(0.031, y + 0.012, 0.002), tooth(0.031, y + 0.010, 0.002)],
            STEEL,
        );
    }
    b.blade(knife, &[
        [[0.022, 0.082], [-0.004, 0.082], [-0.027, 0.082]],
        [[0.022, 0.150], [-0.004, 0.150], [-0.028, 0.150]],
        [[0.022, 0.230], [-0.005, 0.230], [-0.029, 0.230]],
        [[0.022, 0.305], [-0.006, 0.305], [-0.031, 0.305]],
        [[0.009, 0.348], [-0.009, 0.352], [-0.030, 0.350]],
        [[-0.001, 0.388], [-0.011, 0.386], [-0.023, 0.383]],
        [[-0.012, 0.432], [-0.012, 0.432], [-0.012, 0.432]],
    ], finish);
}
