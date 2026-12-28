use mod_api::client::camera::CameraType;
use mod_api::{
    self, CameraPoseEvent, ClientHost, ClientTickPostEvent, DrawContext, Flow, Hooks,
    EntityRef, KeyRegistration, MouseScrollingEvent, MovementInputEvent, PlayerTurnEvent,
    RegistrationContext, Registrar, RenderHandEvent,
    SubmitCustomGeometryEvent, WorldDepth, WorldLine, WorldQuad, ScreenKeyPressedPreEvent, ScreenMouseButtonPressedPreEvent,
    ScreenMouseButtonReleasedPreEvent, ScreenRenderPostEvent,
};
use std::collections::VecDeque;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard};
use std::time::Instant;
mod menu_font;
mod knife;
mod space {
    use mod_api::{WorldDepth, WorldLine, WorldQuad, WorldRenderView};
    use std::f64::consts::TAU;
    use std::sync::OnceLock;

    fn hash(mut x: u32) -> u32 {
        x ^= x >> 16;
        x = x.wrapping_mul(0x7feb_352d);
        x ^= x >> 15;
        x = x.wrapping_mul(0x846c_a68b);
        x ^ (x >> 16)
    }

    fn noise(seed: u32) -> f64 {
        f64::from(hash(seed)) / f64::from(u32::MAX)
    }
    fn seed(x: i32, y: i32, z: i32) -> u32 {
        hash(
            (x as u32).wrapping_mul(73_856_093)
                ^ (y as u32).wrapping_mul(19_349_663)
                ^ (z as u32).wrapping_mul(83_492_791),
        )
    }
    fn gray(value: f64, alpha: f64) -> u32 {
        crate::theme::shade(value, alpha)
    }
    fn add(a: [f64; 3], b: [f64; 3], scale: f64) -> [f64; 3] {
        [0, 1, 2].map(|i| a[i] + b[i] * scale)
    }
    fn sub(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
        [0, 1, 2].map(|i| a[i] - b[i])
    }
    fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
        (0..3).map(|i| a[i] * b[i]).sum()
    }
    fn sphere(lat: f64, lon: f64) -> [f64; 3] {
        [lat.cos() * lon.cos(), lat.sin(), lat.cos() * lon.sin()]
    }

    fn face(dir: [f64; 3]) -> ([f64; 3], [f64; 3], [f64; 3]) {
        let unit = |p: [f64; 3]| {
            let length = dot(p, p).sqrt().max(0.000001);
            p.map(|x| x / length)
        };
        let n = unit(dir);
        let up = if n[1].abs() > 0.95 { [1.0, 0.0, 0.0] } else { [0.0, 1.0, 0.0] };
        let u = unit([up[1]*n[2]-up[2]*n[1], up[2]*n[0]-up[0]*n[2], up[0]*n[1]-up[1]*n[0]]);
        let v = [n[1]*u[2]-n[2]*u[1], n[2]*u[0]-n[0]*u[2], n[0]*u[1]-n[1]*u[0]];
        (n, u, v)
    }

    fn black_hole(time: f64, transform: &dyn Fn([f64; 3]) -> [f64; 3],
        lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
        const CORE: f64 = 0.55;
        const PARTS: usize = 40;
        let d = WorldDepth::Tested;
        let (n, u, v) = face([0.0, 0.22, 0.975]);
        let (ts, tc) = (0.08_f64).sin_cos();
        let at = |r: f64, a: f64, squash: f64, tilted: bool, near: f64| {
            let (mut x, mut y) = (r*a.cos(), r*a.sin()*squash);
            if tilted {
                (x, y) = (tc*x - ts*y, ts*x + tc*y);
            }
            let angle = x.hypot(y);
            let (sin, cos) = angle.sin_cos();
            let k = if angle > 0.000001 { sin/angle } else { 1.0 };
            transform(add(add(n.map(|c| c*cos), u, x*k), v, y*k).map(|c| c*near))
        };
        let ring = |quads: &mut Vec<WorldQuad>, r0: f64, r1: f64, squash: f64, tilted: bool,
                    near: f64, from: usize, to: usize, shade: &dyn Fn(f64) -> u32| {
            for i in from..to {
                let a = i as f64*TAU/PARTS as f64;
                let b = (i+1) as f64*TAU/PARTS as f64;
                quads.push(WorldQuad::new([at(r0,a,squash,tilted,near), at(r1,a,squash,tilted,near),
                    at(r1,b,squash,tilted,near), at(r0,b,squash,tilted,near)], shade((a+b)*0.5), d));
            }
        };
        for step in 0..12 {
            let width = 0.22/12.0;
            let r = CORE + step as f64*width;
            let alpha = 110.0*(1.0 - step as f64/12.0).powf(2.5);
            ring(quads, r, r + width, 1.0, false, 0.96, 0, PARTS, &|_| gray(235.0, alpha));
        }
        let disk = |quads: &mut Vec<WorldQuad>, front: bool| {
            let (from, to, near) = if front { (0, PARTS/2, 0.86) } else { (PARTS/2, PARTS, 0.94) };
            for band in 0..10 {
                let r = CORE*1.06 + band as f64*0.1;
                let along = (band as f64 + 0.5)/10.0;
                let strength = (0.75 + along*4.0).min(1.0) * (1.0 - along).powf(0.9);
                let shade = |a: f64| {
                    let flow = 0.95 + 0.05*(a*2.0 - time*0.9 + band as f64*0.6).sin();
                    gray(255.0 - 70.0*along, 255.0*strength*flow)
                };
                ring(quads, r, r + 0.1, -0.21, true, near, from, to, &shade);
            }
        };
        disk(quads, false);
        for i in (0..PARTS).step_by(2) {
            let rim = |j: usize| at(CORE, j as f64*TAU/PARTS as f64, 1.0, false, 0.92);
            quads.push(WorldQuad::new([at(0.0,0.0,1.0,false,0.92), rim(i), rim(i+1), rim(i+2)], 0xFF00_0000, d));
        }
        for i in 0..PARTS {
            let a = i as f64*TAU/PARTS as f64;
            let b = (i+1) as f64*TAU/PARTS as f64;
            lines.push(WorldLine::new(at(CORE,a,1.0,false,0.90), at(CORE,b,1.0,false,0.90),
                gray(255.0,255.0), 3.0, d));
        }
        disk(quads, true);
    }

    pub fn sky(camera: [f64; 3], far: Option<f32>, time: f64) -> (Vec<WorldLine>, Vec<WorldQuad>) {
        static MESH: OnceLock<[OnceLock<Vec<WorldQuad>>; 5]> = OnceLock::new();
        let mesh = MESH.get_or_init(|| std::array::from_fn(|_| OnceLock::new()))[crate::theme::current()].get_or_init(|| {
            let d = WorldDepth::Tested;
            let mut q = Vec::new();
            for axis in 0..3 {
                for sign in [-1.0, 1.0] {
                    let p = |a: f64, b: f64| {
                        let mut c = [0.0;3]; c[axis] = sign; c[(axis+1)%3] = a; c[(axis+2)%3] = b; c
                    };
                    q.push(WorldQuad::new([p(-1.0,-1.0),p(1.0,-1.0),p(1.0,1.0),p(-1.0,1.0)], gray(10.0,255.0), d));
                }
            }
            for i in 0..260u32 {
                let dir = if i % 3 == 0 {
                    let angle = noise(i*5+2002)*TAU;
                    let spread = (noise(i*5+2000) - noise(i*5+2001))*0.25;
                    [angle.cos(), angle.sin()*0.55 + spread, angle.sin()*0.83 - spread*0.6]
                } else {
                    sphere((noise(i*5+12)*2.0-1.0).asin(), noise(i*5+11)*TAU)
                };
                let (n, u, v) = face(dir);
                let r = 0.0009 + noise(i+3200).powi(6)*0.0016;
                let p = |x: f64, y: f64| add(add(n,u,x*r),v,y*r).map(|c| c*0.99);
                q.push(WorldQuad::new([p(0.0,1.0),p(-1.0,0.0),p(0.0,-1.0),p(1.0,0.0)],
                    gray(150.0+noise(i+3100)*105.0, 140.0+noise(i+3300)*115.0), d));
            }
            q
        });
        let radius = far.filter(|v| v.is_finite() && *v > 8.0).map_or(72.0, |v| (f64::from(v)*0.55).min(180.0));
        let transform = |p: [f64;3]| add(camera,p,radius);
        let mut lines = Vec::new();
        let d = WorldDepth::Tested;
        for i in 0..20u32 {
            let (n, u, v) = face(sphere((noise(i*4+6000)*2.0-1.0).asin(), noise(i*4+6001)*TAU));
            let shine = (0.5 + 0.5*(time*(1.0+noise(i+6100)*2.0) + noise(i+6200)*TAU).sin()).powi(3);
            let r = 0.003 + 0.006*shine;
            for axis in [u, v] {
                let end = |k: f64| transform(add(n,axis,k).map(|c| c*0.985));
                lines.push(WorldLine::new(end(-r), end(r), gray(255.0, 50.0+180.0*shine), 1.0, d));
            }
        }
        for i in 0..3u32 {
            let cycle = time/(4.0 + i as f64*1.7) + noise(i+7000);
            let life = cycle.fract()*3.0;
            if life >= 1.0 { continue; }
            let pass = (cycle.floor() as u32).wrapping_mul(31).wrapping_add(i*977) % 1_000_000;
            let start = sphere(0.25 + noise(pass+1)*0.9, noise(pass+2)*TAU);
            let heading = sphere(-0.3 - noise(pass+3)*0.4, noise(pass+4)*TAU);
            let point = |t: f64| transform(face(add(start, heading, t.max(0.0)*0.4)).0.map(|c| c*0.98));
            for part in 0..8 {
                let strength = (1.0 - part as f64/8.0) * (life*std::f64::consts::PI).sin();
                lines.push(WorldLine::new(point(life - part as f64*0.035), point(life - (part+1) as f64*0.035),
                    gray(255.0, 230.0*strength), (0.5 + 1.5*strength) as f32, d));
            }
        }
        let mut quads: Vec<WorldQuad> = mesh.iter().map(|q| WorldQuad::new(q.corners.map(transform),q.color,q.depth)).collect();
        black_hole(time, &transform, &mut lines, &mut quads);
        (lines, quads)
    }

    pub fn circuits(
        view: &WorldRenderView,
        glow: f64,
        lines: &mut Vec<WorldLine>,
        quads: &mut Vec<WorldQuad>,
    ) {
        const CELL: f64 = 6.0;
        const STEPS: usize = 4;
        let camera = view.camera;
        let time = (view.game_time as f64 + f64::from(view.partial_tick)) / 20.0;
        let cell = camera.map(|v| (v / CELL).floor() as i32);
        for x in cell[0] - 3..=cell[0] + 3 {
            for y in cell[1] - 2..=cell[1] + 2 {
                for z in cell[2] - 3..=cell[2] + 3 {
                    let h = hash(seed(x, y, z) ^ 0x5151_5151);
                    if noise(h) > 0.85 {
                        continue;
                    }
                    let random = |n: u32| noise(h.wrapping_add(n));
                    let mut points = [[0.0; 3]; STEPS + 1];
                    let low = [x, y, z].map(|v| f64::from(v) * CELL);
                    points[0] = [0, 1, 2].map(|i| low[i] + random(i as u32 + 1) * CELL);
                    let mut lengths = [0.0; STEPS];
                    let mut axis = (random(4) * 3.0) as usize % 3;
                    for step in 0..STEPS {
                        let n = step as u32 * 3 + 5;
                        axis = (axis + 1 + usize::from(random(n) > 0.5)) % 3;
                        lengths[step] = 0.8 + random(n + 1) * 2.4;
                        let mut next = points[step];
                        next[axis] += if random(n + 2) > 0.5 { lengths[step] } else { -lengths[step] };
                        points[step + 1] = next;
                    }
                    let total: f64 = lengths.iter().sum();
                    let tail = total * 0.7;
                    let speed = 2.0 + random(20) * 2.0;
                    let head = (time * speed + random(21) * 100.0) % (total + tail);

                    let mut start = 0.0;
                    for step in 0..STEPS {
                        let end = start + lengths[step];
                        let from = (head - tail).max(start);
                        let to = head.min(end);
                        let here = |d: f64| {
                            let t = (d - start) / lengths[step];
                            add(points[step], sub(points[step + 1], points[step]), t)
                        };
                        if to > from {
                            let p = here(from);
                            let q = here(to);
                            let distance = dot(sub(q, camera), sub(q, camera)).sqrt();
                            let fade = ((distance - 1.0) / 2.0).clamp(0.0, 1.0)
                                * ((28.0 - distance) / 8.0).clamp(0.0, 1.0);
                            if fade > 0.0 {
                                let a = glow * fade;
                                lines.push(WorldLine::new(p, q, gray(235.0, a * 0.2), 5.0, WorldDepth::Tested));
                                lines.push(WorldLine::new(p, q, gray(255.0, a), 1.4, WorldDepth::Tested));
                                if head >= start && head < end {
                                    let r = 0.09;
                                    let c = gray(255.0, a);
                                    for side in [[r, 0.0, 0.0], [0.0, 0.0, r]] {
                                        quads.push(WorldQuad::new(
                                            [[q[0], q[1] + r, q[2]], add(q, side, -1.0),
                                             [q[0], q[1] - r, q[2]], add(q, side, 1.0)],
                                            c,
                                            WorldDepth::Tested,
                                        ));
                                    }
                                }
                            }
                        }
                        start = end;
                    }
                }
            }
        }
    }

    pub fn stardust(
        view: &WorldRenderView,
        glow: f64,
        lines: &mut Vec<WorldLine>,
        quads: &mut Vec<WorldQuad>,
    ) {
        let camera = view.camera;
        let time = (view.game_time as f64 + f64::from(view.partial_tick)) / 20.0;
        let cell = camera.map(|v| (v / 4.0).floor() as i32);
        for x in cell[0] - 3..=cell[0] + 3 {
            for y in cell[1] - 2..=cell[1] + 2 {
                for z in cell[2] - 3..=cell[2] + 3 {
                    let h = seed(x, y, z);
                    if noise(h) > 0.78 {
                        continue;
                    }
                    let phase = noise(h.wrapping_add(1)) * TAU;
                    let p = [
                        f64::from(x) * 4.0
                            + noise(h.wrapping_add(2)) * 4.0
                            + (time * 0.35 + phase).sin() * 0.35,
                        f64::from(y) * 4.0
                            + noise(h.wrapping_add(3)) * 4.0
                            + (time * 0.45 + phase).sin() * 0.5,
                        f64::from(z) * 4.0
                            + noise(h.wrapping_add(4)) * 4.0
                            + (time * 0.3 + phase).cos() * 0.35,
                    ];
                    let distance = dot(sub(p, camera), sub(p, camera)).sqrt();
                    let fade = ((distance - 0.8) / 2.0).clamp(0.0, 1.0)
                        * ((15.0 - distance) / 4.0).clamp(0.0, 1.0);
                    if fade <= 0.0 {
                        continue;
                    }
                    let twinkle = 0.75 + 0.25 * (time * 1.5 + phase).sin().abs();
                    let r = 0.045 + noise(h.wrapping_add(5)).powi(3) * 0.085;
                    let c = gray(225.0 + twinkle * 30.0, glow * fade * twinkle);
                    let halo = gray(235.0, glow * fade * twinkle * 0.18);
                    quads.push(WorldQuad::new(
                        [[p[0],p[1]+r*2.0,p[2]], [p[0]-r*1.5,p[1],p[2]],
                         [p[0],p[1]-r*2.0,p[2]], [p[0]+r*1.5,p[1],p[2]]],
                        halo, WorldDepth::Tested,
                    ));
                    let top = [p[0], p[1] + r * 1.6, p[2]];
                    let bottom = [p[0], p[1] - r * 1.6, p[2]];
                    quads.push(WorldQuad::new(
                        [top, [p[0] - r, p[1], p[2]], bottom, [p[0] + r, p[1], p[2]]],
                        c,
                        WorldDepth::Tested,
                    ));
                    quads.push(WorldQuad::new(
                        [top, [p[0], p[1], p[2] - r], bottom, [p[0], p[1], p[2] + r]],
                        c,
                        WorldDepth::Tested,
                    ));
                    if r > 0.045 {
                        lines.push(WorldLine::new(
                            [p[0], p[1] - r * 3.0, p[2]],
                            [p[0], p[1] + r * 3.0, p[2]],
                            c,
                            0.8,
                            WorldDepth::Tested,
                        ));
                    }
                }
            }
        }
    }
}
mod wings {
    use mod_api::{WorldDepth, WorldLine, WorldQuad};

    struct Frame {
        feet: [f64; 3],
        side: [f64; 3],
        back: [f64; 3],
        time: f64,
    }

    impl Frame {
        fn point(&self, mirror: f64, x: f64, y: f64, layer: f64) -> [f64; 3] {
            let reach = (x - 0.12).max(0.0);
            let beat = (self.time*2.6 - reach*1.1).sin();
            let (s, c) = (0.05 + 0.2*beat).sin_cos();
            let (dx, dy) = (x - 0.12, y - 1.38);
            let lateral = mirror * (0.12 + dx*c - dy*s);
            let height = 1.38 + dx*s + dy*c;
            let rear = 0.19 + reach*(0.3 - 0.12*beat) + layer;
            [self.feet[0] + self.side[0]*lateral + self.back[0]*rear,
             self.feet[1] + height,
             self.feet[2] + self.side[2]*lateral + self.back[2]*rear]
        }
    }

    fn bone(t: f64) -> [f64; 2] {
        [0.12 + 1.35*t, 1.40 + 0.85*(t*2.2).sin()*0.62 - 0.05*t]
    }

    fn feather(f: &Frame, m: f64, root: [f64; 2], tip: [f64; 2], width: f64, layer: f64,
        strength: f64, lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
        let (dx, dy) = (tip[0] - root[0], tip[1] - root[1]);
        let length = dx.hypot(dy).max(0.001);
        let at = |t: f64, side: f64| {
            let w = width * (t*std::f64::consts::PI).sin().max(0.0).powf(0.7) * side;
            let bend = 0.09 * (t*std::f64::consts::PI).sin();
            f.point(m, root[0] + dx*t - dy/length*(w - bend), root[1] + dy*t + dx/length*(w - bend), layer)
        };
        let color = |v: f64, a: f64| crate::theme::shade(v, a*strength);
        for i in 0..6 {
            let (a, b) = (i as f64/6.0, (i+1) as f64/6.0);
            let body = 165.0 - 70.0*a;
            quads.push(WorldQuad::new([at(a,-1.0), at(b,-1.0), at(b,1.0), at(a,1.0)],
                color(245.0, body), WorldDepth::Tested));
            lines.push(WorldLine::new(at(a,0.0), at(b,0.0), color(255.0, 210.0 - 90.0*a), 1.0, WorldDepth::Tested));
            lines.push(WorldLine::new(at(a,-1.0), at(b,-1.0), color(255.0, 180.0), 1.8, WorldDepth::Tested));
            lines.push(WorldLine::new(at(a,-1.0), at(b,-1.0), color(255.0, 32.0), 6.0, WorldDepth::Tested));
        }
    }

    pub fn draw(feet: [f64; 3], yaw: f64, time: f64, glow: f64,
        lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
        let (sin, cos) = yaw.to_radians().sin_cos();
        let f = Frame { feet, side: [cos, 0.0, sin], back: [sin, 0.0, -cos], time };
        let opacity = (glow/180.0).clamp(0.1, 1.1);
        for m in [-1.0, 1.0] {
            for i in 0..9 {
                let t = i as f64/8.0;
                let root = bone(0.12 + 0.88*t);
                let angle = (-82.0 + 92.0*t*t).to_radians();
                let length = 0.45 + 0.55*(t*2.4).sin();
                let tip = [root[0] + angle.cos()*length, root[1] + angle.sin()*length];
                feather(&f, m, root, tip, 0.085, 0.004*i as f64, opacity, lines, quads);
            }
            for i in 0..7 {
                let t = i as f64/7.0;
                let root = bone(0.04 + 0.8*t);
                let tip = [root[0] + 0.12 + 0.08*t, root[1] - 0.34];
                feather(&f, m, root, tip, 0.065, 0.055, opacity, lines, quads);
            }
            for i in 0..12 {
                let (a, b) = (bone(i as f64/12.0), bone((i+1) as f64/12.0));
                let (p, q) = (f.point(m, a[0], a[1], 0.08), f.point(m, b[0], b[1], 0.08));
                lines.push(WorldLine::new(p, q, crate::theme::shade(255.0, 32.0*opacity), 6.0, WorldDepth::Tested));
                lines.push(WorldLine::new(p, q, crate::theme::shade(255.0, 180.0*opacity), 1.8, WorldDepth::Tested));
            }
        }
    }
}
mod cosmetics {
    use std::sync::atomic::{AtomicU32, AtomicU8, Ordering};
    use std::sync::Mutex;
    use mod_api::{ClientHost, EntityRenderState};

    static LOCAL: AtomicU32 = AtomicU32::new(u32::MAX);
    static POSE: AtomicU8 = AtomicU8::new(0);
    static PITCH: AtomicU32 = AtomicU32::new(0);

    #[derive(Default)]
    struct Flight {
        ticks: u32,
        position: Option<[f64; 3]>,
        velocity: [f64; 3],
    }
    static FLIGHT: Mutex<Flight> = Mutex::new(Flight { ticks: 0, position: None, velocity: [0.0; 3] });

    pub fn update(host: &dyn ClientHost, position: Option<[f64; 3]>) {
        let id = host.local_player().map(|p| p.entity().id()).unwrap_or(u32::MAX);
        let changed = LOCAL.swap(id, Ordering::Relaxed) != id || id == u32::MAX;
        if changed {
            POSE.store(0, Ordering::Relaxed);
            PITCH.store(0, Ordering::Relaxed);
        }
        let mut flight = FLIGHT.lock().unwrap_or_else(|e| e.into_inner());
        if changed { *flight = Flight::default(); }
        flight.velocity = match (flight.position, position) {
            (Some(old), Some(new)) => {
                let v = [0, 1, 2].map(|i| new[i] - old[i]);
                if v.iter().map(|x| x*x).sum::<f64>() < 64.0 { v } else { [0.0; 3] }
            }
            _ => [0.0; 3],
        };
        flight.position = position;
        flight.ticks = if !changed && host.local_is_fall_flying() { flight.ticks.saturating_add(1).min(10) } else { 0 };
    }

    pub fn flight_scale() -> f64 {
        let flight = FLIGHT.lock().unwrap_or_else(|e| e.into_inner());
        let t = (f64::from(flight.ticks) / 10.0).clamp(0.0, 1.0);
        t*t
    }

    pub fn flight_roll(host: &dyn ClientHost) -> f64 {
        if !host.local_is_fall_flying() { return 0.0; }
        let Some([yaw, _]) = host.local_rotation() else { return 0.0; };
        let flight = FLIGHT.lock().unwrap_or_else(|e| e.into_inner());
        let [vx, _, vz] = flight.velocity;
        if vx.hypot(vz) < 0.0001 { return 0.0; }
        let (sin, cos) = f64::from(yaw).to_radians().sin_cos();
        let look_x = -sin;
        let look_z = cos;
        (vx*look_z - vz*look_x).atan2(vx*look_x + vz*look_z)
    }

    pub fn is_local(id: u32) -> bool {
        LOCAL.load(Ordering::Relaxed) == id
    }

    pub fn observe(entity: &EntityRenderState, layer: &str) {
        if entity.id != LOCAL.load(Ordering::Relaxed) || !layer.ends_with("#main") { return; }
        if let Some(living) = entity.living {
            POSE.store(living.pose.id() as u8, Ordering::Relaxed);
            PITCH.store(entity.pitch.to_bits(), Ordering::Relaxed);
        }
    }

    pub fn horizontal_pose() -> bool {
        matches!(POSE.load(Ordering::Relaxed), 1 | 3 | 4)
    }

    pub fn pitch() -> f64 {
        let pitch = f32::from_bits(PITCH.load(Ordering::Relaxed));
        if pitch.is_finite() { f64::from(pitch).to_radians() } else { 0.0 }
    }
}
mod ores {
    use std::collections::{HashMap, VecDeque};
    use std::time::{Duration, Instant};
    use mod_api::{ClientHost, LevelRef};

    pub const TYPES: [(&str, u32); 11] = [
        ("Coal", 0x555B63), ("Iron", 0xD4A58A), ("Copper", 0xD88150),
        ("Gold", 0xF5C644), ("Redstone", 0xE43B38), ("Lapis", 0x365DE1),
        ("Diamond", 0x52E3DF), ("Emerald", 0x36C875),
        ("Nether Gold", 0xF2B84A), ("Nether Quartz", 0xE7DDD4), ("Ancient Debris", 0x86D5FF),
    ];
    pub const COUNT: usize = TYPES.len();

    fn kind(id: &str) -> Option<usize> {
        let id = id.split('[').next()?;
        let id = id.strip_prefix("minecraft:")?;
        let id = id.strip_prefix("deepslate_").unwrap_or(id);
        Some(match id {
            "coal_ore" => 0, "iron_ore" => 1, "copper_ore" => 2, "gold_ore" => 3,
            "redstone_ore" => 4, "lapis_ore" => 5, "diamond_ore" => 6, "emerald_ore" => 7,
            "nether_gold_ore" => 8, "nether_quartz_ore" => 9, "ancient_debris" => 10,
            _ => return None,
        })
    }

    pub struct Scan {
        level: LevelRef,
        center: [i32; 2],
        radius: i32,
        pending: VecDeque<[i32; 2]>,
        chunks: HashMap<[i32; 2], Vec<([i32; 3], usize)>>,
        last_list: Instant,
        completed: Option<Instant>,
    }

    fn read_chunk(host: &dyn ClientHost, level: LevelRef, at: [i32; 2]) -> Vec<([i32; 3], usize)> {
        let Some(chunk) = host.chunk(level, at) else { return Vec::new(); };
        let Some(sections) = chunk.sections(host) else { return Vec::new(); };
        let mut found = Vec::new();
        for section in sections {
            let kinds: Vec<_> = section.block_palette.iter().map(|name| kind(name)).collect();
            if kinds.iter().all(Option::is_none) { continue; }
            for (i, &palette_index) in section.blocks.iter().enumerate() {
                if let Some(Some(k)) = kinds.get(usize::from(palette_index)) {
                    found.push(([at[0]*16 + (i & 15) as i32, section.y*16 + ((i >> 8) & 15) as i32,
                        at[1]*16 + ((i >> 4) & 15) as i32], *k));
                }
            }
        }
        found
    }

    pub fn scan(host: &dyn ClientHost, previous: Option<Scan>, enabled: &[bool; COUNT]) -> (Option<Scan>, Option<Vec<([i32; 3], usize)>>) {
        let Some(level) = host.client_session().client_level() else { return (None, Some(Vec::new())); };
        let Some(pos) = host.local_player().and_then(|p| p.entity().position(host)) else { return (None, Some(Vec::new())); };
        let chunk = [(pos[0].floor() as i32).div_euclid(16), (pos[2].floor() as i32).div_euclid(16)];
        let center = chunk.map(|v| v.div_euclid(4)*4 + 2);
        let radius = host.graphics_options().render_distance.clamp(2, 64);
        let now = Instant::now();
        let mut scan = previous.filter(|s| s.level == level).unwrap_or_else(|| Scan {
            level, center: [i32::MIN; 2], radius: 0, pending: VecDeque::new(),
            chunks: HashMap::new(), last_list: now - Duration::from_secs(2), completed: None,
        });
        let restart = scan.center != center || scan.radius != radius ||
            scan.completed.is_some_and(|t| t.elapsed() > Duration::from_secs(8));
        if restart {
            scan.center = center;
            scan.radius = radius;
            scan.completed = None;
            let inside = |p: &[i32; 2]| (p[0]-center[0]).abs() <= radius+2 && (p[1]-center[1]).abs() <= radius+2;
            scan.chunks.retain(|p, _| inside(p));
            let mut pending = Vec::new();
            for x in center[0]-radius-2..=center[0]+radius+2 {
                for z in center[1]-radius-2..=center[1]+radius+2 { pending.push([x,z]); }
            }
            pending.sort_by_key(|p| (p[0]-chunk[0]).pow(2) + (p[1]-chunk[1]).pow(2));
            scan.pending = pending.into();
        }
        for _ in 0..2 {
            let Some(at) = scan.pending.pop_front() else { break; };
            let found = read_chunk(host, level, at);
            if found.is_empty() { scan.chunks.remove(&at); } else { scan.chunks.insert(at, found); }
        }
        if scan.pending.is_empty() && scan.completed.is_none() { scan.completed = Some(now); }
        let list = if restart || scan.last_list.elapsed() >= Duration::from_millis(500) {
            scan.last_list = now;
            let mut blocks: Vec<_> = scan.chunks.values().flatten().copied().collect();
            blocks.retain(|(_, kind)| enabled[*kind]);
            blocks.sort_unstable_by_key(|(p, _)| {
                (0..3).map(|i| (f64::from(p[i])-pos[i]).powi(2)).sum::<f64>() as i64
            });
            blocks.truncate(2048);
            Some(blocks)
        } else { None };
        (Some(scan), list)
    }
}
mod theme {
    use std::sync::atomic::{AtomicUsize, Ordering};

    pub const NAMES: [&str; 5] = ["Space", "Sakura", "Blood", "Aurora", "Solar"];
    static CURRENT: AtomicUsize = AtomicUsize::new(0);

    pub fn set(index: usize) {
        CURRENT.store(index.min(NAMES.len() - 1), Ordering::Relaxed);
    }

    pub fn current() -> usize {
        CURRENT.load(Ordering::Relaxed)
    }

    fn tint(index: usize) -> [f64; 3] {
        match index {
            1 => [255.0, 170.0, 235.0],
            2 => [255.0, 76.0, 88.0],
            3 => [100.0, 239.0, 222.0],
            4 => [255.0, 201.0, 105.0],
            _ => [255.0, 255.0, 255.0],
        }
    }

    pub fn shade(value: f64, alpha: f64) -> u32 {
        let v = value.clamp(0.0, 255.0) / 255.0;
        let [r, g, b] = tint(current()).map(|c| (c * v) as u32);
        ((alpha.clamp(0.0, 255.0) as u32) << 24) | (r << 16) | (g << 8) | b
    }

    pub fn accent() -> u32 {
        shade(255.0, 255.0)
    }

    pub fn ramp(index: usize, count: usize) -> u32 {
        let t = index as f64 / count.saturating_sub(1).max(1) as f64;
        let [r, g, b] = tint(current()).map(|c| {
            let (deep, light) = (c * 0.4, c + (255.0 - c) * 0.6);
            (deep + (light - deep) * t) as u32
        });
        0xFF00_0000 | (r << 16) | (g << 8) | b
    }

    pub fn fog() -> [f32; 3] {
        tint(current()).map(|c| (c / 255.0 * 0.105) as f32)
    }

    pub fn ui(color: u32) -> u32 {
        if current() == 0 { return color; }
        let tint = tint(current());
        let channel = |shift: u32, i: usize| {
            let v = ((color >> shift) & 255) as f64;
            (v * (0.48 + 0.52 * tint[i] / 255.0)).round().clamp(0.0, 255.0) as u32
        };
        (color & 0xFF00_0000) | (channel(16, 0) << 16) | (channel(8, 1) << 8) | channel(0, 2)
    }
}

const ID: &str = "spatial";

const MIN_DISTANCE: f64 = 1.0;
const MAX_DISTANCE: f64 = 20.0;
const SCROLL_STEP: f64 = 0.5;
const SCROLL_FACTOR: f64 = 1.2;
const MIN_ZOOM: f64 = 1.0;
const MAX_ZOOM: f64 = 50.0;

const MODULES: usize = 65;
const NAMES: [&str; MODULES] = ["Freelook", "Zoom", "Toggle Sprint", "Freecam", "Swing Speed", "Storage ESP", "Player ESP", "X-ray", "Jump Effects", "Trail", "Halo", "Wet Ground", "Space Sky", "Ambience", "Target ESP", "Orbit", "Wings", "Hit Particles", "Theme", "Hide Armor", "Name Changer", "Ore ESP", "Jump Shockwave", "Cosmetics", "China Hat", "Particles", "Trails", "Ribbons", "Scan", "Reticle", "Lightning Bolts", "Box Corners", "Marker", "Headless", "Glass Shard", "Glass Body", "Jump Circles", "HUD", "Watermark", "Keybinds", "Potions", "Target Info", "Inventory", "Notifications", "FPS", "Speed", "Coordinates", "Knives", "Karambit", "Butterfly", "Bayonet", "Theme Finish", "Inspect", "Outline ESP", "Nametags", "2D ESP", "Health Bar", "Items", "Entity ESP", "Hostile", "Neutral", "Passive", "Players", "Other", "Theme Color"];
const KEYS: [&str; MODULES] = ["look", "zoom", "sprint", "freecam", "swing", "esp", "player_esp", "xray", "jump_circles", "motion_trail", "halo", "lunar_puddles", "space_sky", "stardust", "target_esp", "orbit", "wings", "hit_particles", "theme", "hide_armor", "name_changer", "ore_esp", "jump_pulse", "cosmetics", "china_hat", "ambient_particles", "ambient_trails", "target_ribbons", "target_scan", "target_reticle", "target_blades", "target_box", "target_marker", "headless", "crystal_leg", "glass_body", "jump_ring", "hud", "hud_info", "hud_keys", "hud_potions", "hud_target", "hud_items", "hud_notices", "hud_fps", "hud_speed", "hud_xyz", "knife", "knife_karambit", "knife_butterfly", "knife_bayonet", "knife_finish", "knife_inspect", "outline_esp", "nametags", "esp_2d", "esp_2d_health", "nametag_items", "entity_esp", "entity_hostile", "entity_neutral", "entity_passive", "entity_players", "entity_other", "storage_theme"];
const FREELOOK: usize = 0;
const ZOOMING: usize = 1;
const SPRINT: usize = 2;
const FREECAM: usize = 3;
const SWINGING: usize = 4;
const ESP: usize = 5;
const PLAYER_ESP: usize = 6;
const XRAY: usize = 7;
const JUMP_CIRCLES: usize = 8;
const MOTION_TRAIL: usize = 9;
const HALO: usize = 10;
const PUDDLES: usize = 11;
const SPACE_SKY: usize = 12;
const STARDUST: usize = 13;
const TARGET_ESP: usize = 14;
const ORBIT: usize = 15;
const WINGS: usize = 16;
const HIT_PARTICLES: usize = 17;
const THEME: usize = 18;
const HIDE_ARMOR: usize = 19;
const NAME_CHANGER: usize = 20;
const ORE_ESP: usize = 21;
const JUMP_PULSE: usize = 22;
const COSMETICS: usize = 23;
const CHINA_HAT: usize = 24;
const PARTICLES: usize = 25;
const TRAILS: usize = 26;
const T_RIBBONS: usize = 27;
const T_SCAN: usize = 28;
const T_RETICLE: usize = 29;
const T_BLADES: usize = 30;
const T_BOX: usize = 31;
const T_MARKER: usize = 32;
const HEADLESS: usize = 33;
const CRYSTAL_LEG: usize = 34;
const GLASS_BODY: usize = 35;
const JUMP_RING: usize = 36;
const HUD: usize = 37;
const H_INFO: usize = 38;
const H_KEYS: usize = 39;
const H_POTIONS: usize = 40;
const H_TARGET: usize = 41;
const H_ITEMS: usize = 42;
const H_NOTICES: usize = 43;
const H_FPS: usize = 44;
const H_SPEED: usize = 45;
const H_XYZ: usize = 46;
const KNIFE: usize = 47;
const K_KARAMBIT: usize = 48;
const K_BUTTERFLY: usize = 49;
const K_BAYONET: usize = 50;
const K_FINISH: usize = 51;
const K_INSPECT: usize = 52;
const OUTLINE_ESP: usize = 53;
const NAMETAGS: usize = 54;
const ESP_2D: usize = 55;
const ESP_2D_HEALTH: usize = 56;
const TAG_ITEMS: usize = 57;
const ENTITY_ESP: usize = 58;
const EE_HOSTILE: usize = 59;
const EE_NEUTRAL: usize = 60;
const EE_PASSIVE: usize = 61;
const EE_PLAYERS: usize = 62;
const EE_OTHER: usize = 63;
const STORAGE_THEME: usize = 64;
const ENTITY_GROUPS: [usize; 5] = [EE_HOSTILE, EE_NEUTRAL, EE_PASSIVE, EE_PLAYERS, EE_OTHER];
const KNIVES: [usize; 3] = [K_KARAMBIT, K_BUTTERFLY, K_BAYONET];
static BODY_POSE: Mutex<(f32, f32, f32)> = Mutex::new((0.0, 0.0, 0.0));
const PART_NAMES: [&str; 6] = ["head", "body", "right_arm", "left_arm", "right_leg", "left_leg"];
static PART_POSES: Mutex<([[f32; 6]; 6], bool)> = Mutex::new(([
    [0.0, 0.0, 0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
    [-5.0, 2.0, 0.0, 0.0, 0.0, 0.0], [5.0, 2.0, 0.0, 0.0, 0.0, 0.0],
    [-1.9, 12.0, 0.0, 0.0, 0.0, 0.0], [1.9, 12.0, 0.0, 0.0, 0.0, 0.0]], false));

fn listed(module: usize) -> bool {
    matches!(module, ENTITY_ESP | TARGET_ESP | STARDUST | JUMP_CIRCLES | COSMETICS)
}

fn options(module: usize) -> &'static [usize] {
    match module {
        ESP => &[STORAGE_THEME],
        STARDUST => &[PARTICLES, TRAILS],
        KNIFE => &[K_KARAMBIT, K_BUTTERFLY, K_BAYONET],
        HUD => &[H_INFO, H_FPS, H_SPEED, H_XYZ, H_KEYS, H_TARGET, H_NOTICES],
        JUMP_CIRCLES => &[JUMP_RING, JUMP_PULSE],
        TARGET_ESP => &[T_RIBBONS, T_SCAN, T_RETICLE, T_BLADES, T_BOX, T_MARKER],
        COSMETICS => &[WINGS, HALO, CHINA_HAT, ORBIT],
        ESP_2D => &[ESP_2D_HEALTH],
        NAMETAGS => &[TAG_ITEMS],
        ENTITY_ESP => &[EE_HOSTILE, EE_NEUTRAL, EE_PASSIVE, EE_OTHER],
        _ => &[],
    }
}
const PULSE_RADIUS: f64 = 5.0;
const PULSE_SECONDS: f64 = 0.55;
const PERSISTED: [usize; 63] = [FREELOOK, ZOOMING, SPRINT, SWINGING, ESP, PLAYER_ESP, XRAY, JUMP_CIRCLES, MOTION_TRAIL, HALO, PUDDLES, SPACE_SKY, STARDUST, TARGET_ESP, ORBIT, WINGS, HIT_PARTICLES, THEME, HIDE_ARMOR, NAME_CHANGER, ORE_ESP, JUMP_PULSE, COSMETICS, CHINA_HAT, PARTICLES, TRAILS, T_RIBBONS, T_SCAN, T_RETICLE, T_BLADES, T_BOX, T_MARKER, HEADLESS, CRYSTAL_LEG, GLASS_BODY, JUMP_RING, HUD, H_INFO, H_KEYS, H_POTIONS, H_TARGET, H_ITEMS, H_NOTICES, H_FPS, H_SPEED, H_XYZ, KNIFE, K_KARAMBIT, K_BUTTERFLY, K_BAYONET, K_FINISH, OUTLINE_ESP, NAMETAGS, ESP_2D, ESP_2D_HEALTH, TAG_ITEMS, ENTITY_ESP, EE_HOSTILE, EE_NEUTRAL, EE_PASSIVE, EE_PLAYERS, EE_OTHER, STORAGE_THEME];
static XRAY_ACTIVE: AtomicBool = AtomicBool::new(false);
const STORAGE_OUTLINE: usize = 0;
const STORAGE_FILL: usize = 1;
const STORAGE_TRACER: usize = 2;
const PLAYER_OUTLINE: usize = 3;
const PLAYER_FILL: usize = 4;
const PLAYER_TRACER: usize = 5;
const ENTITY_OUTLINE: usize = 9;
const ENTITY_FILL: usize = 10;
const ENTITY_TRACER: usize = 11;
const ORE_OUTLINE: usize = 6;

const STORAGE_TYPES: [(&str, &str); 9] = [
    ("Chest", "chest"), ("Trapped Chest", "trapped_chest"),
    ("Ender Chest", "ender_chest"), ("Shulker Box", "shulker_box"),
    ("Barrel", "barrel"), ("Hopper", "hopper"),
    ("Dispenser", "dispenser"), ("Dropper", "dropper"),
    ("Mob Spawner", "mob_spawner"),
];
const SPAWNER: usize = STORAGE_TYPES.len() - 1;

const VANILLA_STORAGE: [u32; STORAGE_TYPES.len()] = [
    0xFFC8_8A32, 0xFFB5_4A2C, 0xFF1F_6F66, 0xFF97_6797,
    0xFF8B_6537, 0xFF5A_5A60, 0xFF8C_8C8C, 0xFFA8_A8A8,
    0xFF2E_4A66,
];

fn storage_color(kind: usize, themed: bool) -> u32 {
    if !themed {
        return VANILLA_STORAGE[kind];
    }
    if kind != SPAWNER {
        return theme::ramp(kind, SPAWNER);
    }
    static STARTED: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    let turns = STARTED.get_or_init(Instant::now).elapsed().as_secs_f64() * 0.35;
    let channel = |shift: f64| {
        let k = (shift + turns * 6.0).rem_euclid(6.0);
        (255.0 * (1.0 - k.min(4.0 - k).clamp(0.0, 1.0))) as u32
    };
    0xFF00_0000 | (channel(5.0) << 16) | (channel(3.0) << 8) | channel(1.0)
}
const ALPHA: usize = 4;
const SWING_TICKS: i32 = 6;
const COLUMNS: [(&str, &[usize]); 3] = [
    ("Misc", &[FREELOOK, ZOOMING, FREECAM, SWINGING, SPRINT, HIDE_ARMOR, NAME_CHANGER, HUD]),
    ("Render", &[ESP, ORE_ESP, PLAYER_ESP, OUTLINE_ESP, ESP_2D, ENTITY_ESP, NAMETAGS, XRAY]),
    ("Visuals", &[SPACE_SKY, PUDDLES, STARDUST, JUMP_CIRCLES, MOTION_TRAIL, TARGET_ESP, COSMETICS, GLASS_BODY, KNIFE, HIT_PARTICLES, THEME]),
];

const SLIDERS: [(&str, f64, f64, f64); 6] = [
    ("Distance", MIN_DISTANCE, MAX_DISTANCE, 0.5),
    ("Amount", 2.0, 10.0, 0.5),
    ("Speed", 2.0, 40.0, 0.5),
    ("Haste", -3.0, 4.0, 1.0),
    ("Fill Alpha", 0.0, 255.0, 5.0),
    ("Glow", 20.0, 255.0, 5.0),
];
const DISTANCE: usize = 0;
const AMOUNT: usize = 1;
const SPEED: usize = 2;
const HASTE: usize = 3;
const GLOW: usize = 5;

fn slider(module: usize) -> Option<usize> {
    match module {
        FREELOOK => Some(DISTANCE),
        ZOOMING => Some(AMOUNT),
        FREECAM => Some(SPEED),
        SWINGING => Some(HASTE),
        JUMP_CIRCLES | JUMP_PULSE | MOTION_TRAIL | HALO | STARDUST | TARGET_ESP | COSMETICS | HIT_PARTICLES | GLASS_BODY => Some(GLOW),
        _ => None,
    }
}

struct State {
    on: [bool; MODULES],
    theme: usize,
    hide_elytra: bool,
    replacement_name: String,
    name_edit: Option<String>,
    name_selected: bool,
    local_name: String,
    local_uuid: Option<u128>,
    values: [f64; 6],
    glow: [f64; MODULES],
    alpha: [f64; MODULES],
    esp_options: [bool; 12],
    ore_types: [bool; ores::COUNT],
    storage_types: [bool; STORAGE_TYPES.len()],
    ore_scan: Option<ores::Scan>,
    ore_blocks: Vec<([i32; 3], usize)>,
    thru_walls: bool,
    hold: [bool; 2],
    open: [bool; MODULES],
    binding: Option<usize>,
    new_key: Option<(usize, String)>,
    dragging: Option<(usize, usize)>,
    menu_scroll: [f32; 3],
    menu_scroll_limit: [f32; 3],
    anim: Anim,
    dropdown: [bool; MODULES],
    loaded: bool,
    dirty: bool,
    previous: Option<CameraType>,
    ready: bool,
    yaw: f64,
    pitch: f64,
    player_pitch: f64,
    zoom: f64,
    speed_scroll: f64,
    zoom_scroll: f64,
    free: Option<([f64; 3], Instant, [f64; 3])>,
    storage: Vec<([i32; 3], usize)>,
    players: Vec<(EntityRef, [f64; 2])>,
    entities: Vec<(EntityRef, usize)>,
    nametags: Vec<(EntityRef, bool)>,
    scan_in: u32,
    storage_tiles: std::collections::HashMap<(i32, i32), Vec<([i32; 3], usize)>>,
    storage_scan: Option<([i32; 3], i32, VecDeque<(i32, i32)>)>,
    movement: [f64; 3],
    fast: bool,
    swings: [Swing; 2],
    visual_player: Option<EntityRef>,
    last_visual_pos: Option<[f64; 3]>,
    grounded_grace: u8,
    jump_cooldown: u8,
    jumps: VecDeque<( [f64; 3], Instant )>,
    pulses: VecDeque<(Instant, [f64; 3], Vec<PulseBlock>)>,
    trail: VecDeque<([f64; 3], Instant)>,
    wet_pipeline: Option<mod_api::RenderPipelineRef>,
    target: Option<(EntityRef, Instant)>,
    hits: VecDeque<(Instant, [f64; 3], u32)>,
}

#[derive(Clone, Copy, Default)]
struct Swing {
    last: f32,
    started: Option<Instant>,
}

impl Default for State {
    fn default() -> Self {
        State {
            on: { let mut on = [false; MODULES]; on[JUMP_RING] = true; on[JUMP_PULSE] = true; for part in options(HUD) { on[*part] = true; } on[HUD] = true; on[THEME] = true; on[K_KARAMBIT] = true; on[K_FINISH] = true; on[PARTICLES] = true; on[TRAILS] = true; on[ESP_2D_HEALTH] = true; for part in ENTITY_GROUPS { on[part] = true; } on[STORAGE_THEME] = true; on[TAG_ITEMS] = true; for part in options(TARGET_ESP) { on[*part] = true; } on },
            theme: 0,
            hide_elytra: true,
            replacement_name: "Player".into(),
            name_edit: None,
            name_selected: false,
            local_name: String::new(),
            local_uuid: None,
            values: [4.0, 4.0, 10.0, 0.0, 90.0, 180.0],
            glow: [180.0; MODULES],
            alpha: [90.0; MODULES],
            esp_options: [true, false, false, true, false, false, true, false, false, true, false, false],
            ore_types: [true; ores::COUNT],
            storage_types: [true; STORAGE_TYPES.len()],
            ore_scan: None,
            ore_blocks: Vec::new(),
            thru_walls: false,
            hold: [false; 2],
            open: [false; MODULES],
            binding: None,
            new_key: None,
            dragging: None,
            menu_scroll: [0.0; 3],
            menu_scroll_limit: [0.0; 3],
            dropdown: [false; MODULES],
            anim: Anim::default(),
            loaded: false,
            dirty: false,
            previous: None,
            ready: false,
            yaw: 0.0,
            pitch: 0.0,
            player_pitch: 0.0,
            zoom: 0.0,
            speed_scroll: 1.0,
            zoom_scroll: 1.0,
            free: None,
            storage: Vec::new(),
            players: Vec::new(),
            entities: Vec::new(),
            nametags: Vec::new(),
            scan_in: 0,
            storage_tiles: Default::default(),
            storage_scan: None,
            movement: [0.0; 3],
            fast: false,
            swings: [Swing::default(); 2],
            visual_player: None,
            last_visual_pos: None,
            grounded_grace: 0,
            jump_cooldown: 0,
            jumps: VecDeque::new(),
            pulses: VecDeque::new(),
            trail: VecDeque::new(),
            wet_pipeline: None,
            target: None,
            hits: VecDeque::new(),
        }
    }
}

impl State {
    fn reset_camera(&mut self) {
        self.previous = None;
        self.ready = false;
        self.yaw = 0.0;
        self.pitch = 0.0;
        self.zoom = 0.0;
        self.speed_scroll = 1.0;
        self.free = None;
        self.movement = [0.0; 3];
    }

    fn slider_value(&self, module: usize, index: usize) -> f64 {
        match index { GLOW => self.glow[module], ALPHA => self.alpha[module], _ => self.values[index] }
    }

    fn set_slider(&mut self, module: usize, index: usize, value: f64) {
        match index { GLOW => self.glow[module] = value, ALPHA => self.alpha[module] = value, _ => self.values[index] = value }
    }

    fn follow_key(&mut self, host: &dyn ClientHost, module: usize) {
        if self.hold[module] {
            self.on[module] = host.is_down(ID, KEYS[module]);
        }
    }

    fn toggle(&mut self, module: usize) {
        if KNIVES.contains(&module) {
            for other in KNIVES { self.on[other] = other == module; }
        } else {
            self.on[module] = !self.on[module];
        }
        self.dirty = true;
    }

    fn load(&mut self, path: &PathBuf) {
        let Ok(text) = std::fs::read_to_string(path) else { return };
        for line in text.lines() {
            let Some((name, value)) = line.split_once('=') else { continue };
            if name == "replacement_name" { let v: String = value.chars().filter(|c| !c.is_control()).take(32).collect(); if !v.is_empty() { self.replacement_name = v; } }
            if name == "hide_elytra" { self.hide_elytra = value == "true"; }
            if name == "visual_theme" {
                if let Ok(index) = value.parse::<usize>() { self.theme = index.min(theme::NAMES.len() - 1); }
            }
            if name == "hold_look" { self.hold[FREELOOK] = value == "true"; }
            if name == "hold_zoom" { self.hold[ZOOMING] = value == "true"; }
            if name == "thru_walls" {
                self.thru_walls = value == "true";
            }
            for i in PERSISTED {
                if i != FREELOOK && i != ZOOMING && name == KEYS[i] {
                    self.on[i] = value == "true";
                }
            }
            for (i, option) in ["storage_outline", "storage_fill", "storage_tracer", "player_outline", "player_fill", "player_tracer", "ore_outline", "ore_fill", "ore_tracer", "entity_outline", "entity_fill", "entity_tracer"].iter().enumerate() {
                if name == *option { self.esp_options[i] = value == "true"; }
            }
            for (i, (_, id)) in STORAGE_TYPES.iter().enumerate() {
                if name == format!("storage_type_{id}") { self.storage_types[i] = value == "true"; }
            }
            for i in 0..ores::COUNT {
                if name == format!("ore_type_{}", ores::TYPES[i].0) { self.ore_types[i] = value == "true"; }
            }
            for i in 0..MODULES {
                for (prefix, index) in [("glow", GLOW), ("alpha", ALPHA)] {
                    if name == format!("{prefix}_{}", KEYS[i]) {
                        if let Ok(v) = value.parse::<f64>() {
                            let (_, low, high, _) = SLIDERS[index];
                            self.set_slider(i, index, v.clamp(low, high));
                        }
                    }
                }
            }
            for (i, (slider, low, high, _)) in SLIDERS.iter().enumerate() {
                if name == *slider {
                    if let Ok(v) = value.parse::<f64>() {
                        self.values[i] = v.clamp(*low, *high);
                        if i == GLOW { self.glow.fill(self.values[i]); }
                        if i == ALPHA { self.alpha.fill(self.values[i]); }
                    }
                }
            }
        }
    }

    fn save(&self, path: &PathBuf) {
        let mut text = format!("thru_walls={}\nvisual_theme={}\nhide_elytra={}\n", self.thru_walls, self.theme, self.hide_elytra);
        text += &format!("replacement_name={}\n", self.replacement_name);
        text += &format!("hold_look={}\nhold_zoom={}\n", self.hold[FREELOOK], self.hold[ZOOMING]);
        for i in PERSISTED {
            text += &format!("{}={}\n", KEYS[i], self.on[i]);
        }
        for (i, name) in ["storage_outline", "storage_fill", "storage_tracer", "player_outline", "player_fill", "player_tracer", "ore_outline", "ore_fill", "ore_tracer", "entity_outline", "entity_fill", "entity_tracer"].iter().enumerate() {
            text += &format!("{}={}\n", name, self.esp_options[i]);
        }
        for (i, (name, ..)) in SLIDERS.iter().enumerate() {
            text += &format!("{name}={}\n", self.values[i]);
        }
        for (i, (_, id)) in STORAGE_TYPES.iter().enumerate() {
            text += &format!("storage_type_{id}={}\n", self.storage_types[i]);
        }
        for i in 0..ores::COUNT {
            text += &format!("ore_type_{}={}\n", ores::TYPES[i].0, self.ore_types[i]);
        }
        for i in 0..MODULES {
            text += &format!("glow_{}={}\nalpha_{}={}\n", KEYS[i], self.glow[i], KEYS[i], self.alpha[i]);
        }
        if let Some(folder) = path.parent() {
            let _ = std::fs::create_dir_all(folder);
        }
        let _ = std::fs::write(path, text);
    }
}

#[derive(Default)]
struct Mod {
    state: Mutex<State>,
}

struct XrayPart;

#[mod_api::horizon_part]
impl mod_api::BlockPart for XrayPart {
    fn block_render_visibility(&self, _: &dyn ClientHost, event: &mut mod_api::BlockRenderVisibilityEvent) {
        if XRAY_ACTIVE.load(Ordering::Relaxed) { event.hidden = true; }
    }
}

const XRAY_TERRAIN: &[&str] = &[
    "minecraft:stone", "minecraft:granite", "minecraft:diorite", "minecraft:andesite",
    "minecraft:deepslate", "minecraft:tuff", "minecraft:calcite", "minecraft:bedrock",
    "minecraft:dirt", "minecraft:grass_block", "minecraft:coarse_dirt", "minecraft:rooted_dirt",
    "minecraft:podzol", "minecraft:mycelium", "minecraft:mud", "minecraft:gravel",
    "minecraft:sand", "minecraft:red_sand", "minecraft:sandstone", "minecraft:red_sandstone",
    "minecraft:terracotta", "minecraft:clay", "minecraft:ice", "minecraft:snow_block",
    "minecraft:packed_ice", "minecraft:blue_ice", "minecraft:snow", "minecraft:powder_snow",
    "minecraft:netherrack", "minecraft:basalt", "minecraft:smooth_basalt", "minecraft:blackstone",
    "minecraft:soul_sand", "minecraft:soul_soil", "minecraft:end_stone",
    "minecraft:short_grass", "minecraft:tall_grass", "minecraft:fern", "minecraft:large_fern",
    "minecraft:vine", "minecraft:glow_lichen", "minecraft:seagrass", "minecraft:tall_seagrass",
    "minecraft:kelp", "minecraft:kelp_plant", "minecraft:lily_pad", "minecraft:cactus",
    "minecraft:sugar_cane", "minecraft:bamboo", "minecraft:bamboo_sapling",
    "minecraft:brown_mushroom", "minecraft:red_mushroom", "minecraft:brown_mushroom_block",
    "minecraft:red_mushroom_block", "minecraft:mushroom_stem", "minecraft:dripstone_block",
    "minecraft:pointed_dripstone", "minecraft:moss_block", "minecraft:moss_carpet",
    "minecraft:azalea", "minecraft:flowering_azalea", "minecraft:crimson_nylium",
    "minecraft:warped_nylium", "minecraft:nether_wart_block", "minecraft:warped_wart_block",
    "minecraft:crimson_fungus", "minecraft:warped_fungus", "minecraft:crimson_roots",
    "minecraft:warped_roots", "minecraft:nether_sprouts", "minecraft:shroomlight",
    "minecraft:chorus_plant", "minecraft:chorus_flower", "minecraft:sea_pickle",
];
const XRAY_TAGS: &[&str] = &[
    "minecraft:base_stone_overworld", "minecraft:base_stone_nether", "minecraft:dirt",
    "minecraft:sand", "minecraft:logs", "minecraft:leaves", "minecraft:flowers",
    "minecraft:terracotta",
];

impl Mod {
    fn resolve_pipelines(&self, host: &dyn ClientHost) {
        let resolve = |name| mod_api::Identifier::parse(name).ok()
            .and_then(|id| host.render_assets().render_pipeline(&id).ok());
        let mut s = self.state();
        s.wet_pipeline = resolve("spatial:wet_ground");
    }

    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap()
    }

    fn scan_storage(&self, host: &dyn ClientHost) {
        let Some(at) = host.local_player().and_then(|p| p.entity().position(host)) else {
            let mut s = self.state();
            s.storage.clear(); s.storage_tiles.clear(); s.storage_scan = None;
            return;
        };
        let radius = host.graphics_options().render_distance.clamp(2, 64);
        let chunk = [(at[0].floor() as i32).div_euclid(16), (at[2].floor() as i32).div_euclid(16)];
        let tile = [chunk[0].div_euclid(8), chunk[1].div_euclid(8)];
        let mut s = self.state();
        let restart = s.storage_scan.as_ref().is_none_or(|(origin, r, pending)| {
            origin[0] != tile[0] || origin[2] != tile[1] || *r != radius || pending.is_empty()
        });
        if restart {
            let low = [(chunk[0]-radius).div_euclid(8), (chunk[1]-radius).div_euclid(8)];
            let high = [(chunk[0]+radius).div_euclid(8), (chunk[1]+radius).div_euclid(8)];
            s.storage_tiles.retain(|&(x,z), _| x >= low[0] && x <= high[0] && z >= low[1] && z <= high[1]);
            let mut tiles = Vec::new();
            for x in low[0]..=high[0] { for z in low[1]..=high[1] { tiles.push((x,z)); } }
            tiles.sort_by_key(|&(x,z)| (x*8+4-chunk[0]).pow(2) + (z*8+4-chunk[1]).pow(2));
            s.storage_scan = Some(([tile[0], 0, tile[1]], radius, tiles.into()));
        }
        let batch: Vec<_> = (0..4).filter_map(|_| s.storage_scan.as_mut()?.2.pop_front()).collect();
        drop(s);
        let results: Vec<_> = batch.into_iter().map(|tile| (tile, find_storage(host, tile))).collect();
        let mut s = self.state();
        for (tile, found) in results { s.storage_tiles.insert(tile, found); }
        let mut found: Vec<_> = s.storage_tiles.values().flat_map(|v| v.iter().copied()).collect();
        found.sort_by_key(|(pos, _)| (0..3).map(|i| (f64::from(pos[i])-at[i]).powi(2)).sum::<f64>() as i64);
        s.storage = found;
    }

    fn update_visuals(&self, host: &mut dyn ClientHost) {
        let mut s = self.state();
        if XRAY_ACTIVE.swap(s.on[XRAY], Ordering::Relaxed) != s.on[XRAY] {
            host.refresh_render_visibility();
        }

        let now = Instant::now();
        let player = if s.on[JUMP_CIRCLES] || s.on[MOTION_TRAIL] || s.on[HALO] {
            host.local_player().map(|p| p.entity())
        } else { None };
        if player != s.visual_player {
            s.visual_player = player;
            s.last_visual_pos = None;
            s.grounded_grace = 0;
            s.jump_cooldown = 0;
            s.jumps.clear();
            s.pulses.clear();
            s.trail.clear();
        }
        let Some(entity) = player else { return };
        let Some(pos) = entity.position(host) else { return };
        if s.on[JUMP_CIRCLES] {
            let grounded = standing_on_block(host, pos);
            s.jump_cooldown = s.jump_cooldown.saturating_sub(1);
            if grounded { s.grounded_grace = 4; }
            else { s.grounded_grace = s.grounded_grace.saturating_sub(1); }
            if let Some(previous) = s.last_visual_pos {
                let rise = pos[1] - previous[1];
                if !grounded && s.grounded_grace > 0 && s.jump_cooldown == 0 && rise > 0.10 && rise < 1.0 {
                    s.jumps.push_back((previous, now));
                    if s.on[JUMP_PULSE] {
                        s.pulses.push_back((now, previous, block_tops(host, previous)));
                    }
                    s.jump_cooldown = 8;
                    s.grounded_grace = 0;
                }
            }
        } else {
            s.grounded_grace = 0;
            s.jumps.clear();
        }
        s.last_visual_pos = Some(pos);
        if !s.on[JUMP_CIRCLES] || !s.on[JUMP_PULSE] { s.pulses.clear(); }
        s.pulses.retain(|(at, ..)| now.duration_since(*at).as_secs_f64() < PULSE_SECONDS);
        while s.pulses.len() > 4 { s.pulses.pop_front(); }
        s.jumps.retain(|(_, at)| now.duration_since(*at).as_secs_f64() < 0.9);
        while s.jumps.len() > 8 { s.jumps.pop_front(); }
        if s.on[MOTION_TRAIL] && !matches!(host.camera_type(), CameraType::FirstPerson) {
            let pos = body_point(pos, host, 1.0, 0.0, 1.0, 0.0);
            if let Some((last, _)) = s.trail.back() {
                let distance = distance_squared(*last, pos);
                if distance > 64.0 { s.trail.clear(); }
            }
            let moved = s.trail.back().is_none_or(|(last, _)| distance_squared(*last, pos) > 0.0004);
            if moved { s.trail.push_back((pos, now)); }
            s.trail.retain(|(_, at)| now.duration_since(*at).as_secs_f64() < 1.2);
            while s.trail.len() > 32 { s.trail.pop_front(); }
        } else { s.trail.clear(); }
    }
}

const COL_W: f32 = 220.0;
const COL_GAP: f32 = 15.0;
const MAX_H: f32 = 657.0;
const HEADER_H: f32 = 55.0;
const INSET: f32 = 8.0;
const ROW_H: f32 = 43.0;
const ROW_GAP: f32 = 7.0;
const SCALES: [f32; 3] = [0.95, 1.2, 1.6];
const ORDER: [usize; 3] = [1, 2, 0];

#[derive(Clone, Copy)]
struct View {
    f: f32,
    px: f32,
    step: usize,
    size: [f32; 2],
}

impl View {
    fn new(host: &dyn ClientHost, screen: [f32; 4]) -> View {
        let gui = host.gui_scale().unwrap_or(2).max(1) as f32;
        let tall = screen[3] * gui;
        let step = if tall >= 2000.0 { 2 } else if tall >= 1300.0 { 1 } else { 0 };
        let k = SCALES[step];
        View { f: k / gui, px: 1.0 / gui, step, size: [screen[2] * gui / k, screen[3] * gui / k] }
    }
}

#[derive(Default)]
struct Anim {
    last: Option<Instant>,
    dt: f32,
    opened: Option<Instant>,
    closing: Option<Instant>,
    open: Vec<f32>,
    list: Vec<f32>,
    on: Vec<f32>,
    sliders: std::collections::HashMap<(usize, usize), f32>,
    scroll: [f32; 3],
}

const OPEN_SECONDS: f32 = 0.18;
const CLOSE_SECONDS: f32 = 0.14;

fn approach(value: &mut f32, target: f32, speed: f32, dt: f32) {
    *value += (target - *value) * (1.0 - (-speed * dt).exp());
    if (target - *value).abs() < 0.002 { *value = target; }
}

impl Anim {
    fn shown(&self) -> f32 {
        let part = |at: Instant, length: f32| (at.elapsed().as_secs_f32() / length).clamp(0.0, 1.0);
        let t = match (self.closing, self.opened) {
            (Some(at), _) => 1.0 - part(at, CLOSE_SECONDS),
            (None, Some(at)) => part(at, OPEN_SECONDS),
            _ => 1.0,
        };
        1.0 - (1.0 - t).powi(3)
    }
}

impl State {
    fn animate(&mut self) {
        let now = Instant::now();
        let is_open = |s: &State, m: usize| if s.open[m] { 1.0 } else { 0.0 };
        let is_on = |s: &State, m: usize| if s.on[m] { 1.0 } else { 0.0 };
        let has_list = |s: &State, m: usize| if s.dropdown[m] { 1.0 } else { 0.0 };
        let Some(last) = self.anim.last else {
            self.anim.open = (0..MODULES).map(|m| is_open(self, m)).collect();
            self.anim.on = (0..MODULES).map(|m| is_on(self, m)).collect();
            self.anim.list = (0..MODULES).map(|m| has_list(self, m)).collect();
            self.anim.sliders.clear();
            self.anim.scroll = self.menu_scroll;
            self.anim.closing = None;
            self.anim.opened = Some(now);
            self.anim.last = Some(now);
            return;
        };
        let dt = now.duration_since(last).as_secs_f32().min(0.1);
        self.anim.last = Some(now);
        self.anim.dt = dt;
        for m in 0..MODULES {
            let (open, on, list) = (is_open(self, m), is_on(self, m), has_list(self, m));
            approach(&mut self.anim.open[m], open, 16.0, dt);
            approach(&mut self.anim.on[m], on, 18.0, dt);
            approach(&mut self.anim.list[m], list, 16.0, dt);
        }
        for column in 0..self.menu_scroll.len() {
            approach(&mut self.anim.scroll[column], self.menu_scroll[column], 20.0, dt);
        }
    }

    fn glide(&mut self, key: (usize, usize)) {
        let (i, m) = key;
        let (_, low, high, _) = SLIDERS[i];
        let target = ((self.slider_value(m, i) - low) / (high - low)).clamp(0.0, 1.0) as f32;
        let dt = self.anim.dt;
        approach(self.anim.sliders.entry(key).or_insert(target), target, 22.0, dt);
    }
}

#[derive(Clone, Copy)]
enum Part {
    Card,
    Clip,
    Unclip,
    Header(usize),
    Tile(usize),
    Module(usize),
    Walls,
    Hold(usize),
    Slider(usize, usize),
    EspOption(usize),
    Dropdown(usize),
    OreType(usize),
    StorageType(usize),
    ListOption(usize),
    ThemeOption(usize),
    Elytra,
    Option(usize),
    NameField,
    Key(usize),
}

fn settings(m: usize) -> Vec<(f32, Part)> {
    let mut v = Vec::new();
    let esp = m == ESP || m == PLAYER_ESP || m == ORE_ESP || m == ENTITY_ESP;
    if esp {
        let base = if m == ESP { STORAGE_OUTLINE } else if m == PLAYER_ESP { PLAYER_OUTLINE } else if m == ENTITY_ESP { ENTITY_OUTLINE } else { ORE_OUTLINE };
        for option in base..base + 3 { v.push((30.0, Part::EspOption(option))); }
        v.push((43.0, Part::Slider(ALPHA, m)));
    }
    let dropdown_here = m == ESP || m == ORE_ESP || m == THEME || listed(m);
    if slider(m).is_some() || m == FREELOOK || m == HIDE_ARMOR || m == NAME_CHANGER || dropdown_here || !options(m).is_empty() {
        if m == FREELOOK { v.push((30.0, Part::Walls)); }
        if m == FREELOOK || m == ZOOMING { v.push((30.0, Part::Hold(m))); }
        if let Some(i) = slider(m) { v.push((43.0, Part::Slider(i, m))); }
        if m == HIDE_ARMOR { v.push((30.0, Part::Elytra)); }
        if !listed(m) { for &o in options(m) { v.push((30.0, Part::Option(o))); } }
        if m == NAME_CHANGER { v.push((62.0, Part::NameField)); }
        if dropdown_here {
            v.push((58.0, Part::Dropdown(m)));
        }
    }
    v.push((30.0, Part::Key(m)));
    if m == KNIFE { v.push((30.0, Part::Key(K_INSPECT))); }
    v
}

fn list_length(m: usize) -> usize {
    match m {
        _ if listed(m) => options(m).len(),
        ESP => STORAGE_TYPES.len(),
        ORE_ESP => ores::COUNT,
        THEME => theme::NAMES.len(),
        _ => 0,
    }
}

fn list_height(m: usize, s: &State) -> f32 {
    list_length(m) as f32 * 26.0 * s.anim.list.get(m).copied().unwrap_or(0.0)
}

fn module_height(m: usize, s: &State) -> f32 {
    let open = s.anim.open.get(m).copied().unwrap_or(0.0);
    if open <= 0.0 { return ROW_H; }
    let full: f32 = settings(m).iter().map(|p| p.0).sum::<f32>() + list_height(m, s) + 8.0;
    ROW_H + full * open
}

fn content_height(s: &State, column: usize) -> f32 {
    COLUMNS[ORDER[column]].1.iter().map(|&m| module_height(m, s) + ROW_GAP).sum::<f32>() - ROW_GAP + INSET
}

fn card(view: View, s: &State, column: usize) -> [f32; 4] {
    let total = COL_W * 3.0 + COL_GAP * 2.0;
    let y = ((view.size[1] - MAX_H) / 2.0).floor().max(20.0);
    let h = (HEADER_H + content_height(s, column)).min(view.size[1] - y - 20.0);
    [((view.size[0] - total) / 2.0).floor() + column as f32 * (COL_W + COL_GAP), y, COL_W, h]
}

fn scroll_limit(view: View, s: &State, column: usize) -> f32 {
    (content_height(s, column) - (card(view, s, column)[3] - HEADER_H)).max(0.0)
}

fn layout(view: View, s: &State) -> Vec<([f32; 4], Part)> {
    let mut parts = Vec::new();
    for column in 0..ORDER.len() {
        let [x, y, w, h] = card(view, s, column);
        parts.push(([x, y, w, h], Part::Card));
        parts.push(([x, y, w, HEADER_H], Part::Header(column)));
        let mut top = y + HEADER_H - s.anim.scroll[column].clamp(0.0, scroll_limit(view, s, column));
        let (left, width) = (x + INSET, w - 2.0 * INSET);
        for &m in COLUMNS[ORDER[column]].1 {
            let height = module_height(m, s);
            parts.push(([left, top, width, height], Part::Tile(m)));
            parts.push(([left, top, width, ROW_H], Part::Module(m)));
            if height > ROW_H {
                parts.push(([left, top, width, height], Part::Clip));
                let mut at = top + ROW_H;
                for (h, part) in settings(m) {
                    parts.push(([left, at, width, h], part));
                    at += h;
                    if let Part::Dropdown(_) = part {
                        let list = list_height(m, s);
                        if list > 0.0 {
                            let mut entry = at - 4.0;
                            parts.push(([left, entry, width, list], Part::Clip));
                            for i in 0..list_length(m) {
                                let part = match m {
                                    ESP => Part::StorageType(i),
                                    ORE_ESP => Part::OreType(i),
                                    _ if listed(m) => Part::ListOption(options(m)[i]),
                                    _ => Part::ThemeOption(i),
                                };
                                parts.push(([left, entry, width, 26.0], part));
                                entry += 26.0;
                            }
                            parts.push(([left, at, width, 0.0], Part::Unclip));
                            at += list;
                        }
                    }
                }
                parts.push(([left, top, width, 0.0], Part::Unclip));
            }
            top += height + ROW_GAP;
        }
    }
    parts
}

fn inside([x, y, w, h]: [f32; 4], [mx, my]: [f32; 2]) -> bool {
    mx >= x && mx < x + w && my >= y && my < y + h
}

fn outline([x, y, w, h]: [f32; 4], radius: f32, grow: f32) -> Vec<[f32; 2]> {
    use std::f32::consts::FRAC_PI_2;
    const STEPS: usize = 8;
    let corners = [(x + w - radius, y + h - radius), (x + radius, y + h - radius),
        (x + radius, y + radius), (x + w - radius, y + radius)];
    let r = (radius + grow).max(0.0);
    let mut points = Vec::with_capacity(4 * (STEPS + 1));
    for (quarter, (cx, cy)) in corners.into_iter().enumerate() {
        for step in 0..=STEPS {
            let a = (quarter as f32 + step as f32 / STEPS as f32) * FRAC_PI_2;
            points.push([cx + r * a.cos(), cy + r * a.sin()]);
        }
    }
    points
}

fn glyph(glyphs: &[[i16; 7]; 95], c: char) -> [i16; 7] {
    let index = (c as usize).checked_sub(32).filter(|i| *i < 95).unwrap_or('?' as usize - 32);
    glyphs[index]
}

struct Paint<'a> {
    draw: &'a mut dyn DrawContext,
    view: View,
    alpha: f32,
}

impl Paint<'_> {
    fn fade(&self, color: u32) -> u32 {
        let alpha = ((color >> 24) as f32 * self.alpha) as u32;
        (alpha << 24) | (color & 0x00FF_FFFF)
    }

    fn lift(&self) -> f32 {
        (1.0 - self.alpha) * 18.0
    }

    fn vertex(&self, p: [f32; 2], argb: u32) -> mod_api::GuiVertex {
        mod_api::GuiVertex { pos: [p[0] * self.view.f, (p[1] + self.lift()) * self.view.f], argb: self.fade(argb) }
    }

    fn clip(&mut self, [x, y, w, h]: [f32; 4]) -> bool {
        let f = self.view.f;
        self.draw.push_clip([x * f, (y + self.lift()) * f, w * f, h.max(0.0) * f]).is_ok()
    }

    fn rect(&mut self, rect: [f32; 4], radius: f32, color: u32) {
        let [x, y, w, h] = rect;
        if w <= 0.0 || h <= 0.0 { return; }
        let radius = radius.min(w / 2.0).min(h / 2.0).max(0.0);
        let soft = self.view.px / self.view.f;
        let inner = outline(rect, radius, -(soft / 2.0).min(radius));
        let outer = outline(rect, radius, soft / 2.0);
        let center = self.vertex([x + w / 2.0, y + h / 2.0], color);
        let clear = color & 0x00FF_FFFF;
        let mut mesh = Vec::with_capacity(inner.len() * 3);
        for i in 0..inner.len() {
            let j = (i + 1) % inner.len();
            let (a, b) = (self.vertex(inner[i], color), self.vertex(inner[j], color));
            let (c, d) = (self.vertex(outer[i], clear), self.vertex(outer[j], clear));
            mesh.extend([[center, a, b], [a, c, d], [a, d, b]]);
        }
        self.draw.triangles(&mesh);
    }

    fn outline(&mut self, rect: [f32; 4], radius: f32, color: u32) {
        let pixel = self.view.px / self.view.f;
        let clear = color & 0x00FF_FFFF;
        let rings = [(-1.5, clear), (-1.0, color), (-0.25, color), (0.25, clear)]
            .map(|(grow, c)| (outline(rect, radius, grow * pixel), c));
        let mut mesh = Vec::new();
        for pair in rings.windows(2) {
            let ((a, ac), (b, bc)) = (&pair[0], &pair[1]);
            for i in 0..a.len() {
                let j = (i + 1) % a.len();
                let (p, q) = (self.vertex(a[i], *ac), self.vertex(a[j], *ac));
                let (r, t) = (self.vertex(b[i], *bc), self.vertex(b[j], *bc));
                mesh.extend([[p, r, t], [p, t, q]]);
            }
        }
        self.draw.triangles(&mesh);
    }

    fn circle(&mut self, [x, y]: [f32; 2], r: f32, color: u32) {
        self.rect([x - r, y - r, r * 2.0, r * 2.0], r, color);
    }

    fn stamp(&mut self, icon: usize, [x, y]: [f32; 2], color: u32) {
        let View { f, px, step, .. } = self.view;
        let color = self.fade(color);
        if color >> 24 == 0 { return; }
        let [u, v, w, h] = menu_font::ICONS[step][icon].map(f32::from);
        let left = (x * f / px - w / 2.0).round();
        let top = ((y + self.lift()) * f / px - h / 2.0).round();
        self.draw.sprite("spatial:menu_font", [u, v, w, h], [left * px, top * px, w * px, h * px], Some(color));
    }

    fn field(&mut self, rect: [f32; 4], radius: f32) {
        self.rect(rect, radius, theme::ui(0x0FFF_FFFF));
        self.outline(rect, radius, theme::ui(0x1CFF_FFFF));
    }

    fn face(&self, weight: &str) -> &'static (i16, [[i16; 7]; 95]) {
        let style = match weight { "small" => 1, "bold" => 2, _ => 0 };
        &menu_font::FACES[self.view.step * 3 + style]
    }

    fn width(&self, value: &str, weight: &str) -> f32 {
        let (_, glyphs) = self.face(weight);
        let pixels: i32 = value.chars().map(|c| i32::from(glyph(glyphs, c)[6])).sum();
        pixels as f32 * self.view.px / self.view.f
    }

    fn text(&mut self, value: &str, weight: &str, [x, y]: [f32; 2], color: u32) {
        let View { f, px, .. } = self.view;
        let (cap, glyphs) = self.face(weight);
        let mut pen = (x * f / px).round();
        let baseline = ((y + self.lift()) * f / px + f32::from(*cap) / 2.0).round();
        let color = self.fade(color);
        if color >> 24 == 0 { return; }
        for c in value.chars() {
            let [u, v, w, h, left, top, advance] = glyph(glyphs, c).map(f32::from);
            if w > 0.0 && h > 0.0 {
                let at = [(pen + left) * px, (baseline + top) * px, w * px, h * px];
                if !self.draw.sprite("spatial:menu_font", [u, v, w, h], at, Some(color)) {
                    self.draw.text(value, [x * f, y * f - 4.0], color, false);
                    return;
                }
            }
            pen += advance;
        }
    }

    fn checkbox(&mut self, [x, y]: [f32; 2], on: bool) {
        let rect = [x - 6.5, y - 6.5, 13.0, 13.0];
        if on {
            self.rect(rect, 3.5, theme::shade(245.0, 255.0));
            self.stamp(1, [x, y], 0xFF11_1111);
        } else {
            self.field(rect, 3.5);
        }
    }

    fn chevron(&mut self, at: [f32; 2], up: bool) {
        self.stamp(if up { 3 } else { 2 }, at, 0xFF9A_9A9A);
    }

    fn icon(&mut self, column: usize, at: [f32; 2]) {
        let icon = match ORDER[column] { 1 => 4, 2 => 5, _ => 6 };
        self.stamp(icon, at, 0xFFF2_F2F2);
    }
}

const WHITE: u32 = 0xFFF2_F2F2;
const DIM: u32 = 0xFF87_8787;
const LABEL: u32 = 0xFFD6_D6D6;

fn draw_menu(p: &mut Paint, s: &State, parts: &[([f32; 4], Part)], key_name: &dyn Fn(usize) -> String) {
    let mut clipped = false;
    let mut clips = Vec::new();
    for &(rect, part) in parts {
        let [x, y, w, h] = rect;
        let right = x + w - 16.0;
        let mid = y + h / 2.0;
        match part {
            Part::Card => {
                if clipped { let _ = p.draw.pop_clip(); clipped = false; }
                let f = p.view.f;
                let lift = p.lift();
                p.draw.blur_region([x * f, (y + lift) * f, w * f, h * f], 12.0 * f, Some((18.0 * p.alpha).max(1.0)));
                p.rect(rect, 12.0, theme::ui(0xC40E_0E10));
                p.outline(rect, 12.0, theme::ui(0x26FF_FFFF));
            }
            Part::Header(column) => {
                let title = COLUMNS[ORDER[column]].0;
                let width = p.width(title, "bold") + 20.0;
                let start = x + (w - width) / 2.0;
                p.icon(column, [start + 6.0, y + 24.0]);
                p.text(title, "bold", [start + 20.0, y + 24.0], WHITE);
                let [cx, cy, cw, ch] = card(p.view, s, column);
                clipped = p.clip([cx, cy + HEADER_H, cw, ch - HEADER_H]);
            }
            Part::Tile(m) => {
                let lit = s.anim.on[m];
                p.rect(rect, 9.0, theme::ui(mix(0x07FF_FFFF, 0x16FF_FFFF, lit)));
                p.outline(rect, 9.0, theme::ui(mix(0x14FF_FFFF, 0x2EFF_FFFF, lit)));
            }
            Part::Clip => clips.push(p.clip(rect)),
            Part::Unclip => {
                if clips.pop() == Some(true) { let _ = p.draw.pop_clip(); }
            }
            Part::Module(m) => {
                let t = s.anim.on[m];
                p.text(NAMES[m], "medium", [x + 16.0, mid], mix(DIM, WHITE, t));
                let tx = x + w - 52.0;
                p.rect([tx, mid - 6.0, 21.0, 12.0], 6.0, mix(0xFF2E_2E33, theme::shade(245.0, 255.0), t));
                p.circle([tx + 6.0 + 9.0 * t, mid], 4.0, mix(0xFF6C_6C6C, 0xFF16_1616, t));
                let gear = mix(0xFF5A_5A5A, WHITE, t);
                p.stamp(0, [x + w - 18.0, mid], gear);
            }
            Part::Walls => {
                p.text("Through Walls", "medium", [x + 16.0, mid], LABEL);
                p.checkbox([right - 6.0, mid], s.thru_walls);
            }
            Part::Hold(m) => {
                p.text("Hold Mode", "medium", [x + 16.0, mid], LABEL);
                p.checkbox([right - 6.0, mid], s.hold[m]);
            }
            Part::EspOption(i) => {
                p.text(["Outline", "Fill", "Tracer"][i % 3], "medium", [x + 16.0, mid], LABEL);
                p.checkbox([right - 6.0, mid], s.esp_options[i]);
            }
            Part::Elytra => {
                p.text("Elytra", "medium", [x + 16.0, mid], LABEL);
                p.checkbox([right - 6.0, mid], s.hide_elytra);
            }
            Part::Option(i) => {
                p.text(NAMES[i], "medium", [x + 16.0, mid], LABEL);
                p.checkbox([right - 6.0, mid], s.on[i]);
            }
            Part::Slider(i, m) => {
                let (name, low, high, _) = SLIDERS[i];
                let value = s.slider_value(m, i);
                let shown = if i == HASTE || i == ALPHA { format!("{}", value as i32) } else { format!("{value:.1}") };
                let width = p.width(&shown, "medium");
                p.text(if i == HASTE { "Speed" } else { name }, "medium", [x + 16.0, y + 13.0], LABEL);
                p.field([right - width - 6.0, y + 4.0, width + 12.0, 18.0], 5.0);
                p.text(&shown, "medium", [right - width, y + 13.0], LABEL);
                let target = ((value - low) / (high - low)).clamp(0.0, 1.0) as f32;
                let t = s.anim.sliders.get(&(i, m)).copied().unwrap_or(target);
                let track = w - 32.0;
                p.rect([x + 16.0, y + 28.0, track, 4.0], 2.0, 0xFF2A_2A2A);
                p.rect([x + 16.0, y + 28.0, track * t, 4.0], 2.0, theme::shade(245.0, 255.0));
                p.circle([x + 16.0 + track * t, y + 30.0], 4.5, 0xFF0F_0F0F);
                p.circle([x + 16.0 + track * t, y + 30.0], 3.2, WHITE);
            }
            Part::Dropdown(m) => {
                let (label, value) = if listed(m) {
                    let count = options(m).iter().filter(|&&o| s.on[o]).count();
                    let label = match m { ENTITY_ESP => "Mobs", COSMETICS => "Items", JUMP_CIRCLES => "Effects", _ => "Parts" };
                    (label, format!("{count} selected"))
                } else if m == THEME {
                    ("Theme", theme::NAMES[s.theme].to_string())
                } else {
                    let list: &[bool] = if m == ESP { &s.storage_types } else { &s.ore_types };
                    let count = list.iter().filter(|on| **on).count();
                    (if m == ESP { "Blocks" } else { "Ores" }, format!("{count} selected"))
                };
                p.text(label, "medium", [x + 16.0, y + 12.0], LABEL);
                p.field([x + 16.0, y + 27.0, w - 32.0, 27.0 + list_height(m, s)], 6.0);
                p.text(&value, "small", [x + 25.0, y + 40.5], LABEL);
                p.chevron([right - 12.0, y + 40.5], s.dropdown[m]);
            }
            Part::ListOption(i) => {
                p.checkbox([x + 30.0, mid], s.on[i]);
                p.text(NAMES[i], "small", [x + 42.0, mid], LABEL);
                if let Some(group) = ENTITY_GROUPS.iter().position(|&g| g == i) {
                    p.circle([right - 10.0, mid], 3.5, GROUP_COLORS[group]);
                }
            }
            Part::StorageType(i) => {
                p.checkbox([x + 30.0, mid], s.storage_types[i]);
                p.text(STORAGE_TYPES[i].0, "small", [x + 42.0, mid], LABEL);
                p.circle([right - 10.0, mid], 3.5, storage_color(i, s.on[STORAGE_THEME]));
            }
            Part::OreType(i) => {
                p.checkbox([x + 30.0, mid], s.ore_types[i]);
                p.text(ores::TYPES[i].0, "small", [x + 42.0, mid], LABEL);
                p.circle([right - 10.0, mid], 3.5, ores::TYPES[i].1 | 0xFF00_0000);
            }
            Part::ThemeOption(i) => {
                p.checkbox([x + 30.0, mid], s.theme == i);
                p.text(theme::NAMES[i], "small", [x + 42.0, mid], LABEL);
            }
            Part::NameField => {
                p.text("Name", "medium", [x + 16.0, y + 12.0], LABEL);
                p.field([x + 16.0, y + 27.0, w - 32.0, 27.0], 6.0);
                let editing = s.name_edit.as_ref();
                let mut value = editing.unwrap_or(&s.replacement_name).clone();
                if editing.is_some() && !s.name_selected { value.push('|'); }
                while p.width(&value, "small") > w - 50.0 && !value.is_empty() { value.remove(0); }
                p.text(&value, "small", [x + 25.0, y + 40.5], if editing.is_some() { WHITE } else { DIM });
            }
            Part::Key(m) => {
                p.text(if m == K_INSPECT { "Inspect key" } else { "Keybind" }, "medium", [x + 16.0, mid], LABEL);
                let key = if s.binding == Some(m) { "...".to_string() } else { key_name(m) };
                let width = p.width(&key, "small");
                let badge = (width + 10.0).max(16.0);
                p.field([right - badge, mid - 8.0, badge, 16.0], 4.0);
                p.text(&key, "small", [right - (badge + width) / 2.0, mid], DIM);
            }
        }
    }
    if clipped { let _ = p.draw.pop_clip(); }
}

fn mix(a: u32, b: u32, t: f32) -> u32 {
    let channel = |shift: u32| {
        let (x, y) = (((a >> shift) & 255) as f32, ((b >> shift) & 255) as f32);
        ((x + (y - x) * t.clamp(0.0, 1.0)).round() as u32) << shift
    };
    channel(24) | channel(16) | channel(8) | channel(0)
}

#[mod_api::horizon_mod]
impl Hooks for Mod {
    fn register_render_pipelines(&self, _: &RegistrationContext, event: &mut mod_api::RegisterRenderPipelinesEvent<'_>) {
        let wet = mod_api::Identifier::parse("spatial:wet_ground").unwrap();
        event.pipelines.push(mod_api::RenderPipeline::new(
            wet.clone(), wet, mod_api::PipelineBlend::Translucent, WorldDepth::Tested,
        ).reads_scene_depth().reads_buffer("spatial_origin", 16).optional());
    }

    fn living_model_posed(&self, _: &dyn mod_api::LoopContext, event: &mut mod_api::LivingModelPosedEvent<'_>) {
        cosmetics::observe(event.entity, event.layer);
        let player = event.layer == "minecraft:player#main" || event.layer == "minecraft:player_slim#main";
        if player && cosmetics::is_local(event.entity.id) {
            if let (Some(head), Some(body)) = (event.model.pose_by_name("head"), event.model.pose_by_name("body")) {
                *BODY_POSE.lock().unwrap_or_else(|e| e.into_inner()) = (head.y, body.y, body.x_rot);
            }
            {
                let mut parts = PART_POSES.lock().unwrap_or_else(|e| e.into_inner());
                parts.1 = event.layer == "minecraft:player_slim#main";
                for (slot, name) in parts.0.iter_mut().zip(PART_NAMES) {
                    if let Some(p) = event.model.pose_by_name(name) {
                        *slot = [p.x, p.y, p.z, p.x_rot, p.y_rot, p.z_rot];
                    }
                }
            }
        }
    }

    fn client_setup(&self, host: &mut dyn ClientHost, _: &mut mod_api::ClientSetupEvent) {
        self.resolve_pipelines(host);
    }

    fn client_resources_reloaded(&self, host: &mut dyn ClientHost, _: &mut mod_api::ClientResourcesReloadedEvent) {
        self.resolve_pipelines(host);
    }

    fn register(&self, registrar: &mut dyn Registrar, _: &RegistrationContext) {
        for (id, key, label) in [
            ("menu", "key.keyboard.right.shift", "Open menu"),
            ("look", "key.keyboard.unknown", "Freelook"),
            ("zoom", "key.keyboard.unknown", "Zoom"),
            ("sprint", "key.keyboard.unknown", "Toggle Sprint"),
            ("freecam", "key.keyboard.unknown", "Freecam"),
            ("swing", "key.keyboard.unknown", "Swing Speed"),
            ("esp", "key.keyboard.unknown", "Storage ESP"),
            ("player_esp", "key.keyboard.unknown", "Player ESP"),
            ("xray", "key.keyboard.unknown", "X-ray"),
            ("jump_circles", "key.keyboard.unknown", "Jump Effects"),
            ("cosmetics", "key.keyboard.unknown", "Cosmetics"),
            ("glass_body", "key.keyboard.unknown", "Glass Body"),
            ("outline_esp", "key.keyboard.unknown", "Outline ESP"),
            ("nametags", "key.keyboard.unknown", "Nametags"),
            ("esp_2d", "key.keyboard.unknown", "2D ESP"),
            ("entity_esp", "key.keyboard.unknown", "Entity ESP"),
            ("hud", "key.keyboard.unknown", "HUD"),
            ("knife", "key.keyboard.unknown", "Knives"),
            ("knife_inspect", "key.keyboard.unknown", "Inspect knife"),
            ("motion_trail", "key.keyboard.unknown", "Trail"),
            ("lunar_puddles", "key.keyboard.unknown", "Wet Ground"),
            ("space_sky", "key.keyboard.unknown", "Space Sky"),
            ("stardust", "key.keyboard.unknown", "Ambience"),
            ("target_esp", "key.keyboard.unknown", "Target ESP"),
            ("hit_particles", "key.keyboard.unknown", "Hit Particles"),
            ("theme", "key.keyboard.unknown", "Theme"),
            ("hide_armor", "key.keyboard.unknown", "Hide Armor"),
            ("name_changer", "key.keyboard.unknown", "Name Changer"),
            ("ore_esp", "key.keyboard.unknown", "Ore ESP"),
        ] {
            registrar.register_key_mapping(KeyRegistration::new(id, key).label(label));
        }
        for &name in XRAY_TERRAIN {
            let block = registrar.block_key(name);
            registrar.block_part(block, XrayPart);
        }
        for &tag in XRAY_TAGS {
            registrar.block_part_tag(tag, XrayPart);
        }
    }

    fn render_gui_post(&self, host: &dyn ClientHost, event: &mut mod_api::RenderGuiPostEvent<'_>) {
        let s = self.state();
        let on = s.on;
        let target = s.target.filter(|(_, at)| at.elapsed().as_secs() < 5).map(|(entity, _)| entity);
        let mut tags = if on[NAMETAGS] { s.nametags.clone() } else { Vec::new() };
        if !on[TAG_ITEMS] { tags.retain(|&(_, item)| !item); }
        let boxed = if on[ESP_2D] { s.players.clone() } else { Vec::new() };
        drop(s);
        draw_esp_2d(host, &mut *event.draw, &boxed, on[ESP_2D_HEALTH]);
        draw_nametags(host, &mut *event.draw, &tags);
        if on[HUD] {
            draw_hud(host, &mut *event.draw, on, target);
        }
    }

    fn gui_layer_pre(&self, host: &dyn ClientHost, event: &mut mod_api::GuiLayerPreEvent<'_>) -> Flow {
        if event.layer != "minecraft:tab_list" && event.layer != "tab_list" { return Flow::Continue; }
        let s = self.state();
        if !s.on[NAME_CHANGER] || !host.is_key_down("key.keyboard.tab") { return Flow::Continue; }
        let Some(uuid) = s.local_uuid else { return Flow::Continue; };
        let Some(list) = host.client_session().client_tab_list() else { return Flow::Continue; };
        if !list.entries.iter().any(|entry| entry.uuid == uuid) { return Flow::Continue; }
        let name = s.local_name.clone();
        let replacement = s.replacement_name.clone();
        drop(s);
        let draw = &mut *event.draw;
        let [screen_w, _] = draw.size();
        let entries = list.entries;
        let count = entries.len().min(80);
        if count == 0 { return Flow::Continue; }
        let columns = count.div_ceil(20);
        let rows = count.div_ceil(columns);
        let mut names = Vec::with_capacity(count);
        for entry in entries.iter().take(count) {
            let mut display = entry.display.clone();
            if entry.uuid == uuid {
                if name.is_empty() || !display.plain().contains(&name) {
                    display = mod_api::Text::literal(replacement.clone());
                } else { replace_name_in_text(&mut display, &name, &replacement); }
            }
            names.push(display);
        }
        let widest = names.iter().map(|t| host.text_width(t).unwrap_or_else(|_| draw.text_width(&t.plain()) as i32))
            .max().unwrap_or(0) as f32;
        let cell = (widest + 20.0).min(((screen_w - 20.0 - (columns-1) as f32 * 4.0) / columns as f32).max(12.0));
        let width = cell * columns as f32 + (columns-1) as f32 * 4.0;
        let left = (screen_w - width) * 0.5;
        let mut y = 10.0;
        let mut text_draws = Vec::new();
        if let Some(header) = list.header {
            let w = host.text_width(&header).unwrap_or(0) as f32;
            text_draws.push(mod_api::GuiDraw::Text { text: header, x: ((screen_w-w)*0.5) as i32, y: y as i32, color: 0xFFFFFFFF, shadow: true });
            y += 12.0;
        }
        draw.fill([left-2.0, y-2.0, width+4.0, rows as f32*9.0+4.0], 0x90000000);
        for (i, display) in names.into_iter().enumerate() {
            let x = left + (i / rows) as f32 * (cell + 4.0);
            let row_y = y + (i % rows) as f32 * 9.0;
            draw.fill([x, row_y, cell, 8.0], 0x40333333);
            text_draws.push(mod_api::GuiDraw::Text { text: display, x: (x+2.0) as i32, y: row_y as i32, color: 0xFFFFFFFF, shadow: true });
            let ping = entries[i].latency;
            let bars = if ping < 0 { 0 } else if ping < 150 { 5 } else if ping < 300 { 4 } else if ping < 600 { 3 } else if ping < 1000 { 2 } else { 1 };
            for bar in 0..5 {
                let h = (bar+1) as f32 * 1.2;
                draw.fill([x+cell-10.0+bar as f32*1.8, row_y+7.0-h, 1.3, h],
                    if bar < bars { 0xFF55CC55 } else { 0xFF555555 });
            }
        }
        if let Some(footer) = list.footer {
            let w = host.text_width(&footer).unwrap_or(0) as f32;
            text_draws.push(mod_api::GuiDraw::Text { text: footer, x: ((screen_w-w)*0.5) as i32,
                y: (y+rows as f32*9.0+4.0) as i32, color: 0xFFFFFFFF, shadow: true });
        }
        let _ = draw.gui_paint(&text_draws);
        event.cancelled = true;
        Flow::Continue
    }

    fn render_worn_equipment(&self, host: &dyn ClientHost, event: &mut mod_api::RenderWornEquipmentEvent<'_>) {
        if !host.local_player().is_some_and(|p| p.entity().id() == event.entity.id) { return; }
        let s = self.state();
        use mod_api::{EquipmentRenderPart as Part, EquipmentRenderSlot as Slot};
        if !s.on[HIDE_ARMOR] && !s.on[GLASS_BODY] { return; }
        for slot in [Slot::Head, Slot::Chest, Slot::Legs, Slot::Feet] {
            event.equipment.hide(slot, Part::Base);
        }
        if s.on[HIDE_ARMOR] && s.hide_elytra { event.equipment.hide(Slot::Elytra, Part::Base); }
    }

    fn client_tick_post(&self, host: &mut dyn ClientHost, _: &mut ClientTickPostEvent) {
        let local_uuid = host.local_player().map(|p| p.uuid());
        let need_name = { let s = self.state(); s.local_uuid != local_uuid || s.local_name.is_empty() };
        let local_name = if need_name { local_uuid.and_then(|uuid| {
            host.client_session().client_tab_list()?.entries.into_iter().find(|entry| entry.uuid == uuid).map(|entry| entry.name)
        }) } else { None };
        let path = host.instance_dir().join("config").join("spatial.txt");
        let mut s = self.state();
        if s.local_uuid != local_uuid { s.local_name.clear(); s.local_uuid = local_uuid; }
        if let Some(name) = local_name { s.local_name = name; }
        if !s.loaded {
            s.load(&path);
            s.loaded = true;
        }
        if s.dirty && s.dragging.is_none() {
            s.save(&path);
            s.dirty = false;
        }
        let new_key = s.new_key.take();
        let scan_players = (s.on[PLAYER_ESP] || s.on[ESP_2D]) && s.scan_in == 0;
        let scan_tags = s.on[NAMETAGS] && s.scan_in == 0;
        let scan_entities = s.on[ENTITY_ESP] && s.scan_in == 0;
        if !s.on[ENTITY_ESP] { s.entities.clear(); }
        if !s.on[NAMETAGS] { s.nametags.clear(); }
        let tag_items = s.on[TAG_ITEMS];
        if s.scan_in == 0 { s.scan_in = 5; } else { s.scan_in -= 1; }
        if !s.on[ESP] {
            s.storage.clear();
            s.storage_tiles.clear();
            s.storage_scan = None;
        }
        let scan_storage = s.on[ESP];
        let scan_ores = s.on[ORE_ESP] && s.ore_types.iter().any(|enabled| *enabled);
        if !scan_ores { s.ore_scan = None; s.ore_blocks.clear(); }
        if !s.on[PLAYER_ESP] && !s.on[ESP_2D] { s.players.clear(); }
        drop(s);
        if scan_entities {
            let found = find_entities(host);
            self.state().entities = found;
        }
        if scan_storage { self.scan_storage(host); }
        if scan_ores {
            let mut s = self.state();
            let (scan, blocks) = ores::scan(host, s.ore_scan.take(), &s.ore_types.clone());
            s.ore_scan = scan;
            if let Some(blocks) = blocks { s.ore_blocks = blocks; }
        }
        if scan_players {
            let found = find_players(host);
            self.state().players = found;
        }
        if scan_tags {
            let found = find_nametags(host, tag_items);
            self.state().nametags = found;
        }
        if let Some((module, key)) = new_key {
            host.set_keybind(ID, KEYS[module], &key, 0);
        }
        for module in [ENTITY_ESP, FREELOOK, ZOOMING, SPRINT, FREECAM, SWINGING, ESP, PLAYER_ESP, XRAY, JUMP_CIRCLES, MOTION_TRAIL, PUDDLES, SPACE_SKY, STARDUST, TARGET_ESP, HIT_PARTICLES, THEME, HIDE_ARMOR, NAME_CHANGER, ORE_ESP, COSMETICS, GLASS_BODY, OUTLINE_ESP, NAMETAGS, ESP_2D, HUD, KNIFE] {
            let clicked = host.consume_click(ID, KEYS[module]);
            let held_mode = (module == FREELOOK || module == ZOOMING) && self.state().hold[module];
            if clicked && !held_mode {
                self.state().toggle(module);
            }
        }
        for module in [FREELOOK, ZOOMING] {
            self.state().follow_key(host, module);
        }
        {
            let mut s = self.state();
            s.hits.retain(|(at, _, _)| at.elapsed().as_secs_f64() < 0.75);
            if !s.on[HIT_PARTICLES] { s.hits.clear(); }
            if s.on[TARGET_ESP] {
                if let Some(mod_api::CrosshairTarget::Entity { entity, .. }) = host.crosshair_target() {
                    if host.local_player().is_none_or(|p| p.entity() != entity) {
                        s.target = Some((entity, Instant::now()));
                    }
                }
                if s.target.is_some_and(|(_, seen)| seen.elapsed().as_secs_f32() > 0.325) { s.target = None; }
            } else { s.target = None; }
        }
        { let s = self.state(); theme::set(if s.on[THEME] { s.theme } else { 0 }); }
        {
            let position = host.local_player().and_then(|p| frame_position(p.entity(), host, 1.0));
            cosmetics::update(host, position);
        }
        if let Some([yaw, pitch]) = host.local_rotation() {
            knife::tick(yaw, pitch);
        }
        self.update_visuals(host);
        {
            let mut s = self.state();
            if host.mod_screen() != Some(ID) {
                s.anim.last = None;
                s.anim.closing = None;
            } else if s.anim.closing.is_some_and(|at| at.elapsed().as_secs_f32() >= CLOSE_SECONDS) {
                s.anim.last = None;
                s.anim.closing = None;
                drop(s);
                host.mod_screen_close(ID);
            }
        }
        if host.consume_click(ID, KEYS[K_INSPECT]) {
            knife::inspect();
        }
        if host.consume_click(ID, "menu") {
            host.mod_screen_open(ID);
        }
    }

    fn client_attack_target(&self, host: &mut dyn ClientHost, event: &mut mod_api::ClientAttackTargetEvent<'_>) -> Flow {
        let mut s = self.state();
        if s.on[HIT_PARTICLES] {
            for &entity in event.targets.iter() {
                let point = match host.crosshair_target() {
                    Some(mod_api::CrosshairTarget::Entity { entity: hit, point }) if hit == entity => Some(point),
                    _ => frame_bounds(entity, host, 1.0).map(center_of),
                };
                if let Some(point) = point {
                    s.hits.push_back((Instant::now(), point, entity.id()));
                }
            }
            while s.hits.len() > 32 { s.hits.pop_front(); }
        }
        Flow::Continue
    }

    fn client_living_hurt(&self, host: &mut dyn ClientHost, event: &mut mod_api::ClientLivingHurtEvent) {
        let mut s = self.state();
        if !s.on[HIT_PARTICLES] { return; }
        let Some(local) = host.local_player().map(|p| p.entity()) else { return };
        if event.causing_entity != Some(local) || event.entity == local { return; }
        if s.hits.iter().any(|(at, _, id)| *id == event.entity.id() && at.elapsed().as_secs_f64() < 0.3) { return; }
        let point = match host.crosshair_target() {
            Some(mod_api::CrosshairTarget::Entity { entity, point }) if entity == event.entity => Some(point),
            _ => frame_bounds(event.entity, host, 1.0).map(center_of),
        };
        if let Some(point) = point {
            s.hits.push_back((Instant::now(), point, event.entity.id()));
            while s.hits.len() > 32 { s.hits.pop_front(); }
        }
    }

    fn client_stopping(&self, _: &mut dyn ClientHost, _: &mut mod_api::ClientStoppingEvent) {
        XRAY_ACTIVE.store(false, Ordering::Relaxed);
    }

    fn screen_render_pre(&self, host: &dyn ClientHost, _event: &mut mod_api::ScreenRenderPreEvent<'_>) -> Flow {
        if host.mod_screen() == Some(ID) { Flow::Cancel } else { Flow::Continue }
    }

    fn screen_render_post(&self, host: &dyn ClientHost, event: &mut ScreenRenderPostEvent) {
        if event.screen.id.contains("chat") {
            let view = View::new(host, event.screen.rect);
            let mouse = event.screen.mouse.map(|v| v / view.f);
            if let Some(hud) = HUD_DATA.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
                hud.chat = Some(Instant::now());
                if let Some((i, grab)) = hud.drag {
                    hud.moved[i] = [mouse[0] - grab[0], mouse[1] - grab[1]];
                }
            }
            return;
        }
        if host.mod_screen() != Some(ID) {
            return;
        }
        let screen = event.screen.rect;
        let view = View::new(host, screen);
        let mouse = event.screen.mouse.map(|v| v / view.f);
        let mut s = self.state();
        s.animate();
        for column in 0..ORDER.len() {
            s.menu_scroll_limit[column] = scroll_limit(view, &s, column);
            s.menu_scroll[column] = s.menu_scroll[column].min(s.menu_scroll_limit[column]);
        }
        let parts = layout(view, &s);
        for &(_, part) in &parts {
            if let Part::Slider(i, m) = part { s.glide((i, m)); }
        }
        if let Some((i, m)) = s.dragging {
            for &([x, _, w, _], part) in &parts {
                if matches!(part, Part::Slider(j, n) if j == i && n == m) {
                    let (_, low, high, step) = SLIDERS[i];
                    let t = f64::from((mouse[0] - x - 16.0) / (w - 32.0)).clamp(0.0, 1.0);
                    s.set_slider(m, i, ((low + t * (high - low)) / step).round() * step);
                    s.dirty = true;
                }
            }
        }
        let alpha = s.anim.shown();
        let key_name = |m: usize| match host.mod_key(ID, KEYS[m]) {
            Some((key, _)) if key != "key.keyboard.unknown" => key
                .trim_start_matches("key.keyboard.")
                .trim_start_matches("key.")
                .replace('.', " ")
                .to_uppercase(),
            _ => "n/a".to_string(),
        };
        let mut paint = Paint { draw: &mut *event.draw, view, alpha };
        draw_menu(&mut paint, &s, &parts, &key_name);
    }

    fn screen_mouse_button_pressed_pre(
        &self,
        host: &dyn ClientHost,
        event: &mut ScreenMouseButtonPressedPreEvent,
    ) -> Flow {
        if event.screen.id.contains("chat") && event.button == 0 {
            let view = View::new(host, event.screen.rect);
            let mouse = event.screen.mouse.map(|v| v / view.f);
            if let Some(hud) = HUD_DATA.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
                let hit = hud.rects.iter().position(|r| r.is_some_and(|r| inside(r, mouse)));
                if let Some(i) = hit {
                    hud.drag = Some((i, [mouse[0] - hud.moved[i][0], mouse[1] - hud.moved[i][1]]));
                    event.cancelled = true;
                }
            }
            return Flow::Continue;
        }
        if host.mod_screen() != Some(ID) {
            return Flow::Continue;
        }
        let view = View::new(host, event.screen.rect);
        let mouse = event.screen.mouse.map(|v| v / view.f);
        let mut s = self.state();
        if let Some(value) = s.name_edit.take() {
            if !value.trim().is_empty() { s.replacement_name = value; s.dirty = true; }
        }
        if s.anim.closing.is_some() {
            return Flow::Continue;
        }
        let visible = (0..ORDER.len()).any(|column| {
            let [x, y, w, h] = card(view, &s, column);
            inside([x, y + HEADER_H, w, h - HEADER_H], mouse)
        });
        if !visible {
            return Flow::Continue;
        }
        let mut tile = [0.0; 4];
        for (rect, part) in layout(view, &s) {
            if let Part::Tile(_) = part { tile = rect; }
            if matches!(part, Part::Card | Part::Clip | Part::Unclip | Part::Header(_) | Part::Tile(_))
                || !inside(rect, mouse) || !inside(tile, mouse) {
                continue;
            }
            match (part, event.button) {
                (Part::Module(m), 0) if mouse[0] < rect[0] + rect[2] - 28.0 => s.toggle(m),
                (Part::Module(m), 0 | 1) => {
                    let opening = !s.open[m];
                    for (_, modules) in COLUMNS {
                        if modules.contains(&m) {
                            for &other in modules {
                                s.open[other] = false;
                                s.dropdown[other] = false;
                            }
                        }
                    }
                    s.open[m] = opening;
                }
                (Part::Walls, 0) => { s.thru_walls = !s.thru_walls; s.dirty = true; }
                (Part::Hold(m), 0) => {
                    s.hold[m] = !s.hold[m];
                    s.on[m] = false;
                    s.dirty = true;
                }
                (Part::Slider(i, m), 0) => s.dragging = Some((i, m)),
                (Part::EspOption(i), 0) => { s.esp_options[i] = !s.esp_options[i]; s.dirty = true; }
                (Part::Dropdown(m), 0) => s.dropdown[m] = !s.dropdown[m],
                (Part::StorageType(i), 0) => { s.storage_types[i] = !s.storage_types[i]; s.dirty = true; }
                (Part::OreType(i), 0) => { s.ore_types[i] = !s.ore_types[i]; s.dirty = true; }
                (Part::Elytra, 0) => { s.hide_elytra = !s.hide_elytra; s.dirty = true; }
                (Part::Option(i) | Part::ListOption(i), 0) => s.toggle(i),
                (Part::ThemeOption(i), 0) => { s.theme = i; s.on[THEME] = true; s.dirty = true; theme::set(i); }
                (Part::NameField, 0) => { s.name_edit = Some(s.replacement_name.clone()); s.name_selected = true; }
                (Part::Key(m), 0) => s.binding = Some(m),
                _ => {}
            }
            event.cancelled = true;
            break;
        }
        Flow::Continue
    }

    fn screen_mouse_button_released_pre(
        &self,
        host: &dyn ClientHost,
        _: &mut ScreenMouseButtonReleasedPreEvent,
    ) -> Flow {
        if let Some(hud) = HUD_DATA.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
            if hud.drag.take().is_some() {
                let text: String = hud.moved.iter().map(|[x, y]| format!("{x},{y}\n")).collect();
                let path = positions_path(host);
                if let Some(folder) = path.parent() { let _ = std::fs::create_dir_all(folder); }
                let _ = std::fs::write(path, text);
            }
        }
        self.state().dragging = None;
        Flow::Continue
    }

    fn screen_key_pressed_pre(
        &self,
        host: &dyn ClientHost,
        event: &mut ScreenKeyPressedPreEvent,
    ) -> Flow {
        if host.mod_screen() == Some(ID) {
            let mut s = self.state();
            if s.name_edit.is_some() {
                let key = event.key;
                if key == "key.keyboard.enter" || key == "key.keyboard.keypad.enter" || key == "key.keyboard.escape" {
                    let value = s.name_edit.take().unwrap();
                    if key != "key.keyboard.escape" && !value.trim().is_empty() { s.replacement_name = value; s.dirty = true; }
                } else if key == "key.keyboard.backspace" || key == "key.keyboard.delete" {
                    if s.name_selected { s.name_edit.as_mut().unwrap().clear(); s.name_selected = false; }
                    else if key == "key.keyboard.backspace" { s.name_edit.as_mut().unwrap().pop(); }
                } else if key == "key.keyboard.a" && event.modifiers & 2 != 0 {
                    s.name_selected = true;
                }
                event.cancelled = true;
                return Flow::Continue;
            }
            if event.key == "key.keyboard.escape" && s.binding.is_none()
                && s.anim.closing.is_none_or(|at| at.elapsed().as_secs_f32() < 0.4) {
                if s.anim.closing.is_none() { s.anim.closing = Some(Instant::now()); }
                s.dragging = None;
                event.cancelled = true;
                return Flow::Continue;
            }
            if let Some(module) = s.binding.take() {
                let key = if event.key == "key.keyboard.escape" {
                    "key.keyboard.unknown".to_string()
                } else {
                    event.key.to_string()
                };
                s.new_key = Some((module, key));
                event.cancelled = true;
            }
        }
        Flow::Continue
    }

    fn screen_char_typed_pre(&self, host: &dyn ClientHost, event: &mut mod_api::ScreenCharTypedPreEvent<'_>) -> Flow {
        if host.mod_screen() == Some(ID) {
            let mut s = self.state();
            if s.name_edit.is_some() {
                if !event.c.is_control() {
                    if s.name_selected { s.name_edit.as_mut().unwrap().clear(); s.name_selected = false; }
                    let value = s.name_edit.as_mut().unwrap();
                    if value.chars().count() < 32 { value.push(event.c); }
                }
                event.cancelled = true;
            }
        }
        Flow::Continue
    }

    fn render_player_pre(&self, _: &dyn ClientHost, event: &mut mod_api::RenderPlayerPreEvent<'_>) -> Flow {
        if !event.who.local { return Flow::Continue; }
        let mut s = self.state();
        s.local_name = event.who.name.to_owned();
        if s.on[GLASS_BODY] {
            use mod_api::HumanoidPart as P;
            for part in [P::Head, P::Hat, P::Body, P::Jacket, P::RightArm, P::RightSleeve,
                P::LeftArm, P::LeftSleeve, P::RightLeg, P::RightPants, P::LeftLeg, P::LeftPants] {
                event.hidden.hide(part);
            }
        }
        Flow::Continue
    }

    fn render_name_tag(&self, host: &dyn ClientHost, event: &mut mod_api::RenderNameTagEvent<'_>) {
        if host.local_player().is_some_and(|p| p.entity().id() == event.entity_id) {
            let s = self.state();
            if s.on[NAME_CHANGER] && event.text.is_some() { *event.text = Some(s.replacement_name.clone()); }
        } else if event.kind == "minecraft:player" && self.state().on[NAMETAGS] {
            event.visible = false;
        }
    }

    fn entity_outline(&self, host: &dyn ClientHost, event: &mut mod_api::EntityOutlineEvent<'_>) {
        if event.kind != "minecraft:player" { return; }
        if host.local_player().is_some_and(|p| p.entity().id() == event.entity_id) { return; }
        if self.state().on[OUTLINE_ESP] {
            *event.outline = Some(theme::accent() & 0x00FF_FFFF);
        }
    }

    fn client_chat_received(&self, _: &mut dyn ClientHost, event: &mut mod_api::ClientChatReceivedEvent<'_>) -> Flow {
        let s = self.state();
        if s.on[NAME_CHANGER] && !s.local_name.is_empty() {
            replace_name_in_text(event.message, &s.local_name, &s.replacement_name);
        }
        Flow::Continue
    }

    fn player_name_format(&self, context: &dyn mod_api::LoopContext, event: &mut mod_api::PlayerNameFormatEvent<'_>) {
        if context.side() != mod_api::LoopSide::Client { return; }
        let s = self.state();
        if s.on[NAME_CHANGER] && !s.local_name.is_empty() && event.username.plain() == s.local_name {
            *event.displayname = mod_api::Text::literal(s.replacement_name.clone());
        }
    }

    fn player_turn(&self, _: &dyn ClientHost, event: &mut PlayerTurnEvent) -> Flow {
        let mut s = self.state();
        if s.previous.is_some() {
            s.yaw += event.xo * 0.15;
            let base = s.player_pitch;
            s.pitch = (s.pitch + event.yo * 0.15).clamp(-90.0 - base, 90.0 - base);
            event.cancelled = true;
        }
        Flow::Continue
    }

    fn mouse_scrolling(&self, host: &mut dyn ClientHost, event: &mut MouseScrollingEvent) -> Flow {
        let scroll = event.scroll[1];
        let mut s = self.state();
        if s.on[ZOOMING] {
            let base = s.values[AMOUNT];
            s.zoom_scroll = (s.zoom_scroll * SCROLL_FACTOR.powf(scroll))
                .clamp(MIN_ZOOM / base, MAX_ZOOM / base);
        } else if s.previous.is_some() && s.on[FREECAM] {
            let base = s.values[SPEED];
            let (_, low, high, _) = SLIDERS[SPEED];
            s.speed_scroll =
                (s.speed_scroll * SCROLL_FACTOR.powf(scroll)).clamp(low / base, high / base);
        } else if s.previous.is_some() {
            let base = s.values[DISTANCE];
            s.zoom = (s.zoom - scroll * SCROLL_STEP)
                .clamp(MIN_DISTANCE - base, MAX_DISTANCE - base);
        } else {
            return Flow::Continue;
        }
        event.cancelled = true;
        Flow::Continue
    }

    fn screen_mouse_scrolled_pre(&self, host: &dyn ClientHost, event: &mut mod_api::ScreenMouseScrolledPreEvent) -> Flow {
        if host.mod_screen() != Some(ID) {
            return Flow::Continue;
        }
        let view = View::new(host, event.screen.rect);
        let mouse = event.screen.mouse.map(|v| v / view.f);
        let mut s = self.state();
        for column in 0..ORDER.len() {
            let [x, y, w, h] = card(view, &s, column);
            if inside([x, y, w, h], mouse) {
                let limit = scroll_limit(view, &s, column);
                s.menu_scroll[column] = (s.menu_scroll[column] - event.scroll[1] as f32 * 45.0).clamp(0.0, limit);
            }
        }
        event.cancelled = true;
        Flow::Continue
    }

    fn render_hand(&self, host: &dyn ClientHost, event: &mut RenderHandEvent<'_, '_>) -> Flow {
        let mut s = self.state();
        let hand = event.render.hand;
        let off = matches!(hand, mod_api::Hand::Off);
        let shown_stack = event.render.stack;
        let held = host.local_held_stack(hand);
        let left = host.gui_options().main_hand_left != off;
        if !off {
            let sword = |stack: &mod_api::ItemStack| stack.item().id(host).to_string().ends_with("_sword");
            if s.on[KNIFE] && held.as_ref().is_some_and(sword) {
                let kind = if s.on[K_BUTTERFLY] { knife::Kind::Butterfly }
                    else if s.on[K_BAYONET] { knife::Kind::Bayonet }
                    else { knife::Kind::Karambit };
                let tint = Some(theme::shade(255.0, 255.0));
                drop(s);
                knife::draw(&mut *event.draw, knife::Hand {
                    kind,
                    tint,
                    swing: event.render.swing,
                    equip: event.render.equip,
                    left,
                    light: event.render.packed_light,
                    arm: first_person_arm(host, left),
                });
                return Flow::Cancel;
            }
            knife::hide();
            if s.on[KNIFE] && shown_stack.is_some_and(sword) {
                return Flow::Cancel;
            }
        }

        let actual = event.render.swing;
        let equip = event.render.equip;
        let level = s.values[HASTE] as i32;
        let mut shown = actual;
        if s.on[SWINGING] && level != 0 {
            let ticks = if level > 0 { SWING_TICKS - level } else { SWING_TICKS - level * 2 };
            let seconds = ticks.max(1) as f32 * 0.05;
            let swing = &mut s.swings[usize::from(off)];
            let progress = |started: Option<Instant>| {
                started.map_or(1.0, |at| at.elapsed().as_secs_f32() / seconds)
            };
            let new_swing = actual > 0.0 && (swing.last == 0.0 || actual + 0.3 < swing.last);
            if new_swing && progress(swing.started) > 0.5 {
                swing.started = Some(Instant::now());
            }
            swing.last = actual;
            let timed = progress(swing.started);
            shown = if timed < 1.0 { timed } else { 0.0 };
        }

        if shown == actual {
            return Flow::Continue;
        }

        let empty = event.render.stack.is_none();
        let change = swing_pose(empty, left, equip, shown)
            .then(swing_pose(empty, left, equip, actual).inverse());
        event.render.translation = change.offset;
        event.render.rotation = change.angles();
        Flow::Continue
    }

    fn compute_fog_color(&self, _: &dyn ClientHost, event: &mut mod_api::ComputeFogColorEvent<'_>) {
        if self.state().on[SPACE_SKY] && event.fog_type == mod_api::client::fog::FogType::Atmospheric {
            *event.rgb = theme::fog();
        }
    }

    fn compute_cloud_color(&self, _: &dyn ClientHost, event: &mut mod_api::ComputeCloudColorEvent) {
        if self.state().on[SPACE_SKY] {
            event.color[3] = 0.0;
        }
    }

    fn render_level_stage(&self, host: &dyn ClientHost, event: &mut mod_api::RenderLevelStageEvent<'_>) {
        let s = self.state();
        if event.stage == mod_api::RenderLevelStage::AfterOpaqueBlocks && s.on[PUDDLES] {
            if let Some(pipeline) = s.wet_pipeline {
                let [x,y,z] = event.view.camera.map(|v| v.rem_euclid(4096.0) as f32);
                let bytes: Vec<u8> = [x,y,z,theme::current() as f32].into_iter().flat_map(f32::to_ne_bytes).collect();
                if event.draw.write_pipeline_buffer(pipeline, 0, 0, &bytes).is_ok() {
                    let _ = event.draw.pipeline_screen(pipeline);
                }
            }
            return;
        }
        if event.stage != mod_api::RenderLevelStage::AfterSky || !s.on[SPACE_SKY] { return; }
        let (mut lines, mut quads) = space::sky(event.view.camera, host.camera().map(|c| c.far),
            (event.view.game_time as f64 + f64::from(event.view.partial_tick)) / 20.0);
        let usage = event.draw.usage();
        lines.truncate(usage.line_capacity.saturating_sub(usage.lines) as usize);
        quads.truncate(usage.quad_capacity.saturating_sub(usage.quads) as usize);
        if !quads.is_empty() { let _ = event.draw.quads(&quads); }
        if !lines.is_empty() { let _ = event.draw.lines(&lines); }
    }

    fn submit_custom_geometry(&self, host: &dyn ClientHost, event: &mut SubmitCustomGeometryEvent<'_>) {
        let s = self.state();
        let mut lines = Vec::new();
        let mut quads = Vec::new();

        draw_visuals(&s, host, event.view, &mut lines, &mut quads);

        if matches!(host.camera_type(), CameraType::FirstPerson) {
            if let Some(camera) = host.camera() {
                let eye = TracerCamera::new(
                    event.view.camera, camera.yaw, camera.pitch, camera.near, camera.projection,
                );
                let hand_focal = 1.0 / 35f64.to_radians().tan();
                let fit = hand_focal / eye.focal[1];
                let place = |p: [f32; 3]| {
                    let [x, y, z] = knife::sway(p, event.view.partial_tick, camera.yaw, camera.pitch).map(f64::from);
                    [0, 1, 2].map(|i| {
                        eye.origin[i] + eye.forward[i] * -z / fit + eye.right[i] * x + eye.up[i] * y
                    })
                };
                knife::world(&place, s.glow[GLASS_BODY], &mut lines, &mut quads);
            }
        }

        let show_tracers = (s.on[ESP] && s.esp_options[STORAGE_TRACER])
            || (s.on[PLAYER_ESP] && s.esp_options[PLAYER_TRACER])
            || (s.on[ORE_ESP] && s.esp_options[ORE_OUTLINE + 2])
            || (s.on[ENTITY_ESP] && s.esp_options[ENTITY_TRACER]);
        let tracer_camera = if show_tracers {
            host.camera().map(|camera| TracerCamera::new(
                event.view.camera, camera.yaw, camera.pitch, camera.near, camera.projection,
            ))
        } else { None };
        if s.on[ESP] {
            let alpha = s.alpha[ESP].clamp(0.0, 255.0) as u32;
            for &(pos, kind) in &s.storage {
                if !s.storage_types[kind] { continue; }
                let color = storage_color(kind, s.on[STORAGE_THEME]);
                let low = pos.map(|v| f64::from(v) + 0.0625);
                let high = pos.map(|v| f64::from(v) + 0.9375);
                let corner = |n: usize| [0, 1, 2].map(|i| if n & (1 << i) == 0 { low[i] } else { high[i] });
                if s.esp_options[STORAGE_OUTLINE] {
                    for from in 0..8 { for axis in [1, 2, 4] { if from & axis == 0 {
                        lines.push(WorldLine::new(corner(from), corner(from | axis), color, 2.0, WorldDepth::ThroughWalls));
                    }}}
                }
                if s.esp_options[STORAGE_FILL] {
                    let [x0,y0,z0] = low; let [x1,y1,z1] = high;
                    for corners in [ [[x0,y0,z0],[x0,y1,z0],[x1,y1,z0],[x1,y0,z0]], [[x0,y0,z1],[x0,y1,z1],[x1,y1,z1],[x1,y0,z1]], [[x0,y0,z0],[x0,y0,z1],[x1,y0,z1],[x1,y0,z0]], [[x0,y1,z0],[x0,y1,z1],[x1,y1,z1],[x1,y1,z0]], [[x0,y0,z0],[x0,y0,z1],[x0,y1,z1],[x0,y1,z0]], [[x1,y0,z0],[x1,y0,z1],[x1,y1,z1],[x1,y1,z0]] ] {
                        let fill_color = (alpha << 24) | (color & 0x00FF_FFFF);
                        quads.push(WorldQuad::new(corners, fill_color, WorldDepth::ThroughWalls));
                    }
                }
                if s.esp_options[STORAGE_TRACER] {
                    if let Some(camera) = &tracer_camera {
                        let center = pos.map(|v| f64::from(v) + 0.5);
                        let color = (alpha << 24) | (color & 0x00FF_FFFF);
                        lines.push(camera.line_to(center, color));
                    }
                }
            }
        }
        if s.on[ORE_ESP] {
            let alpha = s.alpha[ORE_ESP].clamp(0.0, 255.0) as u32;
            for &(pos, kind) in &s.ore_blocks {
                if !s.ore_types[kind] { continue; }
                let color = ores::TYPES[kind].1 | 0xFF00_0000;
                let low = pos.map(|v| f64::from(v) + 0.002);
                let high = pos.map(|v| f64::from(v) + 0.998);
                let corner = |n: usize| [0, 1, 2].map(|i| if n & (1 << i) == 0 { low[i] } else { high[i] });
                if s.esp_options[ORE_OUTLINE] {
                    for from in 0..8 { for axis in [1, 2, 4] { if from & axis == 0 {
                        lines.push(WorldLine::new(corner(from), corner(from | axis), color, 1.5, WorldDepth::ThroughWalls));
                    }}}
                }
                let translucent = (alpha << 24) | (color & 0x00FF_FFFF);
                if s.esp_options[ORE_OUTLINE + 1] {
                    for face in [[0,2,3,1],[4,6,7,5],[0,4,5,1],[2,6,7,3],[0,4,6,2],[1,5,7,3]] {
                        quads.push(WorldQuad::new(face.map(corner), translucent, WorldDepth::ThroughWalls));
                    }
                }
                if s.esp_options[ORE_OUTLINE + 2] {
                    if let Some(camera) = &tracer_camera {
                        lines.push(camera.line_to(pos.map(|v| f64::from(v) + 0.5), translucent));
                    }
                }
            }
        }
        if s.on[ENTITY_ESP] {
            let alpha = s.alpha[ENTITY_ESP].clamp(0.0, 255.0) as u32;
            for &(entity, group) in &s.entities {
                if !s.on[ENTITY_GROUPS[group]] { continue; }
                let Some([low, high]) = frame_bounds(entity, host, event.view.partial_tick) else { continue };
                let color = GROUP_COLORS[group];
                let translucent = (alpha << 24) | (color & 0x00FF_FFFF);
                let corner = |n: usize| [0, 1, 2].map(|i| if n & (1 << i) == 0 { low[i] } else { high[i] });
                if s.esp_options[ENTITY_OUTLINE] {
                    for from in 0..8 { for axis in [1, 2, 4] { if from & axis == 0 {
                        lines.push(WorldLine::new(corner(from), corner(from | axis), color, 2.0, WorldDepth::ThroughWalls));
                    }}}
                }
                if s.esp_options[ENTITY_FILL] {
                    for face in [[0,2,3,1],[4,6,7,5],[0,4,5,1],[2,6,7,3],[0,4,6,2],[1,5,7,3]] {
                        quads.push(WorldQuad::new(face.map(corner), translucent, WorldDepth::ThroughWalls));
                    }
                }
                if s.esp_options[ENTITY_TRACER] {
                    if let Some(camera) = &tracer_camera {
                        lines.push(camera.line_to(center_of([low, high]), translucent));
                    }
                }
            }
        }
        if s.on[PLAYER_ESP] {
            let alpha = s.alpha[PLAYER_ESP].clamp(0.0, 255.0) as u32;
            for &(entity, _dimensions) in &s.players {
                let Some([low, high]) = frame_bounds(entity, host, event.view.partial_tick) else { continue };
                let corner = |n: usize| [0, 1, 2].map(|i| if n & (1 << i) == 0 { low[i] } else { high[i] });
                if s.esp_options[PLAYER_OUTLINE] { for from in 0..8 { for axis in [1,2,4] { if from & axis == 0 {
                    lines.push(WorldLine::new(corner(from), corner(from | axis), theme::accent(), 2.0, WorldDepth::ThroughWalls));
                }}}}
                if s.esp_options[PLAYER_FILL] {
                    let c = (alpha << 24) | (theme::accent() & 0x00FF_FFFF);
                    let [x0,y0,z0] = low; let [x1,y1,z1] = high;
                    for corners in [ [[x0,y0,z0],[x0,y1,z0],[x1,y1,z0],[x1,y0,z0]], [[x0,y0,z1],[x0,y1,z1],[x1,y1,z1],[x1,y0,z1]], [[x0,y0,z0],[x0,y0,z1],[x1,y0,z1],[x1,y0,z0]], [[x0,y1,z0],[x0,y1,z1],[x1,y1,z1],[x1,y1,z0]], [[x0,y0,z0],[x0,y0,z1],[x0,y1,z1],[x0,y1,z0]], [[x1,y0,z0],[x1,y0,z1],[x1,y1,z1],[x1,y1,z0]] ] { quads.push(WorldQuad::new(corners, c, WorldDepth::ThroughWalls)); }
                }
                if s.esp_options[PLAYER_TRACER] {
                    if let Some(camera) = &tracer_camera {
                        lines.push(camera.line_to(center_of([low, high]), (alpha << 24) | (theme::accent() & 0x00FF_FFFF)));
                    }
                }
            }
        }
        if s.on[HIT_PARTICLES] {
            draw_hits(&s, &mut lines, &mut quads);
        }

        if s.on[STARDUST] {
            if s.on[PARTICLES] {
                space::stardust(event.view, s.glow[STARDUST], &mut lines, &mut quads);
            }
            if s.on[TRAILS] {
                space::circuits(event.view, s.glow[STARDUST], &mut lines, &mut quads);
            }
        }
        let usage = event.draw.usage();
        lines.truncate(usage.line_capacity.saturating_sub(usage.lines) as usize);
        quads.truncate(usage.quad_capacity.saturating_sub(usage.quads) as usize);
        if !lines.is_empty() { let _ = event.draw.lines(&lines); }
        if !quads.is_empty() { let _ = event.draw.quads(&quads); }
    }

    fn movement_input(&self, _: &dyn ClientHost, event: &mut MovementInputEvent) {
        let mut s = self.state();
        if s.on[FREECAM] {
            let axis = |plus: bool, minus: bool| f64::from(i8::from(plus) - i8::from(minus));
            s.movement = [
                axis(event.forward_key, event.backward_key),
                axis(event.left_key, event.right_key),
                axis(event.jump, event.sneak),
            ];
            s.fast = event.sprint;
            event.forward = 0.0;
            event.strafe = 0.0;
            event.forward_key = false;
            event.backward_key = false;
            event.left_key = false;
            event.right_key = false;
            event.jump = false;
            event.sneak = false;
            event.sprint = false;
        } else if s.on[SPRINT] && event.forward_key {
            event.sprint = true;
        }
    }

    fn compute_fov(&self, host: &dyn ClientHost, event: &mut mod_api::ComputeFovEvent) {
        let mut s = self.state();
        s.follow_key(host, ZOOMING);
        if !s.on[ZOOMING] {
            s.zoom_scroll = 1.0;
        } else {
            let amount = (s.values[AMOUNT] * s.zoom_scroll).clamp(MIN_ZOOM, MAX_ZOOM) as f32;
            event.degrees = (event.degrees / amount).max(1.0);
        }
    }

    fn camera_distance(&self, _: &dyn ClientHost, event: &mut mod_api::CameraDistanceEvent) {
        if self.state().ready {
            event.distance = 0.0;
        }
    }

    fn camera_pose(&self, host: &dyn ClientHost, event: &mut CameraPoseEvent) {
        let mut s = self.state();
        s.follow_key(host, FREELOOK);
        let flying = s.on[FREECAM];
        if !flying && !s.on[FREELOOK] {
            if let Some(previous) = s.previous {
                s.reset_camera();
                host.set_camera_type(previous);
            }
            return;
        }
        if s.previous.is_none() {
            let previous = host.camera_type();
            s.previous = Some(previous);
            drop(s);
            host.set_camera_type(CameraType::ThirdPersonBack);
            if !matches!(previous, CameraType::FirstPerson) {
                return;
            }
            s = self.state();
            s.ready = true;
        }
        if !s.ready {
            s.ready = true;
            return;
        }
        s.player_pitch = f64::from(event.pitch);
        let yaw = f64::from(event.yaw) + s.yaw;
        let pitch = f64::from(event.pitch) + s.pitch;
        let (ys, yc) = yaw.to_radians().sin_cos();
        let (ps, pc) = pitch.to_radians().sin_cos();
        let forward = [-ys * pc, -ps, yc * pc];
        let eye = [event.position[0], event.position[1], event.position[2]];

        let camera = if flying {
            let now = Instant::now();
            let (mut position, last, seen) = s.free.unwrap_or((eye, now, eye));
            if (0..3).any(|i| (seen[i] - eye[i]).abs() > 64.0) {
                position = eye;
            }
            let speed = s.values[SPEED] * s.speed_scroll * if s.fast { 2.0 } else { 1.0 };
            let step = speed * (now - last).as_secs_f64().min(0.1);
            let [ahead, left, up] = s.movement;
            let (flat_sin, flat_cos) = yaw.to_radians().sin_cos();
            position[0] += (-flat_sin * ahead + flat_cos * left) * step;
            position[1] += up * step;
            position[2] += (flat_cos * ahead + flat_sin * left) * step;
            s.free = Some((position, now, eye));
            drop(s);
            position
        } else {
            s.free = None;
            let wanted = (s.values[DISTANCE] + s.zoom).clamp(MIN_DISTANCE, MAX_DISTANCE);
            let thru_walls = s.thru_walls;
            drop(s);
            let at = |d: f64| [0, 1, 2].map(|i| eye[i] - forward[i] * d);
            let mut distance = 0.0;
            while distance < wanted && (thru_walls || !blocked(host, at(distance + 0.1))) {
                distance += 0.1;
            }
            at(distance)
        };
        for i in 0..3 {
            event.position[i] = camera[i];
        }
        event.yaw = yaw as f32;
        event.pitch = pitch as f32;
    }
}

fn first_person_arm(host: &dyn ClientHost, left: bool) -> Option<(mod_api::ModelPart, String, bool)> {
    static MODELS: Mutex<[Option<mod_api::ModelPart>; 2]> = Mutex::new([None, None]);
    let (sprite, slim) = host.local_player_arm_skin()?;
    let mut models = MODELS.lock().unwrap_or_else(|e| e.into_inner());
    let model = &mut models[usize::from(slim)];
    if model.is_none() {
        *model = host.bake_layer(if slim { "minecraft:player_slim#main" } else { "minecraft:player#main" });
    }
    let part = model.as_ref()?.get_child(if left { "left_arm" } else { "right_arm" })?;
    Some((part.clone(), sprite.to_string(), slim))
}

#[derive(Clone, Copy)]
struct Pose {
    turn: [[f32; 3]; 3],
    offset: [f32; 3],
}

impl Pose {
    const NONE: Pose = Pose {
        turn: [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]],
        offset: [0.0; 3],
    };

    fn shift(x: f32, y: f32, z: f32) -> Pose {
        Pose { offset: [x, y, z], ..Pose::NONE }
    }

    fn rotate(axis: usize, degrees: f32) -> Pose {
        let (sin, cos) = degrees.to_radians().sin_cos();
        let (a, b) = ((axis + 1) % 3, (axis + 2) % 3);
        let mut pose = Pose::NONE;
        pose.turn[a][a] = cos;
        pose.turn[a][b] = -sin;
        pose.turn[b][a] = sin;
        pose.turn[b][b] = cos;
        pose
    }

    fn apply(&self, v: [f32; 3]) -> [f32; 3] {
        [0, 1, 2].map(|r| (0..3).map(|c| self.turn[r][c] * v[c]).sum())
    }

    fn then(self, next: Pose) -> Pose {
        let moved = self.apply(next.offset);
        Pose {
            turn: [0, 1, 2].map(|r| {
                [0, 1, 2].map(|c| (0..3).map(|k| self.turn[r][k] * next.turn[k][c]).sum())
            }),
            offset: [0, 1, 2].map(|i| self.offset[i] + moved[i]),
        }
    }

    fn inverse(self) -> Pose {
        let back = Pose {
            turn: [0, 1, 2].map(|r| [0, 1, 2].map(|c| self.turn[c][r])),
            offset: [0.0; 3],
        };
        let offset = back.apply(self.offset).map(|v| -v);
        Pose { offset, ..back }
    }

    fn angles(&self) -> [f32; 3] {
        let m = self.turn;
        [
            (-m[1][2]).atan2(m[2][2]),
            m[0][2].clamp(-1.0, 1.0).asin(),
            (-m[0][1]).atan2(m[0][0]),
        ]
        .map(f32::to_degrees)
    }
}

fn swing_pose(empty: bool, left: bool, equip: f32, attack: f32) -> Pose {
    use std::f32::consts::{PI, TAU};
    let f = if left { -1.0 } else { 1.0 };
    let root = attack.sqrt();
    let turn = (root * PI).sin();
    let late = (attack * attack * PI).sin();
    let dip = (attack * PI).sin();
    let wave = (root * TAU).sin();
    if empty {
        Pose::shift(
            f * (0.64 - 0.3 * turn),
            0.4 * wave - 0.6 - equip * 0.6,
            -0.72 - 0.4 * dip,
        )
        .then(Pose::rotate(1, f * 45.0))
        .then(Pose::rotate(1, f * turn * 70.0))
        .then(Pose::rotate(2, f * late * -20.0))
    } else {
        Pose::shift(
            f * (0.56 - 0.4 * turn),
            -0.52 - equip * 0.6 + 0.2 * wave,
            -0.72 - 0.2 * dip,
        )
        .then(Pose::rotate(1, f * (45.0 - late * 20.0)))
        .then(Pose::rotate(2, f * turn * -20.0))
        .then(Pose::rotate(0, turn * -80.0))
    }
}

fn find_storage(host: &dyn ClientHost, (tx, tz): (i32, i32)) -> Vec<([i32; 3], usize)> {
    let Some(level) = host.client_session().client_level() else { return Vec::new() };
    let (x, z) = (tx * 128, tz * 128);
    let Some(entities) = level.block_entities(host, [x, -2032, z], [x + 128, 2032, z + 128])
    else { return Vec::new() };
    entities.into_iter().filter_map(|entity| {
        let id = entity.id.strip_prefix("minecraft:")?;
        let kind = STORAGE_TYPES.iter().position(|(_, block)| *block == id)?;
        Some((entity.pos, kind))
    }).collect()
}

fn draw_hits(s: &State, lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
    let now = Instant::now();
    let glow = s.glow[HIT_PARTICLES];
    let depth = WorldDepth::Tested;
    for &(at, origin, seed) in &s.hits {
        let age = now.duration_since(at).as_secs_f64();
        if age >= 0.75 { continue; }
        static FIRST: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
        let first = *FIRST.get_or_init(|| at);
        let seed = seed ^ (at.saturating_duration_since(first).as_nanos() as u32).wrapping_mul(0x9E37_79B9);
        let life = age / 0.75;
        let fade = (1.0 - life).powf(1.5);
        let add = |a: [f64; 3], b: [f64; 3], k: f64| [0, 1, 2].map(|i| a[i] + b[i]*k);

        if age < 0.16 {
            let flash = 1.0 - age / 0.16;
            let size = 0.25 + 0.55*(1.0 - flash);
            for ray in [[1.0,0.0,0.0], [0.0,1.0,0.0], [0.0,0.0,1.0], [0.6,0.6,0.6], [-0.6,0.6,0.6]] {
                lines.push(WorldLine::new(add(origin, ray, -size), add(origin, ray, size),
                    theme::shade(255.0, glow*flash), 3.0, depth));
            }
        }
        for i in 0..28u32 {
            let random = |salt: u32| {
                let mut x = seed.wrapping_add(i.wrapping_mul(0x9E37_79B9)).wrapping_add(salt);
                x ^= x >> 16;
                x = x.wrapping_mul(0x7FEB_352D);
                x ^= x >> 15;
                (x & 0xFFFF) as f64 / 65535.0
            };
            let angle = random(17) * std::f64::consts::TAU;
            let speed = 1.8 + random(81) * 3.6;
            let lift = random(43) * 2.0 - 1.0;
            let flat = (1.0 - lift * lift).sqrt();
            let position = |t: f64| {
                let travel = (1.0 - (-3.5*t).exp()) / 3.5;
                let v = [angle.cos()*flat*speed, lift*speed, angle.sin()*flat*speed];
                let mut p = add(origin, v, travel);
                p[1] -= 2.4*t*t;
                p
            };
            let pos = position(age);
            let color = theme::shade(190.0 + 65.0*random(9), glow*fade);
            lines.push(WorldLine::new(pos, position((age - 0.06).max(0.0)), color, 2.0, depth));
            let size = (0.03 + random(117)*0.05) * (0.35 + 0.65*fade);
            if i % 3 == 0 {
                crystal(pos, size*0.8, size*1.4, age*9.0 + angle, color, lines, quads);
            } else {
                quads.push(WorldQuad::new([add(pos, [0.0,1.0,0.0], size*1.6), add(pos, [angle.cos(),0.0,angle.sin()], size),
                    add(pos, [0.0,1.0,0.0], -size*1.6), add(pos, [angle.cos(),0.0,angle.sin()], -size)], color, depth));
            }
        }
    }
}

fn replace_name_in_text(text: &mut mod_api::Text, name: &str, replacement: &str) {
    use mod_api::text::TextContent;
    if name.is_empty() { return; }
    match &mut text.content {
        TextContent::Literal(value) => {
            let original = value.clone();
            let is_name_char = |c: char| c.is_alphanumeric() || c == '_';
            let mut result = String::new();
            let mut end = 0;
            for (start, _) in original.match_indices(name) {
                let after = start + name.len();
                if original[..start].chars().next_back().is_some_and(is_name_char)
                    || original[after..].chars().next().is_some_and(is_name_char) { continue; }
                result.push_str(&original[end..start]);
                result.push_str(replacement);
                end = after;
            }
            if end != 0 { result.push_str(&original[end..]); *value = result; }
        }
        TextContent::Translatable { arguments, .. } => {
            for argument in arguments { replace_name_in_text(argument, name, replacement); }
        }
        _ => {}
    }
    for child in &mut text.children { replace_name_in_text(child, name, replacement); }
}

fn center_of([low, high]: [[f64; 3]; 2]) -> [f64; 3] {
    [0, 1, 2].map(|i| (low[i] + high[i]) * 0.5)
}

fn local_pose_tilt(host: &dyn ClientHost) -> f64 {
    if host.local_is_fall_flying() {
        let pitch = host.local_rotation().map_or_else(cosmetics::pitch, |r| f64::from(r[1]).to_radians());
        (cosmetics::flight_scale() * (std::f64::consts::FRAC_PI_2 + pitch)).clamp(0.0, std::f64::consts::PI)
    } else if host.local_is_swimming() || cosmetics::horizontal_pose() {
        (std::f64::consts::FRAC_PI_2 + cosmetics::pitch()).clamp(0.0, std::f64::consts::PI)
    } else { 0.0 }
}

fn frame_bounds(entity: EntityRef, host: &dyn ClientHost, partial: f32) -> Option<[[f64; 3]; 2]> {
    let pos = frame_position(entity, host, partial)?;
    let dimensions = entity.kind(host).and_then(|kind| host.entity_type_dimensions(&kind.id(host)));
    let mut width = dimensions.map_or(0.6, |d| f64::from(d.width)).max(0.1);
    let mut height = dimensions.map_or(1.8, |d| f64::from(d.height)).max(0.1);
    if host.local_player().is_some_and(|p| p.entity() == entity)
        && (host.local_is_swimming() || host.local_is_fall_flying()) {
        width = 0.6;
        height = 0.6;
    }
    let half = width * 0.5;
    Some([[pos[0]-half, pos[1], pos[2]-half], [pos[0]+half, pos[1]+height, pos[2]+half]])
}

#[derive(Clone, Copy)]
struct MotionSample {
    from: [f64; 3],
    to: [f64; 3],
    changed: Instant,
    duration: f64,
    seen: Instant,
}

impl MotionSample {
    fn at(&self, now: Instant) -> [f64; 3] {
        let t = (now.duration_since(self.changed).as_secs_f64() / self.duration).clamp(0.0, 1.0);
        [0,1,2].map(|i| self.from[i] + (self.to[i] - self.from[i]) * t)
    }
}

fn frame_position(entity: EntityRef, host: &dyn ClientHost, partial: f32) -> Option<[f64; 3]> {
    if host.local_player().is_some_and(|p| p.entity() == entity) {
        return entity.position_at(host, partial).or_else(|| entity.position(host));
    }
    let pos = entity.position(host)?;
    static MOTION: std::sync::OnceLock<Mutex<std::collections::HashMap<EntityRef, MotionSample>>> = std::sync::OnceLock::new();
    let mut samples = MOTION.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner());
    let now = Instant::now();
    if samples.len() > 1024 {
        samples.retain(|_, sample| now.duration_since(sample.seen).as_secs_f64() < 3.0);
    }
    let sample = samples.entry(entity).or_insert(MotionSample {
        from: pos, to: pos, changed: now, duration: 0.05, seen: now,
    });
    if distance_squared(sample.to, pos) > 0.000001 {
        let elapsed = now.duration_since(sample.changed).as_secs_f64();
        let start = sample.at(now);
        let snap = distance_squared(sample.to, pos) > 64.0 || elapsed > 0.5;
        *sample = MotionSample {
            from: if snap { pos } else { start }, to: pos, changed: now,
            duration: elapsed.clamp(0.05, 0.18), seen: now,
        };
    }
    sample.seen = now;
    Some(sample.at(now))
}

struct BodyFrame {
    sy: f64,
    cy: f64,
    st: f64,
    ct: f64,
    roll: f64,
}

impl BodyFrame {
    fn new(host: &dyn ClientHost, partial: f32) -> Self {
        let [current, previous] = host.local_body_yaw().unwrap_or([0.0, 0.0]);
        let delta = (f64::from(current) - f64::from(previous) + 180.0).rem_euclid(360.0) - 180.0;
        let yaw = (f64::from(previous) + delta * f64::from(partial)).to_radians();
        let (sy, cy) = yaw.sin_cos();
        let (st, ct) = local_pose_tilt(host).sin_cos();
        Self { sy, cy, st, ct, roll: cosmetics::flight_roll(host) }
    }

    fn point(&self, feet: [f64; 3], side: f64, height: f64, rear: f64) -> [f64; 3] {
        let (rs, rc) = self.roll.sin_cos();
        let (side, rear) = (side*rc + rear*rs, -side*rs + rear*rc);
        let h = 1.0 - 0.70*self.st + (height - 1.0)*self.ct + rear*self.st;
        let r = rear*self.ct - (height - 1.0)*self.st;
        [feet[0] + self.cy*side + self.sy*r, feet[1] + h, feet[2] + self.sy*side - self.cy*r]
    }
}

fn body_point(feet: [f64; 3], host: &dyn ClientHost, partial: f32, side: f64, height: f64, rear: f64) -> [f64; 3] {
    BodyFrame::new(host, partial).point(feet, side, height, rear)
}

fn distance_squared(a: [f64; 3], b: [f64; 3]) -> f64 {
    (0..3).map(|i| (a[i] - b[i]).powi(2)).sum()
}

fn standing_on_block(host: &dyn ClientHost, feet: [f64; 3]) -> bool {
    let low = [(feet[0] - 0.25).floor() as i32, (feet[1] - 0.09).floor() as i32, (feet[2] - 0.25).floor() as i32];
    let high = [(feet[0] + 0.25).floor() as i32, (feet[1] + 0.01).floor() as i32, (feet[2] + 0.25).floor() as i32];
    for x in low[0]..=high[0] { for y in low[1]..=high[1] { for z in low[2]..=high[2] {
        if host.block_collision([x,y,z]).iter().any(|b| {
            let top = f64::from(y) + b[4];
            (top - feet[1]).abs() <= 0.09
                && feet[0] + 0.25 > f64::from(x) + b[0] && feet[0] - 0.25 < f64::from(x) + b[3]
                && feet[2] + 0.25 > f64::from(z) + b[2] && feet[2] - 0.25 < f64::from(z) + b[5]
        }) { return true; }
    }}}
    false
}

type PulseBlock = ([f64; 3], [f64; 3], u8);

fn block_tops(host: &dyn ClientHost, feet: [f64; 3]) -> Vec<PulseBlock> {
    let [cx, cy, cz] = feet.map(|v| v.floor() as i32);
    let reach = PULSE_RADIUS.ceil() as i32;
    let mut tops = Vec::new();
    for x in cx - reach..=cx + reach {
        for z in cz - reach..=cz + reach {
            for y in (cy - 3..=cy + 1).rev() {
                let boxes = host.block_collision([x, y, z]);
                if boxes.is_empty() { continue; }
                let height = boxes.iter().map(|b| b[4]).fold(0.0, f64::max);
                let beside = [[0, -1, 0], [0, 1, 0], [0, 0, -1], [0, 0, 1], [-1, 0, 0], [1, 0, 0]];
                let mut open = 1 << 1;
                for (face, [dx, dy, dz]) in beside.into_iter().enumerate() {
                    if face != 1 && host.block_collision([x + dx, y + dy, z + dz]).is_empty() {
                        open |= 1 << face;
                    }
                }
                let low = [f64::from(x), f64::from(y), f64::from(z)];
                let high = [low[0] + 1.0, low[1] + height, low[2] + 1.0];
                tops.push((low, high, open));
                break;
            }
        }
    }
    tops
}

fn box_faces(low: [f64; 3], high: [f64; 3], grow: f64) -> [[[f64; 3]; 4]; 6] {
    let [a, b, c] = low.map(|v| v - grow);
    let [d, e, f] = high.map(|v| v + grow);
    [
        [[a, b, c], [d, b, c], [d, b, f], [a, b, f]],
        [[a, e, c], [a, e, f], [d, e, f], [d, e, c]],
        [[d, e, c], [d, b, c], [a, b, c], [a, e, c]],
        [[a, e, f], [a, b, f], [d, b, f], [d, e, f]],
        [[a, e, c], [a, b, c], [a, b, f], [a, e, f]],
        [[d, e, f], [d, b, f], [d, b, c], [d, e, c]],
    ]
}

fn crystal(at: [f64; 3], radius: f64, height: f64, spin: f64, color: u32,
    lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
    let side = |i: usize| {
        let a = spin + i as f64 * std::f64::consts::FRAC_PI_2;
        [at[0] + radius*a.cos(), at[1], at[2] + radius*a.sin()]
    };
    let alpha = color >> 24;
    let soft = (color & 0x00FF_FFFF) | ((alpha * 2 / 3) << 24);
    for tip in [height, -height] {
        let end = [at[0], at[1] + tip, at[2]];
        for i in 0..4 {
            quads.push(WorldQuad::new([end, side(i), side(i+1), end],
                if i % 2 == 0 { color } else { soft }, WorldDepth::Tested));
            lines.push(WorldLine::new(end, side(i), color, 1.2, WorldDepth::Tested));
        }
    }
}

fn effect_color(phase: f64, alpha: f64) -> u32 {
    theme::shade(120.0 + 135.0 * (phase.sin() + 1.0) * 0.5, alpha)
}

fn circle_point(center: [f64; 3], radius: f64, angle: f64, tilt: f64) -> [f64; 3] {
    let (sin, cos) = angle.sin_cos();
    [center[0] + cos * radius, center[1] + sin * radius * tilt, center[2] + sin * radius]
}

fn draw_visuals(s: &State, host: &dyn ClientHost, view: &mod_api::WorldRenderView,
    lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
    if !(s.on[JUMP_CIRCLES] || s.on[MOTION_TRAIL] || s.on[HALO] || s.on[TARGET_ESP] || s.on[COSMETICS] || s.on[GLASS_BODY]) { return; }
    let time = (view.game_time as f64 + f64::from(view.partial_tick)) / 20.0;
    let now = Instant::now();
    let depth = WorldDepth::Tested;
    let body = BodyFrame::new(host, view.partial_tick);
    let third_person = !matches!(host.camera_type(), CameraType::FirstPerson);
    let worn = s.on[COSMETICS] && third_person && local_pose_tilt(host) == 0.0;
    let (head_y, body_y, lean) = *BODY_POSE.lock().unwrap_or_else(|e| e.into_inner());
    let lower = if lean > 0.3 { 0.125 } else { 0.0 };
    let head_drop = f64::from(head_y) / 16.0 * 0.9375 + lower;
    let back_drop = f64::from(body_y) / 16.0 * 0.9375 + lower;

    if worn && s.on[WINGS] {
        if let Some(player) = host.local_player() {
            if let Some(feet) = frame_position(player.entity(), host, view.partial_tick) {
                let [current, previous] = host.local_body_yaw().unwrap_or([0.0, 0.0]);
                let delta = (f64::from(current) - f64::from(previous) + 180.0).rem_euclid(360.0) - 180.0;
                let yaw = f64::from(previous) + delta * f64::from(view.partial_tick);
                let out = if lean > 0.3 { 0.1 } else { 0.0 };
                let (sin, cos) = yaw.to_radians().sin_cos();
                let feet = [feet[0] + sin * out, feet[1] - back_drop, feet[2] - cos * out];
                wings::draw(feet, yaw, time, s.glow[COSMETICS], lines, quads);
            }
        }
    }

    if s.on[GLASS_BODY] && third_person {
        if let Some(feet) = host.local_player().and_then(|p| frame_position(p.entity(), host, view.partial_tick)) {
            glass_body(&body, [feet[0], feet[1] - lower, feet[2]], s.glow[GLASS_BODY], lines, quads);
        }
    }
    if worn && s.on[CHINA_HAT] {
        if let Some(feet) = host.local_player().and_then(|p| frame_position(p.entity(), host, view.partial_tick)) {
            let apex = body.point(feet, 0.0, 2.17 - head_drop, 0.0);
            let rim = |i: usize| {
                let a = i as f64 * std::f64::consts::TAU / 48.0;
                body.point(feet, a.cos() * 0.55, 1.83 - head_drop, a.sin() * 0.55)
            };
            for i in 0..48 {
                let (p, q) = (rim(i), rim(i + 1));
                let strength = if i % 2 == 0 { 0.6 } else { 0.48 };
                quads.push(WorldQuad::new([apex, p, q, apex],
                    theme::shade(255.0, s.glow[COSMETICS] * strength), depth));
                lines.push(WorldLine::new(p, q, theme::shade(255.0, s.glow[COSMETICS]), 1.8, depth));
            }
        }
    }

    if worn && s.on[HALO] {
        if let Some(feet) = host.local_player().and_then(|p| frame_position(p.entity(), host, view.partial_tick)) {
            let glow = s.glow[COSMETICS];
            let lift = if s.on[CHINA_HAT] { 2.45 } else { 2.12 };
            let base = lift - head_drop + (time*2.0).sin()*0.04;
            let at = |angle: f64, radius: f64, up: f64| {
                body.point(feet, angle.cos()*radius, base + up, angle.sin()*radius)
            };
            for i in 0..48 {
                let a = i as f64 * std::f64::consts::TAU/48.0;
                let b = (i+1) as f64 * std::f64::consts::TAU/48.0;
                let shine = 0.45 + 0.55*(0.5 + 0.5*(a - time*3.0).cos()).powi(4);
                quads.push(WorldQuad::new([at(a,0.30,0.0), at(a,0.42,0.0), at(b,0.42,0.0), at(b,0.30,0.0)],
                    theme::shade(245.0, glow*0.66*(0.7 + 0.5*shine)), depth));
                for (radius, width, strength) in [(0.30, 1.8, 1.0), (0.42, 1.8, 1.0), (0.30, 6.0, 0.18), (0.42, 6.0, 0.18)] {
                    lines.push(WorldLine::new(at(a,radius,0.0), at(b,radius,0.0),
                        theme::shade(255.0, glow*strength), width, depth));
                }
            }
            for i in 0..12 {
                let a = i as f64 * std::f64::consts::TAU/12.0 + time*0.7;
                let length = if i % 2 == 0 { 0.62 } else { 0.52 };
                quads.push(WorldQuad::new([at(a-0.09,0.44,0.0), at(a,length,0.05), at(a+0.09,0.44,0.0), at(a,0.46,0.0)],
                    theme::shade(235.0, glow*0.75), depth));
            }
            for i in 0..3 {
                let a = i as f64 * std::f64::consts::TAU/3.0 - time*1.6;
                crystal(at(a, 0.56, 0.12), 0.035, 0.065, time*4.0, theme::shade(255.0, glow), lines, quads);
            }
        }
    }

    if s.on[TARGET_ESP] {
        if let Some((entity, seen)) = s.target {
            let fade = (1.0 - (now.duration_since(seen).as_secs_f64() - 0.075).max(0.0) / 0.25).clamp(0.0, 1.0);
            if let Some([low, high]) = frame_bounds(entity, host, view.partial_tick) {
                let feet = [(low[0]+high[0])*0.5, low[1], (low[2]+high[2])*0.5];
                let height = (high[1]-low[1]).max(0.5);
                let radius = (high[0]-low[0])*0.5 + 0.3;
                let glow = s.glow[TARGET_ESP] * fade;
                let at = |angle: f64, r: f64, y: f64| [feet[0]+r*angle.cos(), feet[1]+y, feet[2]+r*angle.sin()];
                use std::f64::consts::TAU;
                if s.on[T_RIBBONS] {
                    for strand in 0..3 {
                        let spin = time*4.0 + strand as f64 * TAU/3.0;
                        let climb = time*0.6 + strand as f64/3.0;
                        for tail in 0..32 {
                            let part = |n: usize| {
                                (spin - n as f64*0.13, (climb - n as f64*0.01).rem_euclid(1.0) * height)
                            };
                            let ((a, y), (b, z)) = (part(tail), part(tail+1));
                            if (y - z).abs() > height*0.5 { continue; }
                            let strength = 1.0 - tail as f64/32.0;
                            let width = 0.14 * strength;
                            quads.push(WorldQuad::new([at(a,radius,y+width), at(a,radius,y-width),
                                at(b,radius,z-width), at(b,radius,z+width)],
                                effect_color(a + time, glow*0.6*strength), depth));
                            lines.push(WorldLine::new(at(a,radius,y), at(b,radius,z),
                                theme::shade(255.0, glow*strength), 2.4, depth));
                        }
                    }
                }
                if s.on[T_SCAN] {
                    let scan = (0.5 - 0.5*(time*2.4).cos()) * height;
                    let drag = (-(time*2.4).sin() * 0.45).clamp(-scan, height - scan);
                    for i in 0..48 {
                        let (a, b) = (i as f64 * TAU/48.0, (i+1) as f64 * TAU/48.0);
                        let r = radius*1.15;
                        for (from, to, strength) in [(0.0, 0.5, 0.3), (0.5, 1.0, 0.1)] {
                            quads.push(WorldQuad::new([at(a,r,scan+drag*from), at(a,r,scan+drag*to),
                                at(b,r,scan+drag*to), at(b,r,scan+drag*from)],
                                theme::shade(255.0, glow*strength), depth));
                        }
                        lines.push(WorldLine::new(at(a,r,scan), at(b,r,scan),
                            theme::shade(255.0, glow), 2.5, depth));
                    }
                }
                if s.on[T_RETICLE] {
                    for (size, turn, parts) in [(1.6, 1.8, 4), (1.25, -2.6, 3)] {
                        for i in 0..48 {
                            if i % (48/parts) >= 48/parts - 4 { continue; }
                            let a = i as f64 * TAU/48.0 + time*turn;
                            let b = a + TAU/48.0;
                            lines.push(WorldLine::new(at(a,radius*size,0.04), at(b,radius*size,0.04),
                                theme::shade(255.0, glow*0.9), 2.5, depth));
                        }
                    }
                }
                if s.on[T_BLADES] {
                    let strike = (time * 11.0) as u32;
                    for bolt in 0..5u32 {
                        let random = |salt: u32| {
                            let mut x = strike.wrapping_mul(0x9E37_79B9) ^ bolt.wrapping_mul(0x85EB_CA6B) ^ salt.wrapping_mul(0xC2B2_AE35);
                            x ^= x >> 16;
                            x = x.wrapping_mul(0x7FEB_352D);
                            x ^= x >> 15;
                            (x & 0xFFFF) as f64 / 65535.0
                        };
                        if random(1) < 0.25 { continue; }
                        let around = f64::from(bolt) * TAU / 5.0 + time * 1.6 + random(2) - 0.5;
                        let level = height * (0.08 + 0.84 * ((f64::from(bolt) * 0.37 + random(3) * 0.35) % 1.0));
                        let sweep = 1.3 + 0.9 * random(4);
                        let tilt = (random(5) - 0.5) * 0.45;
                        let point = |step: u32| {
                            let f = f64::from(step) / 7.0;
                            let jag = if step == 0 || step == 7 { 0.25 } else { 1.0 };
                            at(around + sweep * f,
                                radius * (1.05 + (random(30 + step) - 0.5) * 0.3 * jag),
                                (level + tilt * (f - 0.5) + (random(50 + step) - 0.5) * 0.3 * jag).max(0.02))
                        };
                        for step in 0..7 {
                            let (a, b) = (point(step), point(step + 1));
                            lines.push(WorldLine::new(a, b, theme::shade(255.0, glow * 0.22), 9.0, depth));
                            lines.push(WorldLine::new(a, b, theme::shade(255.0, glow), 2.2, depth));
                        }
                        let from = point(3);
                        let tip = at(around + sweep * 0.65, radius * (1.3 + random(71) * 0.2),
                            (level + (random(72) - 0.5) * 0.6).max(0.02));
                        let bend = [0, 1, 2].map(|k| (from[k] + tip[k]) * 0.5 + (random(80 + k as u32) - 0.5) * 0.25);
                        for (a, b) in [(from, bend), (bend, tip)] {
                            lines.push(WorldLine::new(a, b, theme::shade(255.0, glow * 0.75), 1.4, depth));
                        }
                    }
                }
                if s.on[T_BOX] {
                    for n in 0..8 {
                        let corner = [0, 1, 2].map(|i| if n & (1 << i) == 0 { low[i] } else { high[i] });
                        for axis in 0..3 {
                            let mut end = corner;
                            let reach = (high[axis]-low[axis]) * 0.25;
                            end[axis] += if n & (1 << axis) == 0 { reach } else { -reach };
                            lines.push(WorldLine::new(corner, end, theme::shade(255.0, glow), 2.2,
                                WorldDepth::ThroughWalls));
                        }
                    }
                }
                if s.on[T_MARKER] {
                    let marker = [feet[0], high[1] + 0.45 + (time*3.0).sin()*0.07, feet[2]];
                    crystal(marker, 0.17, 0.3, time*2.5, theme::shade(255.0, glow), lines, quads);
                }
            }
        }
    }

    if s.on[JUMP_CIRCLES] && s.on[JUMP_PULSE] {
        for (at, center, tops) in &s.pulses {
            let age = (now.duration_since(*at).as_secs_f64() / PULSE_SECONDS).clamp(0.0, 1.0);
            let front = (PULSE_RADIUS + 0.5) * (1.0 - (1.0 - age).powi(2));
            let fade = 1.0 - age * age;
            for &(low, high, open) in tops {
                let distance = (low[0] + 0.5 - center[0]).hypot(low[2] + 0.5 - center[2]);
                if distance > front.min(PULSE_RADIUS) { continue; }
                let strength = match (front - distance) as u32 {
                    0 => 0.55,
                    1 => 0.38,
                    2 => 0.24,
                    _ => 0.12,
                };
                let color = theme::shade(255.0, s.glow[JUMP_CIRCLES] * strength * fade);
                for (face, corners) in box_faces(low, high, 0.006).into_iter().enumerate() {
                    if open & (1 << face) != 0 {
                        quads.push(WorldQuad::new(corners, color, depth));
                    }
                }
            }
        }
    }

    if s.on[JUMP_CIRCLES] && s.on[JUMP_RING] {
        use std::f64::consts::TAU;
        for &(center, at) in &s.jumps {
            let age = (now.duration_since(at).as_secs_f64() / 0.9).clamp(0.0, 1.0);
            let radius = 0.2 + 1.45 * (1.0 - (1.0 - age).powi(4));
            let fade = (1.0 - age).powf(1.2);
            let glow = s.glow[JUMP_CIRCLES] * fade;
            let p = |a: f64, r: f64, up: f64| {
                let mut p = circle_point(center, r, a, 0.0);
                p[1] += 0.035 + up;
                p
            };
            for i in 0..40 {
                let (a, b) = (i as f64 * TAU / 40.0, (i + 1) as f64 * TAU / 40.0);
                let sweep = (0.5 + 0.5 * (2.0 * (a - time * 5.0)).cos()).powi(3);
                for (inner, outer, strength) in [(0.45, 0.65, 0.06), (0.65, 0.84, 0.14), (0.84, 1.0, 0.32)] {
                    quads.push(WorldQuad::new([p(a, radius*inner, 0.0), p(a, radius*outer, 0.0),
                        p(b, radius*outer, 0.0), p(b, radius*inner, 0.0)],
                        effect_color(a * 2.0 + time * 3.0, glow * strength), depth));
                }
                let height = (0.12 + 0.3 * sweep) * fade;
                quads.push(WorldQuad::new([p(a, radius, 0.0), p(a, radius, height),
                    p(b, radius, height), p(b, radius, 0.0)],
                    theme::shade(255.0, glow * (0.08 + 0.22 * sweep)), depth));
                lines.push(WorldLine::new(p(a, radius, 0.0), p(b, radius, 0.0),
                    theme::shade(255.0, glow * (0.55 + 0.45 * sweep)), 2.8, depth));
                lines.push(WorldLine::new(p(a, radius, 0.0), p(b, radius, 0.0),
                    theme::shade(255.0, glow * 0.2), 8.0, depth));
            }
            for i in 0..6 {
                let a = i as f64 * TAU / 6.0 + time * 2.2;
                lines.push(WorldLine::new(p(a, radius*0.7, 0.0), p(a + TAU/3.0, radius*0.7, 0.0),
                    effect_color(a + time, glow * 0.75), 1.5, depth));
                let spark = a * -1.3 + 0.5;
                crystal(p(spark, radius, 0.15 + age * 0.9), 0.035 * fade + 0.01, 0.08 * fade + 0.01,
                    time * 6.0, theme::shade(255.0, glow), lines, quads);
            }
        }
    }

    if worn && s.on[ORBIT] {
        if let Some(feet) = host.local_player().and_then(|p| frame_position(p.entity(), host, view.partial_tick)) {
            let glow = s.glow[COSMETICS];
            for i in 0..3 {
                let turn = i as f64 * std::f64::consts::TAU/3.0;
                let head = time*2.3 + turn;
                let point = |a: f64| {
                    let height = 1.0 - back_drop + 0.55*(a + turn + time*0.4).sin();
                    body.point(feet, a.cos()*0.9, height, a.sin()*0.9)
                };
                for tail in 0..24 {
                    let (a, b) = (head - tail as f64*0.075, head - (tail+1) as f64*0.075);
                    let strength = (1.0 - tail as f64/24.0).powi(2);
                    let (p, q) = (point(a), point(b));
                    let width = 0.07 * strength;
                    quads.push(WorldQuad::new([[p[0],p[1]+width,p[2]], [p[0],p[1]-width,p[2]],
                        [q[0],q[1]-width,q[2]], [q[0],q[1]+width,q[2]]],
                        theme::shade(235.0, glow*0.75*strength), depth));
                    lines.push(WorldLine::new(p, q, theme::shade(255.0, glow*strength), 1.6, depth));
                }
                crystal(point(head), 0.075, 0.12, time*5.0, theme::shade(255.0, glow), lines, quads);
            }
        }
    }
    if s.on[MOTION_TRAIL] && third_person {
        if let Some(entity) = s.visual_player {
            if let Some(feet) = frame_position(entity, host, view.partial_tick) {
                let head = body.point(feet, 0.0, 1.0, 0.0);
                let current = entity.position(host).map(|p| body.point(p, 0.0, 1.0, 0.0));
                let mut points = vec![(head,0.0)];
                let mut samples = s.trail.iter().rev();
                if let Some((p,at)) = samples.next() {
                    if current.is_none_or(|c| distance_squared(*p,c) > 0.0004)
                        && distance_squared(head,*p) > 0.0004 {
                        points.push((*p,(now.duration_since(*at).as_secs_f64()/1.2).clamp(0.0,1.0)));
                    }
                }
                for (p,at) in samples {
                    if distance_squared(points.last().unwrap().0,*p) > 0.0004 {
                        points.push((*p,(now.duration_since(*at).as_secs_f64()/1.2).clamp(0.0,1.0)));
                    }
                }
                let mut travelled = 0.0;
                for (index, pair) in points.windows(2).enumerate() {
                    let [(a,age_a),(b,age_b)] = [pair[0],pair[1]];
                    if distance_squared(a,b) > 64.0 { continue; }
                    let length = distance_squared(a,b).sqrt();
                    let fade = (1.0-(age_a+age_b)*0.5).powi(2);
                    let glow = s.glow[MOTION_TRAIL] * fade;
                    let color = theme::shade(255.0, glow);
                    for (size, strength) in [(0.65, 0.18), (0.38, 0.32), (0.12, 0.85)] {
                        let wa = size*(1.0-age_a).powf(1.5);
                        let wb = size*(1.0-age_b).powf(1.5);
                        quads.push(WorldQuad::new([[a[0],a[1]-wa,a[2]], [a[0],a[1]+wa,a[2]],
                            [b[0],b[1]+wb,b[2]], [b[0],b[1]-wb,b[2]]],
                            theme::shade(255.0, glow*strength), depth));
                    }
                    let side = if length > 0.0001 { [-(b[2]-a[2])/length, (b[0]-a[0])/length] } else { [0.0, 0.0] };
                    for strand in [0.0, std::f64::consts::PI] {
                        let at = |f: f64| {
                            let p = [0, 1, 2].map(|i| a[i] + (b[i]-a[i])*f);
                            let age = age_a + (age_b-age_a)*f;
                            let angle = (travelled + length*f)*4.0 - time*9.0 + strand;
                            let r = 0.5*(1.0-age);
                            [p[0] + side[0]*angle.cos()*r, p[1] + angle.sin()*r, p[2] + side[1]*angle.cos()*r]
                        };
                        for step in 0..4 {
                            lines.push(WorldLine::new(at(step as f64/4.0), at((step+1) as f64/4.0),
                                theme::shade(255.0, glow), 1.8, depth));
                        }
                    }
                    lines.push(WorldLine::new(a, b, color, 3.0, depth));
                    if index % 3 == 1 {
                        let lift = (index as f64*2.4 + time*2.0).sin()*0.55;
                        crystal([a[0], a[1]+lift, a[2]], 0.04*(1.0-age_a), 0.09*(1.0-age_a),
                            time*5.0 + index as f64, theme::shade(255.0, glow), lines, quads);
                    }
                    travelled += length;
                }
            }
        }
    }
}

fn part_point(body: &BodyFrame, feet: [f64; 3], pose: [f32; 6], at: [f64; 3]) -> [f64; 3] {
    const TEXEL: f64 = 0.9375 / 16.0;
    let [px, py, pz, rx, ry, rz] = pose.map(f64::from);
    let [mut x, mut y, mut z] = at;
    let (sin, cos) = rx.sin_cos();
    (y, z) = (y*cos - z*sin, y*sin + z*cos);
    let (sin, cos) = ry.sin_cos();
    (x, z) = (x*cos + z*sin, z*cos - x*sin);
    let (sin, cos) = rz.sin_cos();
    (x, y) = (x*cos - y*sin, x*sin + y*cos);
    body.point(feet, (px + x)*TEXEL, (24.0 - py - y)*TEXEL, (pz + z)*TEXEL)
}

fn glass_body(body: &BodyFrame, feet: [f64; 3], glow: f64,
    lines: &mut Vec<WorldLine>, quads: &mut Vec<WorldQuad>) {
    let (poses, slim) = *PART_POSES.lock().unwrap_or_else(|e| e.into_inner());
    let right = if slim { -2.0 } else { -3.0 };
    let left = if slim { 2.0 } else { 3.0 };
    let boxes: [([f64; 3], [f64; 3]); 6] = [
        ([-4.0, -8.0, -4.0], [4.0, 0.0, 4.0]),
        ([-4.0, 0.0, -2.0], [4.0, 12.0, 2.0]),
        ([right, -2.0, -2.0], [1.0, 10.0, 2.0]),
        ([-1.0, -2.0, -2.0], [left, 10.0, 2.0]),
        ([-2.0, 0.0, -2.0], [2.0, 12.0, 2.0]),
        ([-2.0, 0.0, -2.0], [2.0, 12.0, 2.0]),
    ];
    const FACES: [[usize; 4]; 6] = [[0, 1, 3, 2], [4, 5, 7, 6], [0, 1, 5, 4], [2, 3, 7, 6], [0, 2, 6, 4], [1, 3, 7, 5]];
    const EDGES: [(usize, usize); 12] = [(0,1), (2,3), (4,5), (6,7), (0,2), (1,3), (4,6), (5,7), (0,4), (1,5), (2,6), (3,7)];
    for (i, (low, high)) in boxes.into_iter().enumerate() {
        let c: [[f64; 3]; 8] = std::array::from_fn(|n| part_point(body, feet, poses[i], [
            if n & 1 == 0 { low[0] } else { high[0] },
            if n & 2 == 0 { low[1] } else { high[1] },
            if n & 4 == 0 { low[2] } else { high[2] },
        ]));
        let looks = [(245.0, 0.66), (235.0, 0.62), (245.0, 0.78), (200.0, 0.55), (215.0, 0.58), (215.0, 0.58)];
        for (face, (shade, strength)) in FACES.into_iter().zip(looks) {
            quads.push(WorldQuad::new(face.map(|n| c[n]), theme::shade(shade, glow * strength), WorldDepth::Tested));
        }
        for (a, b) in EDGES {
            lines.push(WorldLine::new(c[a], c[b], theme::shade(255.0, glow), 1.8, WorldDepth::Tested));
            lines.push(WorldLine::new(c[a], c[b], theme::shade(255.0, glow * 0.18), 6.0, WorldDepth::Tested));
        }
    }
}

struct TracerCamera {
    origin: [f64; 3],
    forward: [f64; 3],
    right: [f64; 3],
    up: [f64; 3],
    focal: [f64; 2],
    start_depth: f64,
}

impl TracerCamera {
    fn new(origin: [f64; 3], yaw: f32, pitch: f32, near: f32, projection: [f32; 16]) -> Self {
        let (sy, cy) = f64::from(yaw).to_radians().sin_cos();
        let (sp, cp) = f64::from(pitch).to_radians().sin_cos();
        let focal = [projection[0], projection[5]].map(|v| {
            if v.is_finite() && v.abs() > 0.001 { f64::from(v.abs()) } else { 1.0 }
        });
        Self {
            origin,
            forward: [-sy * cp, -sp, cy * cp],
            right: [-cy, 0.0, -sy],
            up: [-sy * sp, cp, cy * sp],
            focal,
            start_depth: (f64::from(near) * 1.1).max(0.1),
        }
    }

    fn line_to(&self, target: [f64; 3], color: u32) -> WorldLine {
        let relative = [0, 1, 2].map(|i| target[i] - self.origin[i]);
        let dot = |axis: [f64; 3]| (0..3).map(|i| relative[i] * axis[i]).sum::<f64>();
        let start = [0, 1, 2].map(|i| self.origin[i] + self.forward[i] * self.start_depth);
        let end = if dot(self.forward) > self.start_depth {
            target
        } else {
            let mut x = dot(self.right) * self.focal[0];
            let mut y = dot(self.up) * self.focal[1];
            if x.abs().max(y.abs()) < 0.0001 { x = 0.0; y = -1.0; }
            let scale = 1.05 / x.abs().max(y.abs());
            let x = x * scale / self.focal[0];
            let y = y * scale / self.focal[1];
            [0, 1, 2].map(|i| self.origin[i] + 4.0 * (self.forward[i] + x * self.right[i] + y * self.up[i]))
        };
        WorldLine::new(start, end, color, 1.5, WorldDepth::ThroughWalls)
    }
}

fn find_players(host: &dyn ClientHost) -> Vec<(EntityRef, [f64; 2])> {
    let Some(level) = host.client_session().client_level() else { return Vec::new() };
    let Some(local) = host.local_player() else { return Vec::new() };
    let Some(entities) = level.entities_in(host, [-30_000_000.0,-2048.0,-30_000_000.0],
        [30_000_000.0,2048.0,30_000_000.0]) else { return Vec::new() };
    entities.into_iter().filter_map(|entity| {
        if entity == local.entity() { return None; }
        let kind = entity.kind(host)?;
        let kind_id = kind.id(host);
        if kind_id != "minecraft:player" { return None; }
        Some((entity, [0.6, 1.8]))
    }).collect()
}

const GROUP_COLORS: [u32; 5] = [0xFFF0_4444, 0xFFF5_C542, 0xFF4A_DE5C, 0xFF4F_A8FF, 0xFFB9_B9C4];

fn entity_group(id: &str) -> usize {
    match id.strip_prefix("minecraft:").unwrap_or(id) {
        "blaze" | "bogged" | "breeze" | "creaking" | "creeper" | "drowned" | "elder_guardian" | "ender_dragon"
        | "endermite" | "evoker" | "ghast" | "giant" | "guardian" | "hoglin" | "husk" | "illusioner" | "magma_cube"
        | "parched" | "phantom" | "piglin_brute" | "pillager" | "ravager" | "shulker" | "silverfish" | "skeleton"
        | "slime" | "stray" | "vex" | "vindicator" | "warden" | "witch" | "wither" | "wither_skeleton" | "zoglin"
        | "zombie" | "zombie_villager" | "zombie_nautilus" | "camel_husk" => 0,
        "bee" | "cave_spider" | "dolphin" | "enderman" | "goat" | "iron_golem" | "llama" | "panda" | "piglin"
        | "polar_bear" | "spider" | "trader_llama" | "wolf" | "zombified_piglin" => 1,
        "allay" | "armadillo" | "axolotl" | "bat" | "camel" | "cat" | "chicken" | "cod" | "copper_golem" | "cow"
        | "donkey" | "fox" | "frog" | "glow_squid" | "happy_ghast" | "horse" | "mooshroom" | "mule" | "nautilus"
        | "ocelot" | "parrot" | "pig" | "pufferfish" | "rabbit" | "salmon" | "sheep" | "skeleton_horse"
        | "sniffer" | "snow_golem" | "squid" | "strider" | "tadpole" | "tropical_fish" | "turtle" | "villager"
        | "wandering_trader" | "zombie_horse" => 2,
        "player" => 3,
        _ => 4,
    }
}

fn find_entities(host: &dyn ClientHost) -> Vec<(EntityRef, usize)> {
    let Some(level) = host.client_session().client_level() else { return Vec::new() };
    let Some(local) = host.local_player().map(|p| p.entity()) else { return Vec::new() };
    let Some(at) = local.position(host) else { return Vec::new() };
    let Some(entities) = level.entities_in(host, [-30_000_000.0, -2048.0, -30_000_000.0],
        [30_000_000.0, 2048.0, 30_000_000.0]) else { return Vec::new() };
    let mut found: Vec<(f64, EntityRef, usize)> = entities.into_iter().filter_map(|entity| {
        if entity == local { return None; }
        let group = entity_group(&entity.kind(host)?.id(host).to_string());
        if ENTITY_GROUPS[group] == EE_PLAYERS { return None; }
        Some((distance_squared(entity.position(host)?, at), entity, group))
    }).collect();
    found.sort_by(|a, b| a.0.total_cmp(&b.0));
    found.into_iter().map(|(_, entity, group)| (entity, group)).collect()
}

const TAG_RANGE: f64 = 30_000_000.0;
const TAG_LIMIT: usize = 256;

fn find_nametags(host: &dyn ClientHost, items: bool) -> Vec<(EntityRef, bool)> {
    let Some(level) = host.client_session().client_level() else { return Vec::new() };
    let Some(local) = host.local_player().map(|p| p.entity()) else { return Vec::new() };
    let Some(at) = local.position(host) else { return Vec::new() };
    let Some(entities) = level.entities_in(host, at.map(|v| v - TAG_RANGE), at.map(|v| v + TAG_RANGE))
    else { return Vec::new() };
    let mut found: Vec<(f64, EntityRef, bool)> = entities.into_iter().filter_map(|entity| {
        if entity == local { return None; }
        let kind = entity.kind(host)?;
        let item = match kind.id(host) {
            id if id == "minecraft:player" => false,
            id if items && id == "minecraft:item" => true,
            _ => return None,
        };
        let distance = distance_squared(entity.position(host)?, at);
        Some((distance, entity, item))
    }).collect();
    found.sort_by(|a, b| a.0.total_cmp(&b.0));
    found.truncate(TAG_LIMIT);
    found.into_iter().rev().map(|(_, entity, item)| (entity, item)).collect()
}

fn draw_esp_2d(host: &dyn ClientHost, draw: &mut dyn DrawContext, players: &[(EntityRef, [f64; 2])],
    health_bar: bool) {
    if players.is_empty() { return; }
    let [width, height] = draw.size();
    let view = View::new(host, [0.0, 0.0, width, height]);
    let Some(partial) = host.camera().map(|camera| camera.partial_tick) else { return };
    let [screen_w, screen_h] = [width / view.f, height / view.f];
    let pixel = view.px / view.f;
    let snap = |v: f32| (v / pixel).round() * pixel;
    let mut p = Paint { draw, view, alpha: 1.0 };
    'players: for &(entity, [wide, tall]) in players {
        let Some(feet) = entity.position_at(host, partial).or_else(|| entity.position(host)) else { continue };
        let half = wide * 0.5 + 0.05;
        let (mut low, mut high) = ([f32::MAX; 2], [f32::MIN; 2]);
        for n in 0..8 {
            let corner = [
                feet[0] + if n & 1 == 0 { -half } else { half },
                feet[1] + if n & 2 == 0 { 0.0 } else { tall + 0.1 },
                feet[2] + if n & 4 == 0 { -half } else { half },
            ];
            let Some([nx, ny, _]) = host.project(corner) else { continue 'players };
            let at = [(nx + 1.0) * 0.5 * screen_w, (1.0 - ny) * 0.5 * screen_h];
            for i in 0..2 {
                low[i] = low[i].min(at[i]);
                high[i] = high[i].max(at[i]);
            }
        }
        if high[0] < 0.0 || high[1] < 0.0 || low[0] > screen_w || low[1] > screen_h { continue; }
        let [mut x, mut y] = low.map(snap);
        let [right, bottom] = high.map(snap);
        let (mut w, mut h) = (right - x, bottom - y);
        if h < 14.0 { y -= (14.0 - h) / 2.0; h = 14.0; }
        if w < 8.0 { x -= (8.0 - w) / 2.0; w = 8.0; }
        let bottom = y + h;
        let radius = 7.0_f32.min(w.min(h) * 0.25);
        p.outline([x, y, w, h], radius, accent());
        let inner = [x + pixel, y + pixel, w - 2.0 * pixel, h - 2.0 * pixel];
        p.outline(inner, (radius - pixel).max(0.0), accent());
        if !health_bar { continue; }
        let Some(living) = host.living(entity) else { continue };
        let Some(health) = living.health(host) else { continue };
        let max = living.max_health(host).unwrap_or(20.0).max(1.0);
        let part = (health / max).clamp(0.0, 1.0);
        let filled = snap(h * part);
        let (bar, thick) = (x - 7.0 * pixel, 3.0 * pixel);
        p.rect([bar, y, thick, h], thick / 2.0, 0x5000_0000);
        p.rect([bar, bottom - filled, thick, filled], thick / 2.0, health_color(part));
    }
}

fn health_color(part: f32) -> u32 {
    const RED: u32 = 0xFFF0_4444;
    const YELLOW: u32 = 0xFFF5_C542;
    const GREEN: u32 = 0xFF4A_DE5C;
    if part < 0.5 {
        mix(RED, YELLOW, part * 2.0)
    } else {
        mix(YELLOW, GREEN, part * 2.0 - 1.0)
    }
}

fn label_width(p: &Paint, value: &str, weight: &str) -> f32 {
    if value.is_ascii() {
        p.width(value, weight)
    } else {
        p.draw.text_width(value) as f32 / p.view.f
    }
}

fn label(p: &mut Paint, value: &str, weight: &str, [x, y]: [f32; 2], color: u32) {
    if value.is_ascii() {
        p.text(value, weight, [x, y], color);
    } else {
        let f = p.view.f;
        p.draw.text(value, [x * f, y * f - 4.0], color, false);
    }
}

fn draw_nametags(host: &dyn ClientHost, draw: &mut dyn DrawContext, tags: &[(EntityRef, bool)]) {
    if tags.is_empty() { return; }
    let [width, height] = draw.size();
    let view = View::new(host, [0.0, 0.0, width, height]);
    let Some(partial) = host.camera().map(|camera| camera.partial_tick) else { return };
    let pixel = view.px / view.f;
    let snap = |v: f32| (v / pixel).round() * pixel;
    let mut p = Paint { draw, view, alpha: 1.0 };
    for &(entity, item) in tags {
        let Some(mut at) = entity.position_at(host, partial).or_else(|| entity.position(host)) else { continue };
        at[1] += if item { 0.65 } else { 2.25 };
        let Some([nx, ny, _]) = host.project(at) else { continue };
        if nx.abs() > 1.2 || ny.abs() > 1.2 { continue; }
        let (name, value, unit) = if item {
            let Some(stack) = host.client_item_entity_stack(entity) else { continue };
            let count = stack.count();
            let value = if count > 1 { format!("x{count}") } else { String::new() };
            (host.hover_name(&stack), value, "")
        } else {
            let Some(name) = entity.name(host) else { continue };
            let health = host.living(entity).and_then(|living| living.health(host));
            let value = health.map_or_else(String::new, |hp| format!("{hp:.0}"));
            let unit = if value.is_empty() { "" } else { "hp" };
            (name, value, unit)
        };
        let name_width = label_width(&p, &name, "bold");
        let value_width = if value.is_empty() { 0.0 } else { p.width(&value, "small") + 7.0 };
        let unit_width = if unit.is_empty() { 0.0 } else { p.width(unit, "small") + 2.0 };
        let w = 9.0 + name_width + value_width + unit_width + 9.0;
        let x = snap((nx + 1.0) * 0.5 * width / view.f - w / 2.0);
        let y = snap((1.0 - ny) * 0.5 * height / view.f - if item { 22.0 } else { 8.0 });
        hud_card(&mut p, [x, y, w, 22.0], 8.0);
        label(&mut p, &name, "bold", [x + 9.0, y + 11.0], WHITE);
        let after = x + 9.0 + name_width + 7.0;
        if !value.is_empty() { p.text(&value, "small", [after, y + 11.0], LABEL); }
        if !unit.is_empty() {
            let offset = p.width(&value, "small") + 2.0;
            p.text(unit, "small", [after + offset, y + 11.0], DIM);
        }
    }
}

fn blocked(host: &dyn ClientHost, point: [f64; 3]) -> bool {
    const R: f64 = 0.15;
    let low = point.map(|v| (v - R).floor() as i32);
    let high = point.map(|v| (v + R).floor() as i32);
    (low[0]..=high[0]).any(|x| {
        (low[1]..=high[1]).any(|y| {
            (low[2]..=high[2]).any(|z| {
                let pos = [x, y, z];
                host.block_collision(pos).iter().any(|b| {
                    (0..3).all(|i| {
                        let local = point[i] - f64::from(pos[i]);
                        local + R > b[i] && local - R < b[i + 3]
                    })
                })
            })
        })
    })
}

struct Hud {
    started: Instant,
    since: Instant,
    frames: u32,
    fps: f64,
    speed: f64,
    last: Option<[f64; 3]>,
    on: Option<[bool; MODULES]>,
    notices: Vec<(Instant, String)>,
    moved: [[f32; 2]; ELEMENTS],
    rects: [Option<[f32; 4]>; ELEMENTS],
    drag: Option<(usize, [f32; 2])>,
    chat: Option<Instant>,
}

const ELEMENTS: usize = 5;
const E_TOP: usize = 0;
const E_COORDS: usize = 1;
const E_KEYS: usize = 2;
const E_TARGET: usize = 3;
const E_NOTICES: usize = 4;

fn positions_path(host: &dyn ClientHost) -> PathBuf {
    host.instance_dir().join("config").join("spatial_hud.txt")
}

fn load_positions(host: &dyn ClientHost) -> [[f32; 2]; ELEMENTS] {
    let mut moved = [[0.0; 2]; ELEMENTS];
    if let Ok(text) = std::fs::read_to_string(positions_path(host)) {
        for (slot, line) in moved.iter_mut().zip(text.lines()) {
            if let Some((x, y)) = line.split_once(',') {
                *slot = [x.parse().unwrap_or(0.0), y.parse().unwrap_or(0.0)];
            }
        }
    }
    moved
}

static HUD_DATA: Mutex<Option<Hud>> = Mutex::new(None);

#[derive(Clone, Copy)]
enum Glyph { Logo, Screen, Speed, Pin, Keys }

fn accent() -> u32 { theme::shade(245.0, 255.0) }

fn hud_card(p: &mut Paint, rect: [f32; 4], radius: f32) {
    p.rect(rect, radius, theme::ui(0xEC0F_0F12));
    p.outline(rect, radius, theme::ui(0x14FF_FFFF));
}

fn glyph_icon(p: &mut Paint, kind: Glyph, at: [f32; 2]) {
    let icon = match kind { Glyph::Logo => 7, Glyph::Screen => 8, Glyph::Speed => 9, Glyph::Pin => 10, Glyph::Keys => 11 };
    p.stamp(icon, at, accent());
}

type Rolls = std::collections::HashMap<u8, (String, String, Instant)>;
static ROLLS: Mutex<Option<Rolls>> = Mutex::new(None);

fn rolling(p: &mut Paint, key: u8, value: &str, weight: &str, [x, y]: [f32; 2], color: u32) {
    const TIME: f32 = 0.28;
    let (old, age) = {
        let mut rolls = ROLLS.lock().unwrap_or_else(|e| e.into_inner());
        let entry = rolls.get_or_insert_with(Rolls::new).entry(key)
            .or_insert_with(|| (value.to_string(), value.to_string(), Instant::now()));
        if entry.1 != value {
            entry.0 = std::mem::replace(&mut entry.1, value.to_string());
            entry.2 = Instant::now();
        }
        (entry.0.clone(), entry.2.elapsed().as_secs_f32())
    };
    if age >= TIME || old == value || !p.clip([x - 1.0, y - 8.0, p.width(value, weight) + 2.0, 16.0]) {
        p.text(value, weight, [x, y], color);
        return;
    }
    let eased = 1.0 - (1.0 - age / TIME).powi(3);
    let way = if value.parse::<f64>().ok() < old.parse::<f64>().ok() { -1.0 } else { 1.0 };
    let new: Vec<char> = value.chars().collect();
    let before: Vec<char> = old.chars().collect();
    let mut pen = x;
    for (i, &letter) in new.iter().enumerate() {
        let previous = (i + before.len()).checked_sub(new.len()).and_then(|n| before.get(n).copied());
        let text = letter.to_string();
        if previous == Some(letter) {
            p.text(&text, weight, [pen, y], color);
        } else {
            if let Some(previous) = previous {
                p.text(&previous.to_string(), weight, [pen, y - 15.0 * eased * way], color);
            }
            p.text(&text, weight, [pen, y + 15.0 * (1.0 - eased) * way], color);
        }
        pen += p.width(&text, weight);
    }
    let _ = p.draw.pop_clip();
}

fn bar(p: &mut Paint, [x, y]: [f32; 2], sections: &[(Glyph, String, &str)]) -> f32 {
    let widths: Vec<f32> = sections.iter().map(|(_, value, unit)| {
        30.0 + p.width(value, "bold") + if unit.is_empty() { 0.0 } else { p.width(unit, "small") + 3.0 } + 8.0
    }).collect();
    let total: f32 = widths.iter().sum::<f32>() + 4.0;
    hud_card(p, [x, y, total, 30.0], 10.0);
    let mut left = x + 2.0;
    for (i, ((icon, value, unit), width)) in sections.iter().zip(&widths).enumerate() {
        if i > 0 { p.circle([left, y + 15.0], 1.3, theme::ui(0x40FF_FFFF)); }
        glyph_icon(p, *icon, [left + 16.0, y + 15.0]);
        rolling(p, *icon as u8, value, "bold", [left + 29.0, y + 15.0], WHITE);
        let after = left + 32.0 + p.width(value, "bold");
        p.text(unit, "small", [after, y + 15.0], DIM);
        left += width;
    }
    total
}

fn draw_hud(host: &dyn ClientHost, draw: &mut dyn DrawContext, on: [bool; MODULES],
    target: Option<EntityRef>) {
    let [width, height] = draw.size();
    let view = View::new(host, [0.0, 0.0, width, height]);
    let [screen_w, screen_h] = [width / view.f, height / view.f];
    let player = host.local_player();
    let position = player.and_then(|p| p.entity().position(host));
    let now = Instant::now();
    let mut data = HUD_DATA.lock().unwrap_or_else(|e| e.into_inner());
    let hud = data.get_or_insert_with(|| Hud { started: now, since: now, frames: 0, fps: 0.0,
        speed: 0.0, last: None, on: None, notices: Vec::new(), moved: load_positions(host),
        rects: [None; ELEMENTS], drag: None, chat: None });
    hud.frames += 1;
    let passed = now.duration_since(hud.since).as_secs_f64();
    if passed >= 0.5 {
        hud.fps = f64::from(hud.frames) / passed;
        if let (Some(a), Some(b)) = (hud.last, position) {
            hud.speed = (b[0] - a[0]).hypot(b[2] - a[2]) / passed;
        }
        hud.last = position;
        hud.since = now;
        hud.frames = 0;
    }
    if let Some(before) = hud.on {
        for (_, modules) in COLUMNS {
            for &m in modules {
                if before[m] != on[m] { hud.notices.push((now, format!("{}|{}", NAMES[m], if on[m] { "Enabled" } else { "Disabled" }))); }
            }
        }
    }
    hud.on = Some(on);
    hud.notices.retain(|(at, _)| now.duration_since(*at).as_secs_f64() < 2.5);
    let mut p = Paint { draw, view, alpha: 1.0 };
    let editing = hud.chat.is_some_and(|at| at.elapsed().as_secs_f32() < 0.25);
    let moved = hud.moved;
    let mut rects: [Option<[f32; 4]>; ELEMENTS] = [None; ELEMENTS];

    let mut top: Vec<(Glyph, String, &str)> = Vec::new();
    if on[H_INFO] { top.push((Glyph::Logo, "SPATIAL".to_string(), "")); }
    if on[H_FPS] { top.push((Glyph::Screen, format!("{:.0}", hud.fps), "fps")); }
    if on[H_SPEED] { top.push((Glyph::Speed, format!("{:.1}", hud.speed), "bps")); }
    if !top.is_empty() {
        let [x, y] = [20.0 + moved[E_TOP][0], 18.0 + moved[E_TOP][1]];
        let w = bar(&mut p, [x, y], &top);
        rects[E_TOP] = Some([x, y, w, 30.0]);
    }
    if on[H_XYZ] {
        if let Some([px, py, pz]) = position {
            let [x, y] = [20.0 + moved[E_COORDS][0], 54.0 + moved[E_COORDS][1]];
            let w = bar(&mut p, [x, y], &[(Glyph::Pin, format!("{px:.0}  {py:.0}  {pz:.0}"), "xyz")]);
            rects[E_COORDS] = Some([x, y, w, 30.0]);
        }
    }
    if on[H_NOTICES] {
        let [cx, base] = [screen_w / 2.0 + moved[E_NOTICES][0], screen_h * 0.70 + moved[E_NOTICES][1]];
        let mut shown: Vec<(f32, String)> = hud.notices.iter().rev().take(4).map(|(at, text)| {
            let age = now.duration_since(*at).as_secs_f32();
            ((age * 6.0).min((2.5 - age) * 3.0).clamp(0.0, 1.0), text.clone())
        }).collect();
        if editing && shown.is_empty() { shown.push((1.0, "Notification|Preview".to_string())); }
        for (i, (alpha, text)) in shown.iter().enumerate() {
            p.alpha = *alpha;
            let (name, state) = text.split_once('|').unwrap_or((text, ""));
            let main = p.width(name, "bold");
            let w = main + p.width(state, "small") + 30.0;
            let (x, y) = (cx - (w + 34.0) / 2.0, base - i as f32 * 34.0);
            hud_card(&mut p, [x, y, 28.0, 28.0], 9.0);
            glyph_icon(&mut p, Glyph::Logo, [x + 14.0, y + 14.0]);
            hud_card(&mut p, [x + 34.0, y, w, 28.0], 9.0);
            p.text(name, "bold", [x + 46.0, y + 14.0], WHITE);
            p.text(state, "small", [x + 51.0 + main, y + 14.0], DIM);
        }
        p.alpha = 1.0;
        if editing { rects[E_NOTICES] = Some([cx - 110.0, base, 220.0, 28.0]); }
    }
    drop(data);

    if on[H_KEYS] {
        let left = 20.0 + moved[E_KEYS][0];
        let start = screen_h * 0.26 + moved[E_KEYS][1];
        let mut y = start;
        hud_card(&mut p, [left, y, 128.0, 30.0], 10.0);
        glyph_icon(&mut p, Glyph::Keys, [left + 16.0, y + 15.0]);
        p.text("Keybinds", "bold", [left + 30.0, y + 15.0], WHITE);
        y += 35.0;
        for (column, (_, modules)) in COLUMNS.iter().enumerate() {
            for &m in modules.iter() {
                let Some((key, _)) = host.mod_key(ID, KEYS[m]) else { continue };
                if key == "key.keyboard.unknown" { continue; }
                let key = key.trim_start_matches("key.keyboard.").trim_start_matches("key.").replace('.', " ").to_uppercase();
                let w = p.width(NAMES[m], "") + 40.0;
                hud_card(&mut p, [left, y, w, 26.0], 9.0);
                let icon = match column { 1 => 4, 2 => 5, _ => 6 };
                p.stamp(icon, [left + 14.0, y + 13.0], if on[m] { accent() } else { DIM });
                p.text(NAMES[m], "", [left + 28.0, y + 13.0], if on[m] { WHITE } else { DIM });
                let kw = (p.width(&key, "small") + 16.0).max(26.0);
                hud_card(&mut p, [left + 4.0 + w, y, kw, 26.0], 9.0);
                let centred = left + 4.0 + w + (kw - p.width(&key, "small")) / 2.0;
                p.text(&key, "small", [centred, y + 13.0], if on[m] { WHITE } else { DIM });
                y += 30.0;
            }
        }
        rects[E_KEYS] = Some([left, start, 160.0, y - start]);
    }
    if on[H_TARGET] && (target.is_some() || editing) {
        let name = target.and_then(|e| e.name(host)).unwrap_or_else(|| "Target".to_string());
        let living = target.and_then(|e| host.living(e));
        let health = living.and_then(|l| l.health(host));
        let max = living.and_then(|l| l.max_health(host)).unwrap_or(20.0).max(1.0);
        let value = health.map_or("?".to_string(), |hp| format!("{hp:.0}"));
        let w = (p.width(&name, "bold") + p.width(&value, "bold") + p.width("hp", "small") + 46.0).max(130.0);
        let x = screen_w / 2.0 - (w + 46.0) / 2.0 + moved[E_TARGET][0];
        let y = screen_h / 2.0 - 70.0 + moved[E_TARGET][1];
        hud_card(&mut p, [x, y, 40.0, 40.0], 11.0);
        p.rect([x + 6.0, y + 6.0, 28.0, 28.0], 7.0, accent());
        let initial: String = name.chars().take(1).collect::<String>().to_uppercase();
        let half = p.width(&initial, "bold") / 2.0;
        p.text(&initial, "bold", [x + 20.0 - half, y + 20.0], 0xFF11_1111);
        hud_card(&mut p, [x + 46.0, y, w, 40.0], 11.0);
        p.text(&name, "bold", [x + 58.0, y + 15.0], WHITE);
        let right = x + 46.0 + w - 12.0;
        let (vw, uw) = (p.width(&value, "bold"), p.width("hp", "small"));
        rolling(&mut p, 100, &value, "bold", [right - uw - vw - 2.0, y + 15.0], WHITE);
        p.text("hp", "small", [right - uw, y + 15.0], DIM);
        let fill = health.map_or(0.0, |hp| (hp / max).clamp(0.0, 1.0));
        p.rect([x + 58.0, y + 27.0, w - 24.0, 4.0], 2.0, theme::ui(0x22FF_FFFF));
        p.rect([x + 58.0, y + 27.0, (w - 24.0) * fill, 4.0], 2.0, accent());
        rects[E_TARGET] = Some([x, y, w + 46.0, 40.0]);
    }
    if let Some(hud) = HUD_DATA.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
        hud.rects = rects;
    }
}
