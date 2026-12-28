// Screen-space wet sheen across all visible opaque terrain.
fn wet_hash(p: vec2<f32>) -> f32 {
    let q = fract(vec3<f32>(p.x,p.y,p.x) * vec3<f32>(0.1031,0.1030,0.0973));
    let r = q + dot(q,q.yxz+vec3<f32>(33.33));
    return fract((r.x+r.y)*r.z);
}
fn wet_noise(p: vec2<f32>) -> f32 {
    let i = floor(p);
    let f = fract(p);
    let t = f*f*(vec2<f32>(3.0)-2.0*f);
    return mix(mix(wet_hash(i),wet_hash(i+vec2<f32>(1,0)),t.x),
        mix(wet_hash(i+vec2<f32>(0,1)),wet_hash(i+vec2<f32>(1,1)),t.x),t.y);
}
fn pipeline_fragment(input: PipelineInput) -> vec4<f32> {
    let pos = pipeline_scene_position(input);
    let dx = dpdx(pos);
    let dy = dpdy(pos);
    let normal = normalize(cross(dx,dy));
    let distance_to_eye = pipeline_scene_distance(input);
    let valid = step(0.0000001,pipeline_scene_depth(input));
    let edge = 1.0-smoothstep(max(0.12,distance_to_eye*0.012),max(0.24,distance_to_eye*0.025),max(length(dx),length(dy)));
    // Face the reconstructed normal toward the camera. Undersides then have
    // negative Y and never receive the ground sheen.
    let facing_normal = select(-normal, normal, dot(normal, frame.eye - pos) > 0.0);
    let flat = smoothstep(0.76,0.96,facing_normal.y);
    let world = pos - frame.eye + spatial_origin[0].xyz;
    let p = world.xz;
    let moisture = smoothstep(0.18,0.78,wet_noise(p*0.42)*0.7+wet_noise(p*1.1)*0.3);
    let grain = wet_noise(p*6.0);
    let wave = sin(p.x*9.0+p.y*7.0+frame.time*0.65+grain*3.0);
    let n = normalize(vec3<f32>((grain-0.5)*0.07,1.0,wave*0.022));
    let incident = normalize(pos-frame.eye);
    let fresnel = pow(1.0-clamp(dot(-incident,n),0.0,1.0),3.0);
    let reflected = reflect(incident,n);
    let glint = pow(max(0.0,dot(reflected,normalize(vec3<f32>(0.45,0.43,0.78)))),85.0);
    let sheen = 0.055+fresnel*0.20+glint*0.85;
    let alpha = (0.08+moisture*0.22)*valid*edge*flat;
    var tint = vec3<f32>(1.0);
    let theme = i32(spatial_origin[0].w);
    if (theme == 1) { tint = vec3<f32>(1.0, 0.667, 0.922); }
    if (theme == 2) { tint = vec3<f32>(1.0, 0.298, 0.345); }
    if (theme == 3) { tint = vec3<f32>(0.392, 0.937, 0.871); }
    if (theme == 4) { tint = vec3<f32>(1.0, 0.788, 0.412); }
    return vec4<f32>(tint * sheen,alpha);
}
