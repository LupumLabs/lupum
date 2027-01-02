// Two 16-byte vectors in bind group 0 for a custom full-screen pass.
struct Selection {
    components: vec4<u32>,
    frame: vec4<u32>,
}

@group(0) @binding(0) var atlas: texture_2d_array<f32>;
@group(0) @binding(1) var<uniform> selection: Selection;

@vertex
fn fullscreen(@builtin(vertex_index) vertex: u32) -> @builtin(position) vec4<f32> {
    let x = f32((vertex << 1u) & 2u);
    let y = f32(vertex & 2u);
    return vec4<f32>(x * 2.0 - 1.0, y * 2.0 - 1.0, 0.0, 1.0);
}

@fragment
fn shade(@builtin(position) position: vec4<f32>) -> @location(0) vec4<f32> {
    let texel = textureLoad(atlas, vec2<i32>(position.xy), i32(selection.frame.x), 0);
    let c = selection.components;
    return vec4<f32>(texel[c.x], texel[c.y], texel[c.z], texel[c.w]);
}
