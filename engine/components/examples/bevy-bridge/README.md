# One temporal mask in Bevy

This unpublished Bevy 0.20.1 host has its own Cargo workspace. The SDK has no Bevy,
WGSL compiler, graphics driver or windowing dependency. The sample pins its
direct dependencies and resolves its own local lockfile. From this directory
run the following commands on a build host.

```sh
cargo generate-lockfile
cargo test --locked -- --skip intuitif_operational_producer_fast_controls
cargo run --locked
```

The program prints `Captured 2 x 1 RGBA8 pixels`. A Bevy `App` prepares an
`Image` and a `Shader`, runs one update and returns the captured `Image`.
Capture uses the CPU reference for the fragment function. Tests validate the
pure WGSL with Naga 30.0.0, check the bind group and compare the headless output to exact
RGBA bytes. They require no GPU and do not measure GPU performance.

The compile gate re-exports both `bevy::prelude` and `lupum::prelude` with
ambiguous glob re-exports denied. It includes Bevy camera, color, mesh,
shader, image and state types alongside Lupum's optional RLVR vocabulary
and non-colliding viewport entry types. The sample uses `Shader::from_wgsl`
and `wgpu-types` 30.0.0.

## Supported frame

The host first calls `ViewportScene::decode` with explicit byte, work,
pixel and control grants. It accepts a single screen-space `ShaderMask` in
the default overlay with one timeline and four unsigned normalized
channels. The example declines crops, signed encodings and R8 masks. Unsupported layouts, extra layers,
unknown saved times and playback commands without a definite frame fail
closed. `ControlBinding::Timeline` resolves a seek, saved time or saved frame
to a checked zero-based array layer. The host supplies all shader code.

| Producer data | Bevy resource and WGSL interpretation |
| --- | --- |
| `[width, height, frames]` and packed RGBA | One `Image`, `Rgba8Unorm`, D2 with a D2Array view. Layer-major, rows top to bottom, no sRGB conversion. |
| Four channel meanings | Source component numbers for thermal, ridges, depth and opacity in that order. |
| Timeline selection | Array layer at byte 16 of the selection uniform. The remaining three words are zero. |

## GPU pass contract

Bind the array view at group 0 binding 0. Serialize the eight selection words
as little-endian `u32` values to a 32-byte uniform at group 0 binding 1. Use
`fullscreen` and `shade` with a three-vertex draw, no vertex buffer or sampler,
a matching full-size RGBA8 unorm target at origin (0, 0) and no blending.
The output maps the thermal, ridge, depth and opacity values to R, G, B and A.
Preserve the array view even with one layer. Check adapter limits before upload
and account for staging or readback row padding separately. The example caps
axes at 4096, layers at 256 and output pixels at 1920 x 1080. It never requests
a device or reads GPU memory.
