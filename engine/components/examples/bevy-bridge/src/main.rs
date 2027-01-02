//! One headless Bevy frame with a host-owned WGSL pass.
#![forbid(unsafe_code)]

use bevy_app::{App, Update};
use bevy_ecs::prelude::{Res, ResMut, Resource};
use bevy_image::Image;
use bevy_shader::{Shader, Source};
use lupum::viewport::{
    Action, ChannelEncoding, ControlBinding, Layout, MaskChannel, MaskFormat, MeshSource, Playback,
    RenderLayer, SceneError, SceneFrame, ShaderMask, Spatial, ViewportControl, ViewportPolicy,
    ViewportScene,
};
use wgpu_types::{
    Extent3d, TextureDimension, TextureFormat, TextureViewDescriptor, TextureViewDimension,
};

const WGSL: &str = include_str!("mask.wgsl");
const MAX_PIXELS: u32 = 1920 * 1080;

/// One texture array and the two vec4<u32> values consumed by mask.wgsl.
#[derive(Resource)]
struct Pass {
    shader: Shader,
    atlas: Image,
    selection: [u32; 8],
}

impl Pass {
    fn prepare(frame: SceneFrame, request: Action) -> Result<Self, SceneError> {
        let policy = ViewportPolicy::new(32 << 20, 12 << 20)
            .allow_controls()
            .allow_shader_mask(MAX_PIXELS);
        let scene = ViewportScene::decode(frame, &policy)?;
        let frame = scene.frame();
        let [RenderLayer::ShaderMask(mask)] = &*frame.layers else {
            return Err(SceneError::Unsupported);
        };
        let [ViewportControl::Timeline { frames, .. }] = &*frame.controls else {
            return Err(SceneError::Unsupported);
        };
        if !matches!(frame.layout, Layout::Overlay)
            || !matches!(frame.mesh, MeshSource::Screen)
            || frame.spatial != Spatial::default()
        {
            return Err(SceneError::Unsupported);
        }
        let [width, height, depth_or_array_layers] = mask.dimensions();
        // Example device profile. A GPU host must use its actual adapter limits.
        if width > 4096
            || height > 4096
            || depth_or_array_layers > 256
            || width * height > scene.shader_mask_pixels().ok_or(SceneError::Unsupported)?
        {
            return Err(SceneError::Work);
        }
        let binding = ControlBinding::Timeline {
            frames: *frames,
            map: Box::new(|command| match command {
                Playback::Seek(index) | Playback::Saved { index, .. } => Some(index),
                _ => None,
            }),
        };
        let index = scene.bind(0, request, &binding)?;
        let mut selection = [0u32; 8];
        let MaskFormat::Rgba8(channels) = mask.format() else {
            return Err(SceneError::Unsupported);
        };
        if mask.encodings() != [ChannelEncoding::Unorm8; 4] || mask.crop().is_some() {
            return Err(SceneError::Unsupported);
        }
        for (byte, meaning) in channels.into_iter().enumerate() {
            let component = match meaning {
                MaskChannel::Thermal => 0,
                MaskChannel::Ridges => 1,
                MaskChannel::Depth => 2,
                MaskChannel::Opacity => 3,
                _ => return Err(SceneError::Unsupported),
            };
            selection[component] = byte as u32;
        }
        selection[4] = index;
        let mut pixels = Vec::new();
        pixels
            .try_reserve_exact(mask.bytes().len())
            .map_err(|_| SceneError::Storage)?;
        pixels.extend_from_slice(mask.bytes());
        let mut atlas = Image::new(
            Extent3d {
                width,
                height,
                depth_or_array_layers,
            },
            TextureDimension::D2,
            pixels,
            TextureFormat::Rgba8Unorm,
            Default::default(),
        );
        // Keep the array binding even when the recording has a single frame.
        atlas.texture_view_descriptor = Some(TextureViewDescriptor {
            dimension: Some(TextureViewDimension::D2Array),
            ..Default::default()
        });
        Ok(Self {
            shader: Shader::from_wgsl(WGSL, "mask.wgsl"),
            atlas,
            selection,
        })
    }

    /// CPU reference for the shader's exact texel load and component mapping.
    fn capture(&self) -> Result<Image, SceneError> {
        if !matches!(&self.shader.source, Source::Wgsl(text) if text == WGSL) {
            return Err(SceneError::Unsupported);
        }
        let size = self.atlas.texture_descriptor.size;
        let stride = (size.width * size.height * 4) as usize;
        let layer = self.selection[4] as usize;
        let input = self
            .atlas
            .data
            .as_deref()
            .and_then(|bytes| bytes.chunks_exact(stride).nth(layer))
            .ok_or(SceneError::Atlas)?;
        let mut rgba = Vec::new();
        rgba.try_reserve_exact(stride)
            .map_err(|_| SceneError::Storage)?;
        for texel in input.as_chunks::<4>().0 {
            for &byte in &self.selection[..4] {
                rgba.push(texel[byte as usize]);
            }
        }
        Ok(Image::new(
            Extent3d {
                depth_or_array_layers: 1,
                ..size
            },
            TextureDimension::D2,
            rgba,
            TextureFormat::Rgba8Unorm,
            Default::default(),
        ))
    }
}

#[derive(Resource, Default)]
struct Capture(Option<Result<Image, SceneError>>);

fn draw(pass: Res<Pass>, mut capture: ResMut<Capture>) {
    capture.0 = Some(pass.capture());
}

fn snapshot(frame: SceneFrame, request: Action) -> Result<Image, SceneError> {
    let mut app = App::new();
    app.insert_resource(Pass::prepare(frame, request)?)
        .init_resource::<Capture>()
        .add_systems(Update, draw);
    app.update();
    app.world_mut()
        .resource_mut::<Capture>()
        .0
        .take()
        .ok_or(SceneError::Unsupported)?
}

fn example() -> Result<SceneFrame, SceneError> {
    use MaskChannel::*;
    let mask = ShaderMask::new(
        2,
        1,
        2,
        MaskFormat::Rgba8([Depth, Opacity, Thermal, Ridges]),
        Box::new([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]),
    )?;
    let mut frame = SceneFrame::new(
        MeshSource::Screen,
        Box::new([]),
        Box::new([RenderLayer::ShaderMask(mask)]),
    );
    frame.controls = Box::new([ViewportControl::Timeline {
        time_base: None,
        frames: 2,
        saved_times: Box::new([0.0, 0.25]),
    }]);
    Ok(frame)
}

fn main() -> Result<(), SceneError> {
    let image = snapshot(example()?, Action::SavedTime(0.25))?;
    let size = image.texture_descriptor.size;
    println!("Captured {} x {} RGBA8 pixels", size.width, size.height);
    Ok(())
}

#[cfg(test)]
mod tests;
