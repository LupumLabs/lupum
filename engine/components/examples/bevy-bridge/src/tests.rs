use super::*;
use naga::{
    AddressSpace, ShaderStage,
    valid::{Capabilities, ValidationFlags, Validator},
};

#[test]
fn the_wgsl_pass_validates_with_the_same_bindings_and_uniform_size() {
    let module = naga::front::wgsl::parse_str(WGSL).unwrap();
    Validator::new(ValidationFlags::all(), Capabilities::empty())
        .validate(&module)
        .unwrap();
    assert!(
        module
            .entry_points
            .iter()
            .any(|ep| ep.stage == ShaderStage::Vertex && ep.name == "fullscreen")
    );
    assert!(
        module
            .entry_points
            .iter()
            .any(|ep| ep.stage == ShaderStage::Fragment && ep.name == "shade")
    );
    let binding = |n| {
        module
            .global_variables
            .iter()
            .find_map(|(_, var)| {
                let slot = var.binding.as_ref()?;
                (slot.group == 0 && slot.binding == n).then_some(var)
            })
            .unwrap()
    };
    let image = binding(0);
    assert!(matches!(
        module.types[image.ty].inner,
        naga::TypeInner::Image {
            dim: naga::ImageDimension::D2,
            arrayed: true,
            class: naga::ImageClass::Sampled {
                kind: naga::ScalarKind::Float,
                multi: false
            }
        }
    ));
    let uniform = binding(1);
    assert_eq!(uniform.space, AddressSpace::Uniform);
    let naga::TypeInner::Struct { ref members, span } = module.types[uniform.ty].inner else {
        unreachable!()
    };
    assert_eq!(span, 32);
    for member in members {
        assert!(matches!(
            module.types[member.ty].inner,
            naga::TypeInner::Vector {
                size: naga::VectorSize::Quad,
                scalar: naga::Scalar::U32,
            }
        ));
    }
    assert_eq!(
        members.iter().map(|m| m.offset).collect::<Vec<_>>(),
        [0, 16]
    );
}

#[test]
fn one_to_one_array_upload_and_typed_seek_produce_the_expected_readback() {
    let pass = Pass::prepare(example().unwrap(), Action::Seek(1)).unwrap();
    let image = &pass.atlas;
    assert_eq!(image.texture_descriptor.format, TextureFormat::Rgba8Unorm);
    assert_eq!(image.texture_descriptor.size.depth_or_array_layers, 2);
    assert_eq!(
        image.texture_view_descriptor.as_ref().unwrap().dimension,
        Some(TextureViewDimension::D2Array)
    );
    assert_eq!(
        image.data.as_ref().unwrap(),
        &(1u8..=16).collect::<Vec<_>>()
    );
    assert_eq!(pass.selection, [2, 3, 0, 1, 1, 0, 0, 0]);
    let capture = |action| snapshot(example().unwrap(), action).unwrap().data.unwrap();
    assert_eq!(capture(Action::Seek(0)), [3, 4, 1, 2, 7, 8, 5, 6]);
    let second = capture(Action::SavedTime(0.25));
    assert_eq!(second, [11, 12, 9, 10, 15, 16, 13, 14]);
    assert_eq!(capture(Action::Seek(1)), second);
    assert_eq!(capture(Action::SavedFrame(1)), second);
}

#[test]
fn a_single_frame_still_binds_an_array_texture() {
    use MaskChannel::*;
    let mask = ShaderMask::new(
        1,
        1,
        1,
        // A three-cycle exposes a reversed channel map.
        MaskFormat::Rgba8([Ridges, Depth, Thermal, Opacity]),
        Box::new([7, 9, 11, 13]),
    )
    .unwrap();
    let mut frame = example().unwrap();
    frame.layers = Box::new([RenderLayer::ShaderMask(mask)]);
    frame.controls = Box::new([ViewportControl::Timeline {
        time_base: None,
        frames: 1,
        saved_times: Box::new([]),
    }]);
    let pass = Pass::prepare(frame, Action::Seek(0)).unwrap();
    assert_eq!(
        pass.atlas
            .texture_view_descriptor
            .as_ref()
            .unwrap()
            .dimension,
        Some(TextureViewDimension::D2Array)
    );
    assert_eq!(pass.capture().unwrap().data.unwrap(), [11, 7, 9, 13]);
}

#[test]
fn unsupported_actions_targets_and_extra_layers_are_never_silently_rendered() {
    for action in [
        Action::Seek(2),
        Action::SavedTime(0.5),
        Action::Play,
        Action::Step,
    ] {
        assert!(matches!(
            Pass::prepare(example().unwrap(), action),
            Err(SceneError::Control)
        ));
    }
    let mut extra = example().unwrap();
    extra.layers = Box::new([extra.layers[0].clone(), extra.layers[0].clone()]);
    assert!(matches!(
        Pass::prepare(extra, Action::Seek(0)),
        Err(SceneError::Unsupported)
    ));
    let mut wide = example().unwrap();
    let channels = [
        MaskChannel::Depth,
        MaskChannel::Thermal,
        MaskChannel::Opacity,
        MaskChannel::Ridges,
    ];
    let mask = ShaderMask::new(
        4097,
        1,
        2,
        MaskFormat::Rgba8(channels),
        vec![0; 4097 * 8].into(),
    )
    .unwrap();
    wide.layers = Box::new([RenderLayer::ShaderMask(mask)]);
    assert!(matches!(
        Pass::prepare(wide, Action::Seek(0)),
        Err(SceneError::Work)
    ));
}

#[test]
fn the_unsigned_full_frame_shader_refuses_other_valid_mask_encodings() {
    use lupum::viewport::MaskCrop;
    let frame = example().unwrap();
    let RenderLayer::ShaderMask(mask) = &frame.layers[0] else {
        unreachable!()
    };
    for incompatible in [
        ShaderMask::new(
            2,
            1,
            2,
            MaskFormat::R8(MaskChannel::Intensity),
            Box::new([1; 4]),
        )
        .unwrap(),
        mask.clone()
            .with_encodings(&[ChannelEncoding::Snorm8 { scale: 1.0 }; 4])
            .unwrap(),
        mask.clone()
            .with_crop(MaskCrop {
                full_extent: [4, 2],
                origin: [1, 0],
                rim: 0,
            })
            .unwrap(),
    ] {
        let mut frame = example().unwrap();
        frame.layers[0] = RenderLayer::ShaderMask(incompatible);
        assert!(matches!(
            Pass::prepare(frame, Action::Seek(0)),
            Err(SceneError::Unsupported)
        ));
    }
}
