//! Packed temporal masks and exact host-checked ledger values.
#![cfg(feature = "viewport")]

use lupum::viewport::*;
use proptest::prelude::*;

const RGBA: [MaskChannel; 4] = [
    MaskChannel::Opacity,
    MaskChannel::Thermal,
    MaskChannel::Ridges,
    MaskChannel::Depth,
];

fn screen(layers: impl Into<Box<[RenderLayer]>>) -> SceneFrame {
    SceneFrame::new(MeshSource::Screen, Box::new([]), layers.into())
}

fn ledger(name: &str, value: TelemetryValue) -> Telemetry {
    Telemetry {
        lane: None,
        name: name.into(),
        unit: "1".into(),
        value,
    }
}

fn readings(entries: impl Into<Box<[Telemetry]>>) -> SceneFrame {
    let mut frame = screen([]);
    frame.telemetry = entries.into();
    frame
}

#[test]
fn subnormal_heat_and_full_width_counters_reach_the_verifier_exactly() {
    use TelemetryValue::*;
    const TINY: f64 = f64::from_bits(1);
    assert_eq!(TINY as f32, 0.0);
    let values = [F64(TINY), U64(u64::MAX), I64(i64::MIN), Bool(true)];
    let names = ["heat", "credits", "balance", "stable"];
    let frame = || {
        readings(
            names
                .into_iter()
                .zip(values)
                .map(|(n, v)| ledger(n, v))
                .collect::<Vec<_>>(),
        )
    };
    let grant = |bytes| {
        ViewportPolicy::new(bytes, 4).verify_telemetry(move |_, entry| {
            let index = names
                .iter()
                .position(|&name| name == entry.name.as_ref())
                .unwrap();
            entry.value == values[index] && entry.unit.as_ref() == "1"
        })
    };
    let bytes = 72 + 44 + 4 * 3 + 3 * 9 + 2 + 4 + 7 + 7 + 6 + 4;
    let scene = ViewportScene::decode(frame(), &grant(bytes)).unwrap();
    assert_eq!(scene.payload_bytes(), u64::from(bytes));
    assert_eq!(scene.display_items(), 4);
    assert_eq!(
        scene.labels().collect::<Vec<_>>(),
        ["heat", "1", "credits", "1", "balance", "1", "stable", "1"]
    );
    assert_eq!(
        ViewportScene::decode(frame(), &grant(bytes - 1)).unwrap_err(),
        SceneError::Bytes
    );
    let mut forged = frame();
    forged.telemetry[0] = ledger("heat", F64(0.0));
    assert_eq!(
        ViewportScene::decode(forged, &grant(bytes)).unwrap_err(),
        SceneError::Provenance
    );
    assert_ne!(F64(-0.0), F64(0.0));
    assert_ne!(I64(1), U64(1));
    assert_ne!(U64(1), Bool(true));
}

#[test]
fn invalid_evidence_never_reaches_a_trusted_callback_or_formatting() {
    let grant = ViewportPolicy::new(4096, 10).verify_telemetry(|_, _| panic!("invalid frame"));
    let make = |name, number| {
        readings([
            ledger("secret", TelemetryValue::Bool(true)),
            ledger(name, TelemetryValue::F64(number)),
        ])
    };
    for (name, value, error) in [
        ("other", f64::INFINITY, SceneError::Domain),
        ("other", f64::NAN, SceneError::Domain),
        ("other", f64::NEG_INFINITY, SceneError::Domain),
        ("secret", 1.0, SceneError::Labels),
        ("other\n", 1.0, SceneError::Labels),
    ] {
        assert_eq!(
            ViewportScene::decode(make(name, value), &grant).unwrap_err(),
            error
        );
    }
    let value = TelemetryValue::U64(123456);
    let item = ledger("secret", value);
    assert!(!format!("{item:?}").contains("secret"));
    assert!(!format!("{item:?} {value:?}").contains("123456"));
}

fn mask() -> ShaderMask {
    ShaderMask::new(3, 2, 2, MaskFormat::Rgba8(RGBA), (0..48).collect()).unwrap()
}

fn player(frames: u32) -> SceneFrame {
    let mut frame = screen([RenderLayer::ShaderMask(mask())]);
    frame.controls = Box::new([ViewportControl::Timeline {
        time_base: None,
        frames,
        saved_times: Box::new([]),
    }]);
    frame
}

#[test]
fn a_temporal_atlas_needs_its_own_grant_and_matching_timeline() {
    let grant = |bytes, items| {
        ViewportPolicy::new(bytes, items)
            .allow_controls()
            .allow_shader_mask(40)
    };
    let bytes = 72 + 44 + 12 + 23 + 48 + 20;
    let scene = ViewportScene::decode(player(2), &grant(bytes, 52)).unwrap();
    assert_eq!(scene.payload_bytes(), u64::from(bytes));
    assert_eq!(scene.display_items(), 52);
    assert_eq!(scene.shader_mask_pixels(), Some(40));
    assert_eq!(scene.volume_pixels(), None);
    let RenderLayer::ShaderMask(atlas) = &scene.frame().layers[0] else {
        unreachable!()
    };
    assert_eq!(atlas.format(), MaskFormat::Rgba8(RGBA));
    assert_eq!(atlas.dimensions(), [3, 2, 2]);
    assert_eq!(atlas.frame(0), Some(&atlas.bytes()[..24]));
    assert_eq!(atlas.frame(1), Some(&atlas.bytes()[24..]));
    assert_eq!(atlas.frame(2), None);
    assert_eq!(atlas.frame(u32::MAX), None);
    for (policy, error) in [
        (grant(bytes - 1, 52), SceneError::Bytes),
        (grant(bytes, 51), SceneError::Work),
        (
            grant(bytes, 52).allow_shader_mask(0),
            SceneError::Unsupported,
        ),
        (
            ViewportPolicy::new(bytes, 52)
                .allow_controls()
                .allow_volume(40),
            SceneError::Unsupported,
        ),
        (
            grant(bytes, u64::from(u32::MAX)).allow_shader_mask(u32::MAX),
            SceneError::Work,
        ),
    ] {
        assert_eq!(
            ViewportScene::decode(player(2), &policy).unwrap_err(),
            error
        );
    }
    for count in [1, 3] {
        assert_eq!(
            ViewportScene::decode(player(count), &grant(bytes, 52)).unwrap_err(),
            SceneError::Control
        );
    }
}

#[test]
fn malformed_or_aliased_temporal_masks_are_refused_at_construction() {
    let invalid = |w, h, t, n| ShaderMask::new(w, h, t, MaskFormat::Rgba8(RGBA), vec![0; n].into());
    for (w, h, t, n) in [
        (0, 1, 1, 0),
        (1, 0, 1, 0),
        (1, 1, 0, 0),
        (u32::MAX, 2, 2, 0),
        (1 << 16, 1 << 16, 1, 0),
        (1 << 30, 1, 1, 0),
        (2, 3, 4, 95),
        (2, 3, 4, 97),
    ] {
        assert_eq!(invalid(w, h, t, n), Err(SceneError::Atlas));
    }
    assert_eq!(
        ShaderMask::new(
            1,
            1,
            1,
            MaskFormat::Rgba8([MaskChannel::Depth; 4]),
            Box::new([0; 4])
        ),
        Err(SceneError::Atlas)
    );
    let mut channels = RGBA;
    channels.swap(0, 3);
    let atlas =
        ShaderMask::new(1, 1, 1, MaskFormat::Rgba8(channels), Box::new([1, 2, 3, 4])).unwrap();
    assert_eq!(atlas.format(), MaskFormat::Rgba8(channels));
    assert!(!format!("{atlas:?}").contains("1, 2, 3, 4"));
}

proptest! {
    #[test]
    fn arbitrary_binary64_is_finite_and_exact_or_refused(bits in any::<u64>()) {
        let n = f64::from_bits(bits);
        let frame = readings([ledger("value", TelemetryValue::F64(n))]);
        let grant = ViewportPolicy::new(1024, 1).verify_telemetry(move |_, value| {
            matches!(value.value, TelemetryValue::F64(x) if x.to_bits() == bits)
        });
        prop_assert_eq!(ViewportScene::decode(frame, &grant).is_ok(), n.is_finite());
    }

    #[test]
    fn frames_partition_the_exact_input(
        width in 1u32..24, height in 1u32..24, frames in 1u32..10, extra in -1..=1i32
    ) {
        let stride = (width * height * 4) as usize;
        let length = (stride * frames as usize).checked_add_signed(extra as isize).unwrap();
        let data = (0..length).map(|n| n as u8).collect();
        let atlas = ShaderMask::new(width, height, frames, MaskFormat::Rgba8(RGBA), data);
        prop_assert_eq!(atlas.is_ok(), extra == 0);
        if let Ok(atlas) = atlas {
            for (i, part) in atlas.bytes().chunks_exact(stride).enumerate() {
                prop_assert_eq!(atlas.frame(i as u32), Some(part));
            }
        }
    }
}

#[test]
fn telemetry_only_screens_are_bounded_and_cannot_claim_a_lane() {
    let make = |n| {
        readings(
            (0..n)
                .map(|i| ledger(&format!("heat {i}"), TelemetryValue::U64(i)))
                .collect::<Vec<_>>(),
        )
    };
    let grant = ViewportPolicy::new(4096, 63).verify_telemetry(|_, _| panic!("invalid telemetry"));
    for (n, error) in [
        (0, SceneError::Layers),
        (64, SceneError::Work),
        (65, SceneError::Telemetry),
    ] {
        assert_eq!(ViewportScene::decode(make(n), &grant).unwrap_err(), error);
    }
    let mut frame = make(1);
    frame.telemetry[0].lane = Some(0);
    assert_eq!(
        ViewportScene::decode(frame, &grant).unwrap_err(),
        SceneError::Telemetry
    );
}

fn intensity(width: u32, height: u32, frames: u32) -> ShaderMask {
    ShaderMask::new(
        width,
        height,
        frames,
        MaskFormat::R8(MaskChannel::Intensity),
        vec![42; (width * height * frames) as usize].into(),
    )
    .unwrap()
}

fn clock() -> TimeBase {
    TimeBase {
        tick_num: 1,
        tick_den: 48_000,
        first_sample: 24_000,
        block_stride: 384,
        origin: SampleOrigin::Start,
        valid_interval: Some([24_000, 24_768]),
        held_tail: 8,
    }
}

#[test]
fn cropped_signed_signal_preserves_packed_rows_and_exact_charges() {
    let crop = MaskCrop {
        full_extent: [256, 128],
        origin: [131, 48],
        rim: 3,
    };
    let make = || {
        ShaderMask::new(
            125,
            80,
            2,
            MaskFormat::R8(MaskChannel::Signed),
            vec![0x80; 20_000].into(),
        )
        .unwrap()
        .with_encodings(&[ChannelEncoding::Snorm8 { scale: 1e-30 }])
        .unwrap()
        .with_crop(crop)
        .unwrap()
        .with_time_base(clock())
        .unwrap()
    };
    let mask = make();
    assert_eq!(mask.padded_row_bytes(256), Ok(256));
    assert_eq!(mask.padded_row_bytes(0), Err(SceneError::Bytes));
    assert_eq!(mask.frame(0).unwrap().len(), 10_000);
    assert_eq!(mask.frame(1).unwrap(), &[0x80; 10_000]);
    assert_eq!(mask.frame(2), None);
    assert_eq!(mask.crop(), Some(crop));
    assert_eq!(mask.encodings(), [ChannelEncoding::Snorm8 { scale: 1e-30 }]);
    assert_eq!(
        mask.time_base().unwrap().finalized_interval(),
        Some([24_000, 24_760])
    );
    let bytes = 72 + 44 + 12 + 15 + 10 + 18 + 50 + 20_000;
    let host = |bytes, items| ViewportPolicy::new(bytes, items).allow_shader_mask(192_000);
    let frame = || screen([RenderLayer::ShaderMask(make())]);
    let admitted = ViewportScene::decode(frame(), &host(bytes, 212_000)).unwrap();
    assert_eq!(admitted.payload_bytes(), u64::from(bytes));
    assert_eq!(admitted.display_items(), 212_000);
    assert_eq!(
        ViewportScene::decode(frame(), &host(bytes - 1, 212_000)).unwrap_err(),
        SceneError::Bytes
    );
    assert_eq!(
        ViewportScene::decode(frame(), &host(bytes, 211_999)).unwrap_err(),
        SceneError::Work
    );
    let atlas = ShaderMask::new(
        125,
        80,
        1,
        MaskFormat::Rgba8([
            MaskChannel::Intensity,
            MaskChannel::Signed,
            MaskChannel::Moment,
            MaskChannel::Depth,
        ]),
        vec![0; 40_000].into(),
    )
    .unwrap();
    assert_eq!(atlas.padded_row_bytes(256), Ok(512));
    assert_eq!(atlas.bytes().len(), 40_000);
}

#[test]
fn metadata_cannot_authorize_an_invalid_footprint_or_encoding() {
    let mask = intensity(5, 6, 2);
    for encodings in [&[][..], &[ChannelEncoding::Unorm8; 2]] {
        assert_eq!(
            mask.clone().with_encodings(encodings),
            Err(SceneError::Atlas)
        );
    }
    for scale in [0.0, -0.0, -1.0, f64::INFINITY, f64::NAN] {
        assert_eq!(
            mask.clone()
                .with_encodings(&[ChannelEncoding::Snorm8 { scale }]),
            Err(SceneError::Atlas)
        );
    }
    assert_eq!(
        mask.clone().with_time_base(TimeBase {
            held_tail: 768,
            ..clock()
        }),
        Err(SceneError::Time)
    );
    for (origin, rim) in [([0, 0], 3), ([11, 0], 0), ([0, u32::MAX], 1)] {
        assert_eq!(
            mask.clone().with_crop(MaskCrop {
                full_extent: [15, 6],
                origin,
                rim
            }),
            Err(SceneError::Atlas)
        );
    }
}

#[test]
fn mask_evidence_is_mandatory_for_every_layer_under_strict_policy() {
    let make = || {
        screen([
            RenderLayer::ShaderMask(mask()),
            RenderLayer::ShaderMask(intensity(1, 1, 2)),
        ])
    };
    let policy = || ViewportPolicy::new(4096, 400).allow_shader_mask(32);
    let strict = || policy().require_verified_mask(true);
    assert_eq!(
        ViewportScene::decode(make(), &strict()).unwrap_err(),
        SceneError::Provenance
    );
    let missing = readings([ledger("t", TelemetryValue::Bool(true))]);
    let host = strict()
        .verify_telemetry(|_, _| true)
        .verify_mask(|_, _, _| true);
    assert_eq!(
        ViewportScene::decode(missing, &host).unwrap_err(),
        SceneError::Provenance
    );
    for require in [false, true] {
        let host = policy()
            .require_verified_mask(require)
            .verify_mask(|_, index, _| index == 0);
        assert_eq!(
            ViewportScene::decode(make(), &host).unwrap_err(),
            SceneError::Provenance
        );
    }
    let host = strict().verify_mask(|frame, index, candidate| {
        let RenderLayer::ShaderMask(stored) = &frame.layers[index as usize] else {
            return false;
        };
        core::ptr::eq(stored, candidate)
            && match index {
                0 => candidate == &mask(),
                1 => candidate == &intensity(1, 1, 2),
                _ => false,
            }
    });
    ViewportScene::decode(make(), &host).unwrap();
    let mut forged = make();
    forged.layers[1] = RenderLayer::ShaderMask(intensity(1, 1, 2).with_time_base(clock()).unwrap());
    assert_eq!(
        ViewportScene::decode(forged, &host).unwrap_err(),
        SceneError::Provenance
    );
}

#[test]
fn a_timeline_cannot_alias_another_mask_phase() {
    let propose = |a, b| {
        let mut frame = player(2);
        frame.layers[0] = RenderLayer::ShaderMask(mask().with_time_base(a).unwrap());
        frame
            .overlay(RenderLayer::ShaderMask(mask().with_time_base(b).unwrap()))
            .unwrap();
        frame
    };
    let host = || {
        ViewportPolicy::new(2048, 512)
            .allow_controls()
            .allow_shader_mask(32)
    };
    let shifted = TimeBase {
        origin: SampleOrigin::End,
        ..clock()
    };
    let invalid = host().verify_mask(|_, _, _| panic!("unvalidated clock"));
    assert_eq!(
        ViewportScene::decode(propose(clock(), shifted), &invalid).unwrap_err(),
        SceneError::Time
    );
    let mut frame = propose(clock(), clock());
    let ViewportControl::Timeline { time_base, .. } = &mut frame.controls[0] else {
        unreachable!()
    };
    *time_base = Some(shifted);
    assert_eq!(
        ViewportScene::decode(frame, &invalid).unwrap_err(),
        SceneError::Time
    );
    let equivalent = TimeBase {
        tick_num: 2,
        tick_den: 96_000,
        held_tail: 384,
        ..clock()
    };
    ViewportScene::decode(propose(clock(), equivalent), &host()).unwrap();
}

proptest! {
    #[test]
    fn crop_and_pitch_agree_with_unbounded_rectangle_arithmetic(
        w in 1..32u32, h in 1..32u32, x in any::<u32>(), y in any::<u32>(),
        rim in 0..17u16, dx in 0..34u32, dy in 0..34u32, align in any::<u32>(),
    ) {
        let mask = intensity(w,h,1);
        let full_extent = [x.saturating_add(dx), y.saturating_add(dy)];
        let fits = u64::from(x)+u64::from(w) <= u64::from(full_extent[0])
            && u64::from(y)+u64::from(h) <= u64::from(full_extent[1]) && 2*u32::from(rim) < w.min(h);
        let expected = (align > 0).then(|| w.div_ceil(align)*align);
        prop_assert_eq!(mask.padded_row_bytes(align).ok(), expected);
        let crop = MaskCrop { full_extent, origin: [x,y], rim };
        prop_assert_eq!(mask.with_crop(crop).is_ok(), fits);
    }
}

#[test]
fn intersections_exclude_touching_and_held_ticks_on_negative_time_axes() {
    let recording = |start: i64| {
        let base = TimeBase {
            first_sample: start,
            valid_interval: Some([start, start + 768]),
            ..clock()
        };
        mask().with_time_base(base).unwrap().time_base().unwrap()
    };
    let left = recording(-1000);
    assert_eq!(left.finalized_interval(), Some([-1000, -240]));
    for (start, overlap) in [
        (-1001, Some([-1000, -241])),
        (-241, Some([-241, -240])),
        (-240, None),
        (-239, None),
        (200, None),
    ] {
        let right = recording(start);
        assert_eq!(left.common_finalized_interval(right), overlap);
        assert_eq!(right.common_finalized_interval(left), overlap);
    }
}
