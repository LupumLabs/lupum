//! Metadata-only bounds for the Kalos and Mary components.
#![cfg(feature = "media")]

mod support;

use lupum::{
    RolloutError,
    view::{Layer, Plot},
};
use maximum::media::*;
use proptest::prelude::*;
use serde_json::{Value, json};
use support::rollout;

fn png(width: u32, height: u32) -> Vec<u8> {
    let mut data = b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR".to_vec();
    data.extend(width.to_be_bytes());
    data.extend(height.to_be_bytes());
    data.extend([8, 6, 0, 0, 0]);
    data
}

fn webp(kind: &[u8; 4], payload: &[u8]) -> Vec<u8> {
    let size = payload.len() as u32;
    let mut data = b"RIFF".to_vec();
    data.extend((12 + size.next_multiple_of(2)).to_le_bytes());
    data.extend(b"WEBP");
    data.extend(kind);
    data.extend(size.to_le_bytes());
    data.extend(payload);
    data
}

fn lossless(width: u32, height: u32) -> Vec<u8> {
    let dimensions = (width - 1) | ((height - 1) << 14);
    let mut payload = vec![0x2f];
    payload.extend(dimensions.to_le_bytes());
    webp(b"VP8L", &payload)
}

fn inspect(bytes: &[u8]) -> Result<ImageHeader, RolloutError<MediaError>> {
    let mut run = rollout::<Header>(());
    let receipt = run.prepare(&json!({"bytes":bytes}).to_string())?.commit();
    Ok(serde_json::from_str(receipt.json()).unwrap())
}

#[test]
fn tiny_headers_do_not_authorize_unbounded_rasters() {
    for (w, h) in [(4097, 4096), (0x7fff_ffff, 0x7fff_ffff), (1, 16_777_217)] {
        assert!(matches!(
            inspect(&png(w, h)),
            Err(RolloutError::Compute(MediaError::Pixels))
        ));
    }
    let mut data = png(4096, 4096);
    data.resize(MAX_HEADER_BYTES, 77);
    let output = inspect(&data).unwrap();
    assert_eq!(output.image.decoded_rgba_bytes, 67_108_864);
    assert!(!output.image.fits_kalos_display_direct);
    assert!(serde_json::to_string(&output).unwrap().len() < 1024);
    data.push(0);
    assert!(matches!(inspect(&data), Err(RolloutError::Input)));
}

#[test]
fn png_encoding_fields_must_describe_a_legal_header() {
    for (color, depth) in [(0, 1), (2, 16), (3, 4), (4, 8), (6, 16)] {
        let mut header = png(16, 8);
        header[24..26].copy_from_slice(&[depth, color]);
        header[28] = 1;
        assert_eq!(inspect(&header).unwrap().image.bit_depth, Some(depth));
    }
    for (at, value) in [(24, 4), (25, 1), (26, 1), (27, 1), (28, 2), (28, 255)] {
        let mut header = png(16, 8);
        header[at] = value;
        assert!(matches!(
            inspect(&header),
            Err(RolloutError::Compute(MediaError::Invalid(_)))
        ));
    }
    assert!(matches!(
        inspect(&png(u32::MAX, u32::MAX)),
        Err(RolloutError::Compute(MediaError::Invalid(_)))
    ));
}

#[test]
fn jpeg_requires_a_marker_after_each_segment_and_the_exact_sof_descriptor_list() {
    let mut run = rollout::<Header>(());
    // A comment can be followed by marker fill bytes.
    let prefix = [0xff_u8, 0xd8, 0xff, 0xfe, 0, 2];
    let frame = [0xc0, 0, 11, 8, 0, 8, 0, 16, 1, 1, 0x11, 0];
    let valid = [&prefix[..], &[0xff, 0xff], &frame].concat();
    let receipt = run
        .prepare(&json!({"bytes":valid}).to_string())
        .unwrap()
        .commit();
    let image: ImageHeader = serde_json::from_str(receipt.json()).unwrap();
    assert_eq!((image.image.width, image.image.height), (16, 8));
    let revision = receipt.revision().clone();
    let scene = run.scene().layers().to_vec();
    for bytes in [
        [&prefix[..], &frame].concat(),
        [&prefix[..], &[0xff, 0, 0, 2, 0xff], &frame].concat(),
        [&prefix[..], &[0xff, 2, 0, 2, 0xff], &frame].concat(),
        [&prefix[..], &[0xff, 0xc0, 0, 8, 8, 0, 8, 0, 16, 1]].concat(),
        [&prefix[..], &[0xff, 0xc0, 0, 8, 8, 0, 8, 0, 16, 0]].concat(),
        [&prefix[..], &[0xff, 0xc0, 0, 2, 0xff], &frame].concat(),
    ] {
        assert!(matches!(
            run.prepare(&json!({"bytes":bytes}).to_string()),
            Err(RolloutError::Compute(MediaError::Invalid(_)))
        ));
    }
    assert_eq!(run.receipt().unwrap().revision(), &revision);
    assert_eq!(run.scene().layers(), scene);
}

#[test]
fn jpeg_precision_and_component_descriptors_are_checked_before_measurement() {
    let frame = [
        0xff, 0xd8, 0xff, 0xc2, 0, 14, 12, 0, 8, 0, 16, 2, 1, 0x22, 0, 2, 0x11, 1,
    ];
    assert_eq!(inspect(&frame).unwrap().image.bit_depth, Some(12));
    for (at, value) in [
        (3, 0xc0),
        (3, 0xc3),
        (6, 0),
        (11, 1),
        (13, 0),
        (15, 1),
        (16, 0x51),
        (17, 4),
    ] {
        let mut bad = frame;
        bad[at] = value;
        assert!(image_header(&bad).is_err());
    }
}

#[test]
fn dimensions_require_a_complete_header_for_each_supported_signature() {
    let jpg = vec![255_u8, 216, 255, 192, 0, 11, 8, 0, 8, 0, 16, 1, 1, 17, 0];
    let extended = webp(b"VP8X", &[0, 0, 0, 0, 15, 0, 0, 7, 0, 0]);
    let lossy = webp(b"VP8 ", &[16, 0, 0, 0x9d, 1, 0x2a, 16, 0, 8, 0]);
    for (format, bytes) in [
        ("png", png(16, 8)),
        ("jpeg", jpg),
        ("webp", extended),
        ("webp", lossy),
    ] {
        let report = inspect(&bytes).unwrap();
        assert_eq!(report.format.as_str(), format);
        assert_eq!(report.image.width, 16);
        assert_eq!(report.image.height, 8);
        for prefix in 0..bytes.len() {
            assert!(inspect(&bytes[..prefix]).is_err());
        }
    }
}

#[test]
fn lossless_webp_needs_25_bytes_even_when_the_declared_stream_is_longer() {
    let mut bytes = lossless(1025, 513);
    bytes[4..8].copy_from_slice(&1012_u32.to_le_bytes());
    bytes[16..20].copy_from_slice(&1000_u32.to_le_bytes());
    assert_eq!(bytes.len(), 25);
    assert!(matches!(
        inspect(&bytes[..24]),
        Err(RolloutError::Compute(MediaError::Invalid(_)))
    ));
    for len in 25..=30 {
        bytes.resize(len, 0);
        let header = inspect(&bytes).unwrap();
        assert_eq!(header.format, ImageFormat::Webp);
        assert_eq!((header.image.width, header.image.height), (1025, 513));
    }
}

#[test]
fn dimensions_outside_declared_records_cannot_replace_a_measurement() {
    let mut run = rollout::<Header>(());
    let first = run
        .prepare(&json!({"bytes":png(1,1)}).to_string())
        .unwrap()
        .commit();
    let revision = first.revision().clone();
    let scene = run.scene().layers().to_vec();
    let mut reject = |bytes| {
        assert!(matches!(
            run.prepare(&json!({"bytes":bytes}).to_string()),
            Err(RolloutError::Compute(MediaError::Invalid(_)))
        ));
    };
    for size in [0, 12, 14, u32::MAX] {
        let mut bytes = png(16, 8);
        bytes[8..12].copy_from_slice(&size.to_be_bytes());
        reject(bytes);
    }
    for mut bytes in [
        webp(b"VP8X", &[0, 0, 0, 0, 15, 0, 0, 7, 0, 0]),
        webp(b"VP8 ", &[16, 0, 0, 0x9d, 1, 0x2a, 16, 0, 8, 0]),
        lossless(16, 8),
    ] {
        let mut truncated = bytes.clone();
        truncated[16] -= 1;
        reject(truncated);
        let mut overflow = bytes.clone();
        overflow[16..20].copy_from_slice(&u32::MAX.to_le_bytes());
        reject(overflow);
        bytes[4] -= 2;
        reject(bytes);
    }
    assert_eq!(run.receipt().unwrap().revision(), &revision);
    assert_eq!(run.scene().layers(), scene);
}

#[test]
fn webp_payloads_must_identify_the_dimension_record() {
    let mut lossless = lossless(16, 8);
    lossless[24] |= 0x20;
    assert!(image_header(&lossless).is_err());
    lossless[24] &= 0x1f;
    lossless[20] = 0;
    assert!(image_header(&lossless).is_err());
    let mut lossy = webp(b"VP8 ", &[16, 0, 0, 0x9d, 1, 0x2a, 16, 0, 8, 0]);
    lossy[20] |= 1;
    assert!(image_header(&lossy).is_err());
    lossy[20] &= !1;
    lossy[23] = 0;
    assert!(image_header(&lossy).is_err());
}

#[test]
fn invalid_or_cancelled_prefixes_cannot_replace_an_accepted_view() {
    let mut run = rollout::<Header>(());
    let accepted = run
        .prepare(&json!({"bytes":png(16,8)}).to_string())
        .unwrap()
        .commit()
        .revision()
        .clone();
    let layers = run.scene().layers().to_vec();
    for bad in [
        json!({"bytes":png(0,1)}),
        json!({"bytes":[256]}),
        json!({"bytes":[255,216,255,192,255,255]}),
        json!({"bytes":png(16,8),"path":"test.png"}),
        json!({"bytes":vec![0;30_000]}),
        json!([png(16, 8)]),
    ] {
        assert!(run.prepare(&bad.to_string()).is_err());
    }
    drop(
        run.prepare(&json!({"bytes":png(1024,1)}).to_string())
            .unwrap(),
    );
    assert_eq!(run.receipt().unwrap().revision(), &accepted);
    assert_eq!(run.scene().layers(), layers);
}

#[test]
fn saturation_and_strict_shapes_apply_to_nested_channels() {
    let mut run = rollout::<RgbProfile>(());
    let input = json!({"initial_phase":"adjusting","stimulus":{"r":254,"g":251,"b":250},"steps":1});
    let first = run.prepare(&input.to_string()).unwrap().commit();
    let result: Value = serde_json::from_str(first.json()).unwrap();
    assert_eq!(result["matched_profile"], json!({"r":255,"g":255,"b":255}));
    assert_eq!(result["final_phase"], "settled");
    assert_eq!(
        run.scene().layers(),
        &[Layer::Plot(
            "Matched RGB channels",
            Plot::Bars,
            vec![255.0; 3]
        )]
    );
    for (field, value) in [
        ("stimulus", json!({"r":1,"g":1,"b":1,"opacity":75})),
        ("stimulus", json!([254, 251, 250])),
        ("initial_phase", json!({"adjusting":null})),
        ("steps", json!(256)),
    ] {
        let mut bad = input.clone();
        bad[field] = value;
        assert!(run.prepare(&bad.to_string()).is_err());
    }
}

proptest! {
    #[test]
    fn jpeg_counts_must_match_declared_descriptors(
        count in 0_u8..=8, records in 0_u8..=8, fill in 1_usize..=6, progressive in any::<bool>(),
    ) {
        let mut data = vec![0xff, 0xd8, 0xff, 0xe0, 0, 2];
        data.extend(core::iter::repeat_n(0xff, fill));
        let marker = if progressive { 0xc2 } else { 0xc0 };
        data.extend([marker, 0, 8 + 3 * records, 8, 0, 8, 0, 16, count]);
        for id in 0..records {
            data.extend([id, 0x11, 0]);
        }
        prop_assert_eq!(inspect(&data).is_ok(), count != 0 && count == records && (!progressive || count <= 4));
    }

    #[test]
    fn lossless_dimensions_use_both_14_bit_fields_and_respect_pixel_limits(
        width in 1_u32..=16384, height in 1_u32..=16384
    ) {
        let bytes = lossless(width, height);
        let image = image_header(&bytes).unwrap().unwrap().image;
        prop_assert_eq!((image.width, image.height), (width, height));
        if u64::from(width) * u64::from(height) <= KALOS_DISPLAY_MAX_PIXELS {
            prop_assert_eq!(inspect(&bytes).unwrap().image, image);
        } else {
            prop_assert!(matches!(inspect(&bytes), Err(RolloutError::Compute(MediaError::Pixels))));
        }
    }

    #[test]
    fn constant_time_adaptation_agrees_with_single_steps(
        (r,g,b,steps) in any::<(u8,u8,u8,u8)>(),
        phase in prop::sample::select(&[AdaptationPhase::Bleary,AdaptationPhase::Adjusting,AdaptationPhase::Settled])
    ) {
        let rgb=RgbColor::new(r,g,b);
        let wanted=(0..steps).fold(phase,|p,_| p.advance());
        let mut run=rollout::<RgbProfile>(());
        let input=json!({"initial_phase":phase,"stimulus":rgb,"steps":steps}).to_string();
        let result:Profile=serde_json::from_str(run.prepare(&input).unwrap().commit().json()).unwrap();
        prop_assert_eq!(result.final_phase,wanted);
        prop_assert_eq!(result.matched_profile,rgb.add_sat(wanted.rgb_gain()));
    }

    #[test]
    fn arbitrary_prefixed_bytes_either_fail_or_return_bounded_metadata(
        prefix in prop_oneof![Just(&b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR"[..]), Just(&b"\xff\xd8\xff"[..]), Just(&b"RIFF\x16\0\0\0WEBPVP8X"[..])],
        body in prop::collection::vec(any::<u8>(),0..=512)
    ) {
        let bytes=[prefix,&body].concat();
        let parsed=image_header(&bytes);
        let response=inspect(&bytes);
        match parsed {
            Ok(Some(header)) if header.image.fits_kalos_decode_budget => {
                let metadata=response.unwrap().image;
                let size=u64::from(metadata.width)*u64::from(metadata.height);
                prop_assert!((1..=KALOS_DISPLAY_MAX_PIXELS).contains(&size));
                prop_assert_eq!(metadata.decoded_rgba_bytes,size*4);
                prop_assert_eq!(metadata,header.image);
            }
            _ => prop_assert!(response.is_err()),
        }
    }
}
