//! Exact recording intervals and bounded one-dimensional tracks.
#![cfg(feature = "viewport")]

use lupum::viewport::*;
use proptest::prelude::*;

fn audio(held_tail: u32) -> TimeBase {
    TimeBase {
        tick_num: 1,
        tick_den: 48_000,
        first_sample: 24_000,
        block_stride: 384,
        origin: SampleOrigin::Start,
        valid_interval: Some([24_000, 72_000]),
        held_tail,
    }
}

fn track(count: usize) -> Series1D {
    Series1D {
        name: "pitch".into(),
        x_unit: "s".into(),
        y_unit: "Hz".into(),
        x_origin: 0.5,
        x_stride: 0.008,
        data: SeriesData::Samples(vec![1.0; count].into()),
        style: SeriesStyle::Line,
        scale_to_si: 440.0,
        y_offset_si: 0.0,
        range: [0.0, 2.0],
        exact_zero: true,
        time_base: None,
    }
}

fn admit(series: Series1D, policy: &ViewportPolicy) -> Result<ViewportScene, SceneError> {
    let frame = SceneFrame::new(
        MeshSource::Screen,
        Box::new([]),
        Box::new([RenderLayer::Series1D(series)]),
    );
    ViewportScene::decode(frame, policy)
}

#[test]
fn audio_hops_keep_phase_and_exclude_both_provisional_tails() {
    let a = audio(8);
    let mut b = audio(384);
    b.tick_num = 2;
    b.tick_den = 96_000;
    assert_eq!(a.sample_at(0), Some(24_000));
    assert_eq!(a.sample_at(0).unwrap() % 384, 192);
    b.origin = SampleOrigin::Center;
    assert_eq!(b.sample_at(0), Some(24_192));
    b.origin = SampleOrigin::End;
    assert_eq!(b.sample_at(124), Some(71_999));
    a.validate(125).unwrap();
    b.validate(125).unwrap();
    assert_eq!(a.finalized_interval(), Some([24_000, 71_992]));
    assert_eq!(a.common_finalized_interval(b), Some([24_000, 71_616]));
    b.tick_den += 1;
    assert_eq!(a.common_finalized_interval(b), None);
    b.tick_den -= 1;
    b.valid_interval = None;
    assert_eq!(a.common_finalized_interval(b), None);
    assert_eq!(b.validate(125), Err(SceneError::Time));
}

#[test]
fn a_clock_must_fit_the_attached_payload_and_signed_sample_axis() {
    let policy = ViewportPolicy::new(16_384, 125);
    let mut timed = track(125);
    timed.time_base = Some(audio(8));
    let scene = admit(timed, &policy).unwrap();
    assert_eq!(scene.display_items(), 125);
    assert_eq!(scene.labels().collect::<Vec<_>>(), ["pitch", "s", "Hz"]);
    for bad in [
        TimeBase {
            tick_den: 0,
            ..audio(8)
        },
        TimeBase {
            block_stride: 0,
            ..audio(8)
        },
        TimeBase {
            first_sample: i64::MAX,
            ..audio(8)
        },
        TimeBase {
            valid_interval: Some([23_999, 72_000]),
            ..audio(8)
        },
        TimeBase {
            valid_interval: Some([24_000, 72_001]),
            ..audio(8)
        },
        audio(48_000),
    ] {
        let mut series = track(125);
        series.time_base = Some(bad);
        assert_eq!(admit(series, &policy).unwrap_err(), SceneError::Time);
    }
    let mut timeline = SceneFrame::new(
        MeshSource::Screen,
        Box::new([]),
        Box::new([RenderLayer::Series1D(track(125))]),
    );
    timeline.controls = Box::new([ViewportControl::Timeline {
        frames: 124,
        time_base: Some(audio(0)),
        saved_times: Box::new([]),
    }]);
    assert_eq!(
        ViewportScene::decode(timeline, &policy.allow_controls()).unwrap_err(),
        SceneError::Time
    );
}

#[test]
fn long_tracks_are_limited_by_bytes_and_points_before_traversal() {
    let n = 48_000;
    let bytes = 72 + 44 + 12 + 47 + 8 + 4 * n as u32;
    let scene = admit(track(n), &ViewportPolicy::new(bytes, n as u64)).unwrap();
    assert_eq!(scene.payload_bytes(), u64::from(bytes));
    let invalid = || {
        let mut series = track(n);
        let SeriesData::Samples(ref mut points) = series.data else {
            unreachable!()
        };
        points[0] = f32::NAN;
        series
    };
    assert_eq!(
        admit(invalid(), &ViewportPolicy::new(bytes - 1, n as u64)).unwrap_err(),
        SceneError::Bytes
    );
    assert_eq!(
        admit(invalid(), &ViewportPolicy::new(bytes, n as u64 - 1)).unwrap_err(),
        SceneError::Work
    );
    assert_eq!(
        admit(invalid(), &ViewportPolicy::new(bytes, n as u64)).unwrap_err(),
        SceneError::Domain
    );
}

#[test]
fn timed_envelope_charges_both_endpoints_and_the_recording_extent() {
    let bins = || Series1D {
        data: SeriesData::Envelope(vec![[0.0, 1.0]; 125].into()),
        style: SeriesStyle::Envelope,
        time_base: Some(audio(8)),
        ..track(0)
    };
    let bytes = 72 + 44 + 12 + 47 + 8 + 50 + 125 * 8;
    let scene = admit(bins(), &ViewportPolicy::new(bytes, 125)).unwrap();
    assert_eq!(scene.payload_bytes(), u64::from(bytes));
    assert_eq!(
        admit(bins(), &ViewportPolicy::new(bytes - 1, 125)).unwrap_err(),
        SceneError::Bytes
    );
}

#[test]
fn unsampled_range_endpoints_cannot_underflow_to_zero() {
    for range in [[-1e-30, 1.0], [-1.0, 1e-30]] {
        let series = Series1D {
            data: SeriesData::Samples(Box::new([0.0])),
            range,
            scale_to_si: 1e-300,
            ..track(0)
        };
        assert_eq!(
            admit(series, &ViewportPolicy::new(2048, 1)).unwrap_err(),
            SceneError::Domain
        );
    }
}

#[test]
fn calibration_must_preserve_order_and_the_requested_zero() {
    let policy = ViewportPolicy::new(4096, 32);
    for series in [
        Series1D {
            x_origin: 1e300,
            ..track(2)
        },
        Series1D {
            scale_to_si: f64::MAX,
            ..track(2)
        },
        Series1D {
            y_offset_si: 1.0,
            ..track(2)
        },
        Series1D {
            x_stride: f64::NAN,
            ..track(2)
        },
        Series1D {
            data: SeriesData::Samples(Box::new([f32::MIN_POSITIVE])),
            scale_to_si: f64::MIN_POSITIVE,
            ..track(1)
        },
        Series1D {
            range: [0.5, 2.0],
            ..track(2)
        },
        Series1D {
            exact_zero: false,
            y_offset_si: 1e200,
            ..track(2)
        },
        track(0),
    ] {
        assert_eq!(admit(series, &policy).unwrap_err(), SceneError::Domain);
    }
}

proptest! {
    #[test]
    fn envelope_bins_are_ordered_and_finite(bits in any::<[u32; 2]>()) {
        let [a, b] = bits.map(f32::from_bits);
        let mut series = track(0);
        series.style = SeriesStyle::Envelope;
        series.data = SeriesData::Envelope(Box::new([[a, b]]));
        let valid = 0.0 <= a && a <= b && b <= 2.0;
        prop_assert_eq!(admit(series, &ViewportPolicy::new(2048, 1)).is_ok(), valid);
    }

    #[test]
    fn exact_tick_comparison_and_tail_intersection(
        n in 1..=u64::MAX, d in 1..=u64::MAX,
        a in 0..48001u32, b in 0..48001u32,
    ) {
        let left = TimeBase { tick_num: n, tick_den: d, ..audio(a) };
        let right = TimeBase { tick_num: n, tick_den: d, ..audio(b) };
        let end = 72_000 - i64::from(a.max(b));
        prop_assert!(left.same_tick_period(right));
        prop_assert_eq!(left.common_finalized_interval(right), (end > 24_000).then_some([24_000,end]));
    }
}
