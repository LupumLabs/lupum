//! Signed PCM16 measurements through host admission and settlement.
#![cfg(feature = "audio")]

mod support;

use maximum::audio::{AudioError, HAAR_BANDS, Haar4, MAX_SAMPLES, analyze_pcm16};
use proptest::prelude::*;
use serde_json::{Value, json};
use support::rollout;

#[test]
fn exact_band_peaks_and_silence_use_only_complete_frames() {
    let mut audio = rollout::<Haar4>(());
    for (samples, peak) in [
        ([0; 4], None),
        ([1; 4], Some(0)),
        ([1, 1, -1, -1], Some(1)),
        ([1, -1, -1, 1], Some(2)),
        ([1, -1, 1, -1], Some(3)),
    ] {
        let args = json!({"samples":samples}).to_string();
        let receipt = audio.prepare(&args).unwrap().commit().unwrap();
        let report: Value = serde_json::from_str(receipt.json()).unwrap();
        assert!(report.get("samples").is_none());
        let mut expected = [0.0; 4];
        if let Some(index) = peak {
            expected[index] = 1.0;
        }
        let bands = [
            "low_fraction",
            "low_mid_fraction",
            "high_mid_fraction",
            "high_fraction",
        ];
        assert_eq!(bands.map(|key| report[key].as_f64().unwrap()), expected);
    }
}

#[test]
fn the_largest_negative_frame_buffer_is_exact_and_bounded() {
    let mut audio = rollout::<Haar4>(());
    let samples = vec![i16::MIN; MAX_SAMPLES];
    let input = json!({"samples":samples}).to_string();
    let receipt = audio.prepare(&input).unwrap().commit().unwrap();
    let summary: Value = serde_json::from_str(receipt.json()).unwrap();
    assert_eq!(summary["time_energy"], MAX_SAMPLES as f64);
    assert_eq!(summary["low_fraction"], 1.0);
    assert_eq!(summary["parseval_defect"], 0.0);
    assert_eq!(summary["max_reconstruction_error"], 0.0);
    assert_eq!(
        analyze_pcm16(&vec![0; MAX_SAMPLES + HAAR_BANDS]),
        Err(AudioError::Length)
    );
}

#[test]
fn malformed_or_abandoned_buffers_preserve_the_last_measurement() {
    let mut audio = rollout::<Haar4>(());
    let revision = audio
        .prepare(r#"{"samples":[1,1,1,1]}"#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    let prior = audio.receipt().unwrap().json().to_owned();
    for input in [
        json!({"samples":[]}),
        json!({"samples":[1,2,3]}),
        json!({"samples":[0,1,2,3,4]}),
        json!({"samples":[0,0,0,-32769]}),
        json!({"samples":[32768,0,0,0]}),
        json!({"samples":[0,0,0,1.5]}),
        json!({"samples":vec![0;MAX_SAMPLES+4]}),
        json!({"samples":vec![0;30000]}),
        json!({"samples":[0,0,0,0],"device":"input"}),
        json!([[1, 2, 3, 4]]),
    ] {
        assert!(audio.prepare(&input.to_string()).is_err());
    }
    drop(audio.prepare(r#"{"samples":[1,-1,1,-1]}"#).unwrap());
    assert_eq!(audio.receipt().unwrap().revision(), &revision);
    assert_eq!(audio.receipt().unwrap().json(), prior);
}

proptest! {
    #[test]
    fn every_pcm16_frame_conserves_integer_energy_and_reconstructs_exactly(
        frames in prop::collection::vec(any::<[i16; HAAR_BANDS]>(), 1..=128)
    ) {
        let samples = frames.as_flattened();
        let profile = analyze_pcm16(samples).unwrap();
        let sum: i64 = samples.iter().map(|&s| i64::from(s).pow(2)).sum();
        let expected = sum as f64 / (32768.0 * 32768.0);
        prop_assert_eq!(profile.time_energy, expected);
        prop_assert_eq!(profile.haar_energy, expected);
        prop_assert_eq!(profile.max_reconstruction_error, 0.0);
        prop_assert_eq!(profile.parseval_defect, 0.0);
        let fractions = [profile.low_fraction, profile.low_mid_fraction,
            profile.high_mid_fraction, profile.high_fraction];
        prop_assert!(fractions.iter().all(|x| (0.0..=1.0).contains(x)));
        let expected_fraction = if sum == 0 { 0.0 } else { 1.0 };
        prop_assert!((fractions.iter().sum::<f64>() - expected_fraction).abs() <= 2.0 * f64::EPSILON);
    }
}
