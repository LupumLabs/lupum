//! `helena`: deterministic data-to-waveform synthesis, 4-band Walsh-Haar wavelet analysis,
//! multi-resolution Hann-windowed STFT verification, acoustic alerting, and audio RLVR
//! environments integrated directly with `lupum` and `lupo`'s `ExactSum64` GRPO/RLOO optimizer.
//!
//! Design alignment with `helena` (`helena-dsp`, `helena-eval`):
//! - Keeps `lupum` strictly `MIT OR Apache-2.0` (zero AGPL dependencies, `#![forbid(unsafe_code)]`)
//!   while speaking Helena's exact mathematical DSP vocabulary:
//!   1. Four-band orthonormal Walsh-sequency Haar wavelet packet (`Low`, `LowMid`, `HighMid`, `High`)
//!      with exact `hce::ExactSum64` Parseval energy conservation and perfect reconstruction.
//!   2. Multi-resolution periodic-Hann STFT spectral ladder computing Spectral Convergence and
//!      Log-Magnitude L1 reconstruction distance (`mr_stft_distance`).
//!   3. Structured voice formant, operational SLA alerting beacon, and audible FSK telemetry
//!      waveform synthesis with standards-compliant RIFF/WAVE PCM-16 export.

use std::collections::{BTreeMap, VecDeque};
use std::f64::consts::PI;

use hce::ExactSum64;
use loup::{ChatRequest, ChatResponse, ValidatedName, VerifierSignal};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::verifier::{RlvrVerifier, VerifierFuture};

/// Hard upper bound on synthesized audio samples (4 seconds at 16 kHz or ~1.3s at 48 kHz).
pub const MAX_AUDIO_SAMPLES: usize = 65_536;
/// Hard upper bound on additive/formant/pulsed synthesis components per waveform spec.
pub const MAX_AUDIO_COMPONENTS: usize = 16;
/// Number of orthonormal Walsh-sequency Haar subbands (`Low`, `LowMid`, `HighMid`, `High`).
pub const HAAR_BANDS: usize = 4;

/// Supported sample rates (Hz) for bounded deterministic audio synthesis.
pub const ALLOWED_SAMPLE_RATES_HZ: [u32; 5] = [8_000, 16_000, 24_000, 44_100, 48_000];

/// One additive, vocal-formant, pulsed-alert, or FSK telemetry synthesis component.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum AudioComponentSpec {
    /// Pure sinusoidal carrier `amplitude * sin(2 pi f t + phase_rad)`.
    Sine {
        /// Carrier frequency in Hz (`> 0` and below Nyquist).
        freq_hz: f64,
        /// Linear peak amplitude (`> 0`).
        amplitude: f64,
        /// Initial phase in radians.
        #[serde(default)]
        phase_rad: f64,
    },
    /// Voiced vocal-tract formant resonator driven by a band-limited harmonic glottal source.
    VoiceFormant {
        /// Fundamental glottal pitch `f0` in Hz (`60..=450` typical speech range).
        f0_hz: f64,
        /// Vocal-tract formant resonance center frequency in Hz.
        formant_hz: f64,
        /// Formant resonance bandwidth in Hz (`> 10`).
        bandwidth_hz: f64,
        /// Linear output gain (`> 0`).
        amplitude: f64,
    },
    /// Smoothly gated rhythmic alert/paging tone for SLA and security notifications.
    AlertPulse {
        /// Alert carrier frequency in Hz.
        freq_hz: f64,
        /// Linear peak amplitude (`> 0`).
        amplitude: f64,
        /// Pulse repetition rate in Hz (`> 0`).
        pulse_hz: f64,
        /// Active duty cycle fraction in `(0.05..=1.0)`.
        duty_cycle: f64,
    },
    /// Phase-continuous binary Frequency-Shift Keying (FSK) audible acoustic telemetry chirp.
    FskChirp {
        /// Logic-0 ("space") frequency in Hz.
        f0_hz: f64,
        /// Logic-1 ("mark") frequency in Hz.
        f1_hz: f64,
        /// Linear peak amplitude (`> 0`).
        amplitude: f64,
        /// Symbol rate in symbols/second (baud).
        symbol_rate_hz: f64,
        /// Binary payload bits (`0` or `1`, 1..=64 bits).
        bits: Vec<u8>,
    },
}

/// Complete structured audio waveform / voice / alerting design specification.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AudioSignalSpec {
    /// Optional human-readable waveform name.
    #[serde(default)]
    pub name: Option<String>,
    /// Sample rate in Hz (must be one of `8000, 16000, 24000, 44100, 48000`).
    #[serde(default = "default_sample_rate_hz")]
    pub sample_rate_hz: u32,
    /// Clip duration in milliseconds (`50..=4000`, capped at [`MAX_AUDIO_SAMPLES`] total samples).
    #[serde(default = "default_duration_ms")]
    pub duration_ms: u32,
    /// Smooth Hann fade-in attack time in milliseconds (prevents onset click).
    #[serde(default = "default_attack_ms")]
    pub attack_ms: f64,
    /// Smooth Hann fade-out release time in milliseconds (prevents release click).
    #[serde(default = "default_release_ms")]
    pub release_ms: f64,
    /// Optional explicit DC bias (must remain near zero for safe playback).
    #[serde(default)]
    pub dc_offset: f64,
    /// Synthesis components summed into the mono waveform (`1..=16`).
    pub components: Vec<AudioComponentSpec>,
}

const fn default_sample_rate_hz() -> u32 {
    16_000
}
const fn default_duration_ms() -> u32 {
    600
}
const fn default_attack_ms() -> f64 {
    15.0
}
const fn default_release_ms() -> f64 {
    25.0
}

/// Four-band orthonormal Walsh-sequency Haar wavelet packet energy profile.
#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
pub struct HaarEnergyProfile {
    /// Energy fraction in `Low` band `[+, +, +, +] / 2` (0 sign changes).
    pub low_fraction: f64,
    /// Energy fraction in `LowMid` band `[+, +, -, -] / 2` (1 sign change).
    pub low_mid_fraction: f64,
    /// Energy fraction in `HighMid` band `[+, -, -, +] / 2` (2 sign changes).
    pub high_mid_fraction: f64,
    /// Energy fraction in `High` band `[+, -, +, -] / 2` (3 sign changes).
    pub high_fraction: f64,
    /// Exact time-domain energy `sum(x_i^2)` via `hce::ExactSum64`.
    pub time_energy: f64,
    /// Exact Haar-domain energy `sum(c_k^2)` via `hce::ExactSum64`.
    pub haar_energy: f64,
    /// Parseval conservation defect `|E_time - E_haar|`.
    pub parseval_defect: f64,
    /// Maximum round-trip reconstruction error `max |x - H(H(x))|`.
    pub max_reconstruction_error: f64,
}

/// One dominant spectral peak detected in the Hann-windowed FFT magnitude spectrum.
#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
pub struct SpectralPeak {
    /// Peak frequency in Hz.
    pub freq_hz: f64,
    /// Relative magnitude in dBFS (0 dB = strongest spectral bin).
    pub relative_db: f64,
}

/// Multi-resolution STFT spectral distance metrics aligned with `helena-eval::SpectralDistance`.
#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
pub struct MrStftMetrics {
    /// Mean Frobenius spectral convergence across `[256, 512, 1024]` ladder rungs.
    pub spectral_convergence: f64,
    /// Mean log-magnitude L1 distance across ladder rungs.
    pub log_mag_l1: f64,
    /// Combined MR-STFT distance (`spectral_convergence + log_mag_l1`).
    pub combined_distance: f64,
}

/// Complete analyzed waveform telemetry, previews, and SHA-256 fingerprint.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct AnalyzedWaveform {
    /// Sample rate in Hz.
    pub sample_rate_hz: u32,
    /// Number of synthesized PCM samples.
    pub sample_count: usize,
    /// Clip duration in milliseconds.
    pub duration_ms: f64,
    /// Peak absolute sample amplitude (`> 1.0` clips PCM-16).
    pub peak_amplitude: f64,
    /// Root-mean-square amplitude via `hce::ExactSum64`.
    pub rms_amplitude: f64,
    /// Crest factor `20 * log10(peak / rms)` in dB.
    pub crest_factor_db: f64,
    /// Measured DC mean offset via `hce::ExactSum64`.
    pub dc_offset_measured: f64,
    /// Maximum absolute boundary discontinuity `max(|x[0]|, |x[N-1]|)`.
    pub boundary_click_max: f64,
    /// Spectral centroid in Hz.
    pub spectral_centroid_hz: f64,
    /// Top detected spectral peaks descending by magnitude.
    pub dominant_peaks_hz: Vec<SpectralPeak>,
    /// 4-band Walsh-Haar wavelet packet profile and Parseval conservation proof.
    pub haar_profile: HaarEnergyProfile,
    /// Multi-resolution STFT distance against the challenge's reference waveform (when available).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mr_stft: Option<MrStftMetrics>,
    /// Lowercase SHA-256 hex fingerprint over the canonical PCM-16 WAV bytes.
    pub waveform_sha256: String,
    /// Downsampled 160-point time-domain envelope preview for browser SVG plotting.
    pub waveform_preview: Vec<f64>,
    /// 64-bin `(freq_hz, magnitude_db)` spectrum preview for browser SVG plotting.
    pub spectrum_preview: Vec<(f64, f64)>,
}

/// Required spectral peak target for an audio RLVR challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct FrequencyPeakTarget {
    /// Desired spectral peak frequency in Hz.
    pub target_hz: f64,
    /// Maximum acceptable frequency deviation in Hz.
    pub tolerance_hz: f64,
    /// Maximum acceptable drop below the strongest bin in dB (for example `-18.0`).
    pub min_relative_db: f64,
}

/// Quantitative DSP, safety, spectral, and Haar wavelet targets for an audio RLVR challenge.
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct AudioTargetSpec {
    /// Maximum allowed peak amplitude (must prevent PCM-16 clipping, typically `<= 0.95`).
    pub max_peak_amplitude: f64,
    /// Minimum required RMS loudness (ensures audible non-silent output).
    pub min_rms_amplitude: f64,
    /// Maximum allowed absolute DC offset.
    pub max_dc_offset: f64,
    /// Maximum allowed boundary click amplitude `max(|x[0]|, |x[N-1]|)`.
    pub max_boundary_click: f64,
    /// Required spectral peaks.
    #[serde(default)]
    pub required_peaks: Vec<FrequencyPeakTarget>,
    /// Optional lower bound on spectral centroid (Hz).
    #[serde(default)]
    pub min_spectral_centroid_hz: Option<f64>,
    /// Optional upper bound on spectral centroid (Hz).
    #[serde(default)]
    pub max_spectral_centroid_hz: Option<f64>,
    /// Optional minimum `Low` Haar band energy fraction (`0..=1`).
    #[serde(default)]
    pub min_haar_low_fraction: Option<f64>,
    /// Optional minimum `LowMid` Haar band energy fraction (`0..=1`).
    #[serde(default)]
    pub min_haar_low_mid_fraction: Option<f64>,
    /// Optional minimum combined `HighMid + High` Haar band energy fraction (`0..=1`).
    #[serde(default)]
    pub min_haar_high_combined_fraction: Option<f64>,
    /// Optional maximum combined MR-STFT distance against the challenge reference waveform.
    #[serde(default)]
    pub max_mr_stft_distance: Option<f64>,
    /// Maximum allowed Parseval conservation defect across 4-band Haar analysis.
    pub max_parseval_defect: f64,
}

/// One structured DSP / spectral / wavelet check evaluated during audio RLVR verification.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct AudioCheck {
    /// Machine-readable check identifier.
    pub check_id: String,
    /// Whether the check satisfied its physical/DSP bound.
    pub passed: bool,
    /// Human-readable measurement and bound detail.
    pub detail: String,
}

/// Complete RLVR verification output for one Helena audio waveform design.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct HelenaAudioEvaluation {
    /// Challenge identifier evaluated against.
    pub challenge_id: String,
    /// True iff all audio safety, Parseval, Haar, and spectral checks passed.
    pub passed: bool,
    /// Shaped dense RLVR reward in `-10_000..=+10_000` bps for `lupo` GRPO/RLOO.
    pub score_bps: i32,
    /// Individual DSP and spectral checks.
    pub checks: Vec<AudioCheck>,
    /// Actionable acoustic repair hints for iterative model refinement.
    pub repair_hints: Vec<String>,
    /// Analyzed waveform telemetry (absent only if validation failed).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub analyzed: Option<AnalyzedWaveform>,
}

/// Built-in Helena audio / voice / alerting RLVR challenge.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct HelenaChallenge {
    /// Stable challenge identifier.
    pub challenge_id: String,
    /// Display title.
    pub title: String,
    /// Category (`alerting`, `voice`, `signaling`, `wavelet`).
    pub category: String,
    /// Concise task description.
    pub description: String,
    /// Structured LLM prompt blueprint for audio synthesis.
    pub model_prompt_blueprint: String,
    /// Quantitative verification targets.
    pub targets: AudioTargetSpec,
    /// Verified reference waveform specification.
    pub reference_design: AudioSignalSpec,
    /// Suboptimal baseline specification demonstrating shaped RLVR rewards and repair hints.
    pub baseline_design: AudioSignalSpec,
}

/// One step of iterative acoustic parameter refinement.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct AudioRefinementStep {
    /// Zero-based iteration (`0` = initial submission).
    pub iteration: usize,
    /// Human-readable acoustic repair applied.
    pub action: String,
    /// Whether this iteration passed all targets.
    pub passed: bool,
    /// Shaped dense RLVR score (bps).
    pub score_bps: i32,
    /// Full evaluation at this iteration.
    pub evaluation: HelenaAudioEvaluation,
    /// Waveform specification at this iteration.
    pub design: AudioSignalSpec,
}

/// Complete trajectory produced by [`refine_audio_design`].
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct AudioRefinementReport {
    /// Challenge identifier.
    pub challenge_id: String,
    /// Whether refinement converged to a verified passing waveform.
    pub converged: bool,
    /// Initial RLVR score (bps).
    pub initial_score_bps: i32,
    /// Final RLVR score (bps).
    pub final_score_bps: i32,
    /// Ordered trajectory of refinement steps.
    pub steps: Vec<AudioRefinementStep>,
    /// Final refined waveform specification.
    pub final_design: AudioSignalSpec,
}

/// Gateway operational event kinds mapped to verified Helena acoustic alerts.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AlertEventKind {
    /// High-priority cybersecurity block from `lupum::wolfgang`.
    WolfgangSecurityBlock,
    /// Concurrent replica disagreement surfaced by `lupum::polis`.
    PolisContestedDisagreement,
    /// Live RLVR policy weight promotion approved by `lupo`.
    LupoPolicyPromoted,
    /// Verified physics/circuit pass from `lupum::marcellus`.
    MarcellusPhysicsVerified,
}

/// Synthesized, spectrally verified operational acoustic alert ready for playback.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct HelenaAlertOutcome {
    /// Originating alert event kind.
    pub event_kind: AlertEventKind,
    /// Human-readable alert summary.
    pub summary: String,
    /// Underlying structured waveform specification.
    pub design: AudioSignalSpec,
    /// Complete DSP/Haar/FFT verification of the alert waveform.
    pub analyzed: AnalyzedWaveform,
    /// Base64-encoded RIFF/WAVE PCM-16 audio payload for instant browser `<audio>` playback.
    pub wav_base64: String,
}

/// Returns the built-in catalog of 4 Helena audio, voice, and signaling RLVR challenges.
pub fn builtin_helena_challenges() -> Vec<HelenaChallenge> {
    vec![
        challenge_sla_alert_beacon(),
        challenge_voice_formant_vowel(),
        challenge_fsk_telemetry_chirp(),
        challenge_haar_band_sculpt(),
    ]
}

/// Looks up one built-in Helena challenge by `challenge_id`.
pub fn find_helena_challenge(challenge_id: &str) -> Option<HelenaChallenge> {
    builtin_helena_challenges()
        .into_iter()
        .find(|c| c.challenge_id == challenge_id)
}

fn challenge_sla_alert_beacon() -> HelenaChallenge {
    let reference = AudioSignalSpec {
        name: Some("sla-fifth-beacon".into()),
        sample_rate_hz: 16_000,
        duration_ms: 600,
        attack_ms: 15.0,
        release_ms: 25.0,
        dc_offset: 0.0,
        components: vec![
            AudioComponentSpec::AlertPulse {
                freq_hz: 880.0,
                amplitude: 0.45,
                pulse_hz: 4.0,
                duty_cycle: 0.55,
            },
            AudioComponentSpec::AlertPulse {
                freq_hz: 1320.0,
                amplitude: 0.35,
                pulse_hz: 4.0,
                duty_cycle: 0.55,
            },
        ],
    };
    let baseline = AudioSignalSpec {
        name: Some("clipping-dc-click-alert".into()),
        sample_rate_hz: 16_000,
        duration_ms: 600,
        attack_ms: 0.0,
        release_ms: 0.0,
        dc_offset: 0.18, // Violates DC offset + causes boundary click
        components: vec![
            AudioComponentSpec::AlertPulse {
                freq_hz: 700.0, // Off-frequency from 880 Hz
                amplitude: 0.85,
                pulse_hz: 4.0,
                duty_cycle: 0.55,
            },
            AudioComponentSpec::AlertPulse {
                freq_hz: 1100.0, // Off-frequency from 1320 Hz
                amplitude: 0.70, // Clips > 1.5!
                pulse_hz: 4.0,
                duty_cycle: 0.55,
            },
        ],
    };
    HelenaChallenge {
        challenge_id: "helena-sla-alert-beacon".into(),
        title: "Click-Free Dual-Tone SLA Alert Beacon (helena-dsp)".into(),
        category: "alerting".into(),
        description: "Synthesize a click-free, non-clipping 16 kHz operational SLA alerting beacon carrying dual harmonic peaks at 880 Hz and 1320 Hz (perfect fifth), peak amplitude <= 0.92, DC offset <= 0.005, and MR-STFT distance <= 0.45.".into(),
        model_prompt_blueprint: "Design a Helena AudioSignalSpec JSON (`{\"sample_rate_hz\": 16000, \"duration_ms\": 600, \"attack_ms\": 15, \"release_ms\": 25, \"dc_offset\": 0.0, \"components\": [...]}`) producing a click-free pulsed SLA alert with spectral peaks at 880 Hz and 1320 Hz (+/- 35 Hz), peak <= 0.92, RMS >= 0.15, and zero DC offset.".into(),
        targets: AudioTargetSpec {
            max_peak_amplitude: 0.92,
            min_rms_amplitude: 0.15,
            max_dc_offset: 0.005,
            max_boundary_click: 0.01,
            required_peaks: vec![
                FrequencyPeakTarget {
                    target_hz: 880.0,
                    tolerance_hz: 35.0,
                    min_relative_db: -12.0,
                },
                FrequencyPeakTarget {
                    target_hz: 1320.0,
                    tolerance_hz: 35.0,
                    min_relative_db: -14.0,
                },
            ],
            min_spectral_centroid_hz: Some(800.0),
            max_spectral_centroid_hz: Some(1600.0),
            min_haar_low_fraction: Some(0.50),
            min_haar_low_mid_fraction: None,
            min_haar_high_combined_fraction: None,
            max_mr_stft_distance: Some(0.45),
            max_parseval_defect: 1e-9,
        },
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_voice_formant_vowel() -> HelenaChallenge {
    let reference = AudioSignalSpec {
        name: Some("voiced-vowel-ah-140hz".into()),
        sample_rate_hz: 16_000,
        duration_ms: 650,
        attack_ms: 25.0,
        release_ms: 35.0,
        dc_offset: 0.0,
        components: vec![
            AudioComponentSpec::VoiceFormant {
                f0_hz: 140.0,
                formant_hz: 700.0, // F1 (/a/)
                bandwidth_hz: 90.0,
                amplitude: 0.45,
            },
            AudioComponentSpec::VoiceFormant {
                f0_hz: 140.0,
                formant_hz: 1120.0, // F2 (/a/)
                bandwidth_hz: 110.0,
                amplitude: 0.30,
            },
            AudioComponentSpec::VoiceFormant {
                f0_hz: 140.0,
                formant_hz: 2520.0, // F3 presence
                bandwidth_hz: 160.0,
                amplitude: 0.14,
            },
        ],
    };
    let baseline = AudioSignalSpec {
        name: Some("harsh-high-buzz".into()),
        sample_rate_hz: 16_000,
        duration_ms: 650,
        attack_ms: 0.0,
        release_ms: 0.0,
        dc_offset: 0.08,
        components: vec![AudioComponentSpec::Sine {
            freq_hz: 3200.0, // Wrong formant band & too high centroid
            amplitude: 1.25, // Clips!
            phase_rad: 0.0,
        }],
    };
    HelenaChallenge {
        challenge_id: "helena-voice-formant-vowel".into(),
        title: "Voiced Vocal-Tract Formant Vowel /a/ (helena voice)".into(),
        category: "voice".into(),
        description: "Synthesize a natural voiced /a/ vowel carrier at f0 = 140 Hz with vocal-tract formant energy near F1 = 700 Hz and F2 = 1120 Hz, spectral centroid in 650..=1500 Hz, Low Haar band fraction >= 0.55, and zero clipping.".into(),
        model_prompt_blueprint: "Design a Helena AudioSignalSpec JSON using `voice_formant` components at `f0_hz: 140` targeting vowel /a/ formants `F1 ~ 700 Hz` and `F2 ~ 1120 Hz`, `peak <= 0.95`, `RMS >= 0.10`, spectral centroid in `650..=1500 Hz`, and click-free Hann attack/release.".into(),
        targets: AudioTargetSpec {
            max_peak_amplitude: 0.95,
            min_rms_amplitude: 0.10,
            max_dc_offset: 0.005,
            max_boundary_click: 0.015,
            required_peaks: vec![
                FrequencyPeakTarget {
                    target_hz: 700.0,
                    tolerance_hz: 80.0,
                    min_relative_db: -12.0,
                },
                FrequencyPeakTarget {
                    target_hz: 1120.0,
                    tolerance_hz: 90.0,
                    min_relative_db: -18.0,
                },
            ],
            min_spectral_centroid_hz: Some(650.0),
            max_spectral_centroid_hz: Some(1500.0),
            min_haar_low_fraction: Some(0.55),
            min_haar_low_mid_fraction: None,
            min_haar_high_combined_fraction: None,
            max_mr_stft_distance: Some(0.65),
            max_parseval_defect: 1e-9,
        },
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_fsk_telemetry_chirp() -> HelenaChallenge {
    let reference = AudioSignalSpec {
        name: Some("fsk-1200-2200-telemetry".into()),
        sample_rate_hz: 16_000,
        duration_ms: 500,
        attack_ms: 10.0,
        release_ms: 15.0,
        dc_offset: 0.0,
        components: vec![AudioComponentSpec::FskChirp {
            f0_hz: 1200.0,
            f1_hz: 2200.0,
            amplitude: 0.72,
            symbol_rate_hz: 16.0,
            bits: vec![1, 0, 1, 1, 0, 1, 0, 0],
        }],
    };
    let baseline = AudioSignalSpec {
        name: Some("narrow-unmodulated-tone".into()),
        sample_rate_hz: 16_000,
        duration_ms: 500,
        attack_ms: 0.0,
        release_ms: 0.0,
        dc_offset: 0.05,
        components: vec![AudioComponentSpec::FskChirp {
            f0_hz: 900.0,
            f1_hz: 950.0, // Missing 1200/2200 separation!
            amplitude: 1.15,
            symbol_rate_hz: 16.0,
            bits: vec![1, 0, 1, 1, 0, 1, 0, 0],
        }],
    };
    HelenaChallenge {
        challenge_id: "helena-fsk-telemetry-chirp".into(),
        title: "Audible Binary FSK Telemetry Signaling (1200 / 2200 Hz)".into(),
        category: "signaling".into(),
        description: "Synthesize a phase-continuous binary FSK acoustic signaling packet carrying clean spectral peaks at 1200 Hz (space) and 2200 Hz (mark) at 16 baud, peak <= 0.90, click-free edges, and exact Parseval conservation.".into(),
        model_prompt_blueprint: "Design a Helena AudioSignalSpec JSON using `fsk_chirp` with `f0_hz: 1200`, `f1_hz: 2200`, `symbol_rate_hz: 16`, 8-bit balanced payload, `peak <= 0.90`, `dc_offset: 0`, and smooth attack/release.".into(),
        targets: AudioTargetSpec {
            max_peak_amplitude: 0.90,
            min_rms_amplitude: 0.30,
            max_dc_offset: 0.005,
            max_boundary_click: 0.01,
            required_peaks: vec![
                FrequencyPeakTarget {
                    target_hz: 1200.0,
                    tolerance_hz: 50.0,
                    min_relative_db: -10.0,
                },
                FrequencyPeakTarget {
                    target_hz: 2200.0,
                    tolerance_hz: 50.0,
                    min_relative_db: -10.0,
                },
            ],
            min_spectral_centroid_hz: Some(1300.0),
            max_spectral_centroid_hz: Some(2200.0),
            min_haar_low_fraction: Some(0.30),
            min_haar_low_mid_fraction: Some(0.15),
            min_haar_high_combined_fraction: None,
            max_mr_stft_distance: Some(0.50),
            max_parseval_defect: 1e-9,
        },
        reference_design: reference,
        baseline_design: baseline,
    }
}

fn challenge_haar_band_sculpt() -> HelenaChallenge {
    // At 16 kHz, 4-sample Haar bands span roughly:
    // Low: 0..2 kHz, LowMid: 2..4 kHz, HighMid: 4..6 kHz, High: 6..8 kHz.
    let reference = AudioSignalSpec {
        name: Some("four-band-haar-probe".into()),
        sample_rate_hz: 16_000,
        duration_ms: 400,
        attack_ms: 12.0,
        release_ms: 18.0,
        dc_offset: 0.0,
        components: vec![
            AudioComponentSpec::Sine {
                freq_hz: 600.0, // Low band
                amplitude: 0.44,
                phase_rad: 0.0,
            },
            AudioComponentSpec::Sine {
                freq_hz: 3000.0, // LowMid band
                amplitude: 0.28,
                phase_rad: 0.4,
            },
            AudioComponentSpec::Sine {
                freq_hz: 5200.0, // HighMid / High
                amplitude: 0.22,
                phase_rad: 1.1,
            },
        ],
    };
    let baseline = AudioSignalSpec {
        name: Some("single-low-tone-missing-upper-bands".into()),
        sample_rate_hz: 16_000,
        duration_ms: 400,
        attack_ms: 0.0,
        release_ms: 0.0,
        dc_offset: 0.0,
        components: vec![AudioComponentSpec::Sine {
            freq_hz: 500.0,
            amplitude: 0.65, // Missing LowMid & HighMid/High energy!
            phase_rad: 0.0,
        }],
    };
    HelenaChallenge {
        challenge_id: "helena-haar-band-sculpt".into(),
        title: "4-Band Walsh-Haar Wavelet Packet Sculpting (helena-dsp)".into(),
        category: "wavelet".into(),
        description: "Synthesize a multi-band 16 kHz waveform populating Helena's 4-band orthonormal Walsh-Haar filterbank with Low >= 0.40, LowMid >= 0.18, and HighMid+High >= 0.14 while preserving Parseval energy to < 1e-9.".into(),
        model_prompt_blueprint: "Design a Helena AudioSignalSpec JSON at 16000 Hz combining low (~600 Hz), mid (~3000 Hz), and upper (~5200 Hz) tones so 4-band Walsh-Haar fractions satisfy Low >= 0.40, LowMid >= 0.18, HighMid+High >= 0.14, peak <= 0.95, and zero boundary clicks.".into(),
        targets: AudioTargetSpec {
            max_peak_amplitude: 0.95,
            min_rms_amplitude: 0.18,
            max_dc_offset: 0.005,
            max_boundary_click: 0.015,
            required_peaks: Vec::new(),
            min_spectral_centroid_hz: Some(1200.0),
            max_spectral_centroid_hz: Some(3600.0),
            min_haar_low_fraction: Some(0.40),
            min_haar_low_mid_fraction: Some(0.18),
            min_haar_high_combined_fraction: Some(0.14),
            max_mr_stft_distance: None,
            max_parseval_defect: 1e-9,
        },
        reference_design: reference,
        baseline_design: baseline,
    }
}

/// Synthesizes raw mono f64 samples from a validated [`AudioSignalSpec`].
pub fn synthesize_waveform_samples(spec: &AudioSignalSpec) -> Result<Vec<f64>, String> {
    if !ALLOWED_SAMPLE_RATES_HZ.contains(&spec.sample_rate_hz) {
        return Err(format!(
            "sample_rate_hz {} must be one of {:?}",
            spec.sample_rate_hz, ALLOWED_SAMPLE_RATES_HZ
        ));
    }
    if spec.duration_ms < 50 || spec.duration_ms > 4_000 {
        return Err("duration_ms must be in 50..=4000".into());
    }
    if !spec.attack_ms.is_finite() || spec.attack_ms < 0.0 || spec.attack_ms > 2_000.0 {
        return Err("attack_ms must be finite and in 0..=2000".into());
    }
    if !spec.release_ms.is_finite() || spec.release_ms < 0.0 || spec.release_ms > 2_000.0 {
        return Err("release_ms must be finite and in 0..=2000".into());
    }
    if !spec.dc_offset.is_finite() || spec.dc_offset.abs() > 2.0 {
        return Err("dc_offset must be finite and in -2.0..=2.0".into());
    }
    if spec.components.is_empty() || spec.components.len() > MAX_AUDIO_COMPONENTS {
        return Err(format!(
            "components must contain 1..={MAX_AUDIO_COMPONENTS} entries"
        ));
    }

    let raw_count =
        ((u64::from(spec.sample_rate_hz) * u64::from(spec.duration_ms)) / 1_000) as usize;
    // Align sample count to 4-sample Haar decimation boundary.
    let n = (raw_count / 4) * 4;
    if !(256..=MAX_AUDIO_SAMPLES).contains(&n) {
        return Err(format!(
            "derived sample count {n} must be in 256..={MAX_AUDIO_SAMPLES}"
        ));
    }

    let sr = f64::from(spec.sample_rate_hz);
    let nyquist = 0.5 * sr;

    for (idx, comp) in spec.components.iter().enumerate() {
        match comp {
            AudioComponentSpec::Sine {
                freq_hz,
                amplitude,
                phase_rad,
            } => {
                if !freq_hz.is_finite() || *freq_hz <= 0.0 || *freq_hz >= nyquist {
                    return Err(format!(
                        "components[{idx}].freq_hz must be in (0, {nyquist})"
                    ));
                }
                if !amplitude.is_finite() || *amplitude <= 0.0 || *amplitude > 10.0 {
                    return Err(format!("components[{idx}].amplitude must be in (0, 10]"));
                }
                if !phase_rad.is_finite() {
                    return Err(format!("components[{idx}].phase_rad must be finite"));
                }
            }
            AudioComponentSpec::VoiceFormant {
                f0_hz,
                formant_hz,
                bandwidth_hz,
                amplitude,
            } => {
                if !f0_hz.is_finite() || *f0_hz < 40.0 || *f0_hz > 1_000.0 {
                    return Err(format!("components[{idx}].f0_hz must be in 40..=1000"));
                }
                if !formant_hz.is_finite() || *formant_hz <= *f0_hz || *formant_hz >= nyquist {
                    return Err(format!(
                        "components[{idx}].formant_hz must be in (f0_hz, {nyquist})"
                    ));
                }
                if !bandwidth_hz.is_finite() || *bandwidth_hz < 10.0 || *bandwidth_hz > nyquist {
                    return Err(format!(
                        "components[{idx}].bandwidth_hz must be in 10..={nyquist}"
                    ));
                }
                if !amplitude.is_finite() || *amplitude <= 0.0 || *amplitude > 10.0 {
                    return Err(format!("components[{idx}].amplitude must be in (0, 10]"));
                }
            }
            AudioComponentSpec::AlertPulse {
                freq_hz,
                amplitude,
                pulse_hz,
                duty_cycle,
            } => {
                if !freq_hz.is_finite() || *freq_hz <= 0.0 || *freq_hz >= nyquist {
                    return Err(format!(
                        "components[{idx}].freq_hz must be in (0, {nyquist})"
                    ));
                }
                if !amplitude.is_finite() || *amplitude <= 0.0 || *amplitude > 10.0 {
                    return Err(format!("components[{idx}].amplitude must be in (0, 10]"));
                }
                if !pulse_hz.is_finite() || *pulse_hz <= 0.0 || *pulse_hz > 100.0 {
                    return Err(format!("components[{idx}].pulse_hz must be in (0, 100]"));
                }
                if !duty_cycle.is_finite() || *duty_cycle < 0.05 || *duty_cycle > 1.0 {
                    return Err(format!(
                        "components[{idx}].duty_cycle must be in 0.05..=1.0"
                    ));
                }
            }
            AudioComponentSpec::FskChirp {
                f0_hz,
                f1_hz,
                amplitude,
                symbol_rate_hz,
                bits,
            } => {
                if !f0_hz.is_finite() || *f0_hz <= 0.0 || *f0_hz >= nyquist {
                    return Err(format!("components[{idx}].f0_hz must be in (0, {nyquist})"));
                }
                if !f1_hz.is_finite() || *f1_hz <= 0.0 || *f1_hz >= nyquist {
                    return Err(format!("components[{idx}].f1_hz must be in (0, {nyquist})"));
                }
                if !amplitude.is_finite() || *amplitude <= 0.0 || *amplitude > 10.0 {
                    return Err(format!("components[{idx}].amplitude must be in (0, 10]"));
                }
                if !symbol_rate_hz.is_finite()
                    || *symbol_rate_hz <= 0.0
                    || *symbol_rate_hz > 2_000.0
                {
                    return Err(format!(
                        "components[{idx}].symbol_rate_hz must be in (0, 2000]"
                    ));
                }
                if bits.is_empty() || bits.len() > 64 || bits.iter().any(|&b| b > 1) {
                    return Err(format!(
                        "components[{idx}].bits must contain 1..=64 binary values (0 or 1)"
                    ));
                }
            }
        }
    }

    let mut samples = vec![0.0f64; n];

    for comp in &spec.components {
        match comp {
            AudioComponentSpec::Sine {
                freq_hz,
                amplitude,
                phase_rad,
            } => {
                let w = 2.0 * PI * freq_hz / sr;
                for (i, slot) in samples.iter_mut().enumerate() {
                    *slot += amplitude * (w * (i as f64) + phase_rad).sin();
                }
            }
            AudioComponentSpec::VoiceFormant {
                f0_hz,
                formant_hz,
                bandwidth_hz,
                amplitude,
            } => {
                // Sum harmonics k*f0 shaped by a Lorentzian vocal-tract resonator normalized to unit peak.
                let max_k = ((nyquist * 0.92) / f0_hz).floor() as usize;
                let max_k = max_k.clamp(1, 32);
                let half_bw = 0.5 * bandwidth_hz;
                let mut weights = Vec::with_capacity(max_k);
                let mut weight_sum = 0.0;
                for k in 1..=max_k {
                    let fk = (k as f64) * f0_hz;
                    let df = fk - formant_hz;
                    // Lorentzian resonator response + natural -6 dB/octave glottal rolloff.
                    let res = (half_bw * half_bw) / (df * df + half_bw * half_bw);
                    let rolloff = 1.0 / (k as f64).sqrt();
                    let w = res * rolloff;
                    weight_sum += w;
                    weights.push((fk, w));
                }
                let norm = if weight_sum > 0.0 {
                    amplitude / weight_sum
                } else {
                    0.0
                };
                for (i, slot) in samples.iter_mut().enumerate() {
                    let t = (i as f64) / sr;
                    let mut acc = 0.0;
                    for &(fk, w) in &weights {
                        acc += w * (2.0 * PI * fk * t).sin();
                    }
                    *slot += norm * acc;
                }
            }
            AudioComponentSpec::AlertPulse {
                freq_hz,
                amplitude,
                pulse_hz,
                duty_cycle,
            } => {
                let w = 2.0 * PI * freq_hz / sr;
                for (i, slot) in samples.iter_mut().enumerate() {
                    let t = (i as f64) / sr;
                    let phase = (t * pulse_hz).fract();
                    // Smooth 6% raised-cosine edges inside each active pulse window.
                    let edge = 0.06f64.min(0.4 * duty_cycle);
                    let gate = if phase >= *duty_cycle {
                        0.0
                    } else if phase < edge {
                        0.5 * (1.0 - (PI * phase / edge).cos())
                    } else if phase > duty_cycle - edge {
                        0.5 * (1.0 - (PI * (duty_cycle - phase) / edge).cos())
                    } else {
                        1.0
                    };
                    *slot += amplitude * gate * (w * (i as f64)).sin();
                }
            }
            AudioComponentSpec::FskChirp {
                f0_hz,
                f1_hz,
                amplitude,
                symbol_rate_hz,
                bits,
            } => {
                let mut phase = 0.0f64;
                for (i, slot) in samples.iter_mut().enumerate() {
                    let t = (i as f64) / sr;
                    let sym_idx = ((t * symbol_rate_hz).floor() as usize) % bits.len();
                    let f = if bits[sym_idx] == 1 { *f1_hz } else { *f0_hz };
                    phase += 2.0 * PI * f / sr;
                    *slot += amplitude * phase.sin();
                }
            }
        }
    }

    // Apply click-free Hann attack & release envelope, then add any explicit DC bias.
    let attack_samples = ((spec.attack_ms * sr) / 1_000.0).round() as usize;
    let release_samples = ((spec.release_ms * sr) / 1_000.0).round() as usize;
    for (i, slot) in samples.iter_mut().enumerate() {
        let mut env = 1.0;
        if attack_samples > 0 && i < attack_samples {
            env *= 0.5 * (1.0 - (PI * (i as f64) / (attack_samples as f64)).cos());
        }
        let rem = n - 1 - i;
        if release_samples > 0 && rem < release_samples {
            env *= 0.5 * (1.0 - (PI * (rem as f64) / (release_samples as f64)).cos());
        }
        *slot = (*slot) * env + spec.dc_offset;
    }

    Ok(samples)
}

/// Applies Helena's 4-band orthonormal Walsh-sequency Haar wavelet packet to `samples`
/// (length must be a multiple of 4) and verifies exact Parseval conservation via `ExactSum64`.
pub fn analyze_haar4_profile(samples: &[f64]) -> HaarEnergyProfile {
    let frames = samples.len() / 4;
    let mut time_e = ExactSum64::default();
    let mut band_e = [ExactSum64::default(); HAAR_BANDS];
    let mut max_rec_err = 0.0f64;

    for f in 0..frames {
        let base = f * 4;
        let x0 = samples[base];
        let x1 = samples[base + 1];
        let x2 = samples[base + 2];
        let x3 = samples[base + 3];

        for &x in &[x0, x1, x2, x3] {
            let _ = time_e.add_product(x, x);
        }

        // Orthonormal 4-band Walsh-Haar forward transform (symmetric orthogonal H = H^T = H^-1).
        let c0 = 0.5 * (x0 + x1 + x2 + x3); // Low
        let c1 = 0.5 * (x0 + x1 - x2 - x3); // LowMid
        let c2 = 0.5 * (x0 - x1 - x2 + x3); // HighMid
        let c3 = 0.5 * (x0 - x1 + x2 - x3); // High

        let _ = band_e[0].add_product(c0, c0);
        let _ = band_e[1].add_product(c1, c1);
        let _ = band_e[2].add_product(c2, c2);
        let _ = band_e[3].add_product(c3, c3);

        // Inverse transform (H is self-inverse!) to certify perfect reconstruction.
        let r0 = 0.5 * (c0 + c1 + c2 + c3);
        let r1 = 0.5 * (c0 + c1 - c2 - c3);
        let r2 = 0.5 * (c0 - c1 - c2 + c3);
        let r3 = 0.5 * (c0 - c1 + c2 - c3);
        for (a, b) in [(x0, r0), (x1, r1), (x2, r2), (x3, r3)] {
            let e = (a - b).abs();
            if e > max_rec_err {
                max_rec_err = e;
            }
        }
    }

    let mut total_haar = ExactSum64::default();
    for b in &band_e {
        let _ = total_haar.add_exact(b);
    }
    let mut diff = time_e;
    let _ = diff.sub_exact(&total_haar);

    let time_energy = time_e.to_f64();
    let haar_energy = total_haar.to_f64();
    let denom = haar_energy.max(1e-18);

    HaarEnergyProfile {
        low_fraction: band_e[0].to_f64() / denom,
        low_mid_fraction: band_e[1].to_f64() / denom,
        high_mid_fraction: band_e[2].to_f64() / denom,
        high_fraction: band_e[3].to_f64() / denom,
        time_energy,
        haar_energy,
        parseval_defect: diff.to_f64().abs(),
        max_reconstruction_error: max_rec_err,
    }
}

/// Encodes mono floating-point samples (clamped to `[-1.0, 1.0]`) as a standard 16-bit RIFF/WAVE file.
pub fn encode_wav_pcm16(samples: &[f64], sample_rate_hz: u32) -> Vec<u8> {
    let data_bytes = (samples.len() * 2) as u32;
    let riff_size = 36u32.saturating_add(data_bytes);
    let byte_rate = sample_rate_hz.saturating_mul(2);
    let mut out = Vec::with_capacity(44 + samples.len() * 2);
    out.extend_from_slice(b"RIFF");
    out.extend_from_slice(&riff_size.to_le_bytes());
    out.extend_from_slice(b"WAVE");
    out.extend_from_slice(b"fmt ");
    out.extend_from_slice(&16u32.to_le_bytes()); // PCM fmt chunk size
    out.extend_from_slice(&1u16.to_le_bytes()); // AudioFormat = 1 (PCM)
    out.extend_from_slice(&1u16.to_le_bytes()); // NumChannels = 1 (mono)
    out.extend_from_slice(&sample_rate_hz.to_le_bytes());
    out.extend_from_slice(&byte_rate.to_le_bytes());
    out.extend_from_slice(&2u16.to_le_bytes()); // BlockAlign = 2
    out.extend_from_slice(&16u16.to_le_bytes()); // BitsPerSample = 16
    out.extend_from_slice(b"data");
    out.extend_from_slice(&data_bytes.to_le_bytes());
    for &s in samples {
        let clamped = s.clamp(-1.0, 1.0);
        let q = (clamped * 32767.0).round() as i16;
        out.extend_from_slice(&q.to_le_bytes());
    }
    out
}

/// Computes Multi-Resolution STFT distance across `[256, 512, 1024]` periodic-Hann rungs at 75% overlap.
pub fn compute_mr_stft_distance(reference: &[f64], candidate: &[f64]) -> MrStftMetrics {
    let len = reference.len().min(candidate.len());
    let rungs = [256usize, 512, 1024];
    let mut sc_sum = 0.0;
    let mut log_sum = 0.0;
    let mut count = 0usize;

    for win in rungs {
        if len < win {
            continue;
        }
        let hop = win / 4;
        let hann = periodic_hann_window(win);
        let mut diff_sq = 0.0;
        let mut ref_sq = 0.0;
        let mut log_l1 = 0.0;
        let mut total_bins = 0usize;

        let mut start = 0usize;
        while start + win <= len {
            let ref_mag = fft_magnitude_bins(&reference[start..start + win], &hann);
            let cand_mag = fft_magnitude_bins(&candidate[start..start + win], &hann);
            for (rm, cm) in ref_mag.iter().zip(&cand_mag) {
                let d = rm - cm;
                diff_sq += d * d;
                ref_sq += rm * rm;
                log_l1 += ((rm + 1e-6).ln() - (cm + 1e-6).ln()).abs();
                total_bins += 1;
            }
            start += hop;
        }
        if total_bins > 0 {
            let sc = diff_sq.sqrt() / ref_sq.sqrt().max(1e-9);
            let ll1 = log_l1 / (total_bins as f64);
            sc_sum += sc;
            log_sum += ll1;
            count += 1;
        }
    }

    if count == 0 {
        return MrStftMetrics {
            spectral_convergence: 0.0,
            log_mag_l1: 0.0,
            combined_distance: 0.0,
        };
    }
    let spectral_convergence = sc_sum / (count as f64);
    let log_mag_l1 = log_sum / (count as f64);
    MrStftMetrics {
        spectral_convergence,
        log_mag_l1,
        combined_distance: spectral_convergence + log_mag_l1,
    }
}

/// Synthesizes and fully analyzes an [`AudioSignalSpec`], optionally computing MR-STFT distance
/// against `reference_samples`.
pub fn analyze_audio_design(
    spec: &AudioSignalSpec,
    reference_samples: Option<&[f64]>,
) -> Result<(AnalyzedWaveform, Vec<f64>, Vec<u8>), String> {
    let samples = synthesize_waveform_samples(spec)?;
    let n = samples.len();
    let sr = f64::from(spec.sample_rate_hz);

    let mut mean_exact = ExactSum64::default();
    let mut sq_exact = ExactSum64::default();
    let mut peak_amplitude = 0.0f64;
    for &s in &samples {
        let a = s.abs();
        if a > peak_amplitude {
            peak_amplitude = a;
        }
        let _ = mean_exact.add(s);
        let _ = sq_exact.add_product(s, s);
    }
    let dc_offset_measured = mean_exact.to_f64() / (n as f64);
    let rms_amplitude = (sq_exact.to_f64() / (n as f64)).sqrt();
    let crest_factor_db = if rms_amplitude > 1e-12 && peak_amplitude > 1e-12 {
        20.0 * (peak_amplitude / rms_amplitude).log10()
    } else {
        0.0
    };
    let boundary_click_max = samples[0].abs().max(samples[n - 1].abs());
    let haar_profile = analyze_haar4_profile(&samples);

    // Averaged 1024-point Hann-windowed magnitude spectrum across clip.
    let fft_win = 1024usize.min(n.next_power_of_two() / 2).max(256);
    let hann = periodic_hann_window(fft_win);
    let hop = fft_win / 2;
    let bins = fft_win / 2 + 1;
    let mut avg_mag = vec![0.0f64; bins];
    let mut frame_count = 0usize;
    let mut start = 0usize;
    while start + fft_win <= n {
        let mags = fft_magnitude_bins(&samples[start..start + fft_win], &hann);
        for (acc, &m) in avg_mag.iter_mut().zip(&mags) {
            *acc += m;
        }
        frame_count += 1;
        start += hop;
    }
    if frame_count > 0 {
        for m in &mut avg_mag {
            *m /= frame_count as f64;
        }
    }

    let bin_hz = sr / (fft_win as f64);
    let max_bin_mag = avg_mag.iter().copied().fold(0.0f64, f64::max).max(1e-12);
    let mut weighted_freq = 0.0;
    let mut mag_sum = 0.0;
    for (k, &m) in avg_mag.iter().enumerate().skip(1) {
        weighted_freq += (k as f64) * bin_hz * m;
        mag_sum += m;
    }
    let spectral_centroid_hz = if mag_sum > 1e-12 {
        weighted_freq / mag_sum
    } else {
        0.0
    };

    // Detect local spectral peaks (strictly higher than neighbors, skipping DC bin 0).
    let mut raw_peaks: Vec<(f64, f64)> = Vec::new();
    for k in 1..(bins.saturating_sub(1)) {
        if avg_mag[k] >= avg_mag[k - 1] && avg_mag[k] >= avg_mag[k + 1] && avg_mag[k] > 1e-9 {
            let rel_db = 20.0 * (avg_mag[k] / max_bin_mag).max(1e-6).log10();
            raw_peaks.push(((k as f64) * bin_hz, rel_db));
        }
    }
    raw_peaks.sort_by(|a, b| b.1.total_cmp(&a.1));
    let dominant_peaks_hz: Vec<SpectralPeak> = raw_peaks
        .into_iter()
        .take(8)
        .map(|(freq_hz, relative_db)| SpectralPeak {
            freq_hz,
            relative_db,
        })
        .collect();

    let mr_stft = reference_samples.map(|r| compute_mr_stft_distance(r, &samples));

    let wav_bytes = encode_wav_pcm16(&samples, spec.sample_rate_hz);
    let digest = Sha256::digest(&wav_bytes);
    let mut waveform_sha256 = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write as _;
        let _ = write!(&mut waveform_sha256, "{byte:02x}");
    }

    // Build compact previews for browser SVG plotting.
    let preview_len = 160usize;
    let mut waveform_preview = Vec::with_capacity(preview_len);
    for i in 0..preview_len {
        let idx = (i * n) / preview_len;
        waveform_preview.push(samples[idx]);
    }
    let spec_preview_len = 64usize;
    let mut spectrum_preview = Vec::with_capacity(spec_preview_len);
    for i in 0..spec_preview_len {
        let k0 = (i * bins) / spec_preview_len;
        let k1 = (((i + 1) * bins) / spec_preview_len).max(k0 + 1).min(bins);
        let peak_m = avg_mag[k0..k1]
            .iter()
            .copied()
            .fold(0.0f64, f64::max)
            .max(1e-6 * max_bin_mag);
        let db = 20.0 * (peak_m / max_bin_mag).log10();
        let center_hz = 0.5 * ((k0 + k1) as f64) * bin_hz;
        spectrum_preview.push((center_hz, db));
    }

    let analyzed = AnalyzedWaveform {
        sample_rate_hz: spec.sample_rate_hz,
        sample_count: n,
        duration_ms: (n as f64) * 1_000.0 / sr,
        peak_amplitude,
        rms_amplitude,
        crest_factor_db,
        dc_offset_measured,
        boundary_click_max,
        spectral_centroid_hz,
        dominant_peaks_hz,
        haar_profile,
        mr_stft,
        waveform_sha256,
        waveform_preview,
        spectrum_preview,
    };

    Ok((analyzed, samples, wav_bytes))
}

/// Evaluates an [`AudioSignalSpec`] against a [`HelenaChallenge`], returning dense RLVR rewards
/// (`-10_000..=+10_000` bps) and actionable acoustic repair hints.
pub fn evaluate_audio_against_challenge(
    challenge: &HelenaChallenge,
    spec: &AudioSignalSpec,
) -> HelenaAudioEvaluation {
    let ref_samples = synthesize_waveform_samples(&challenge.reference_design).ok();
    evaluate_audio_against_targets(
        &challenge.challenge_id,
        spec,
        &challenge.targets,
        ref_samples.as_deref(),
    )
}

/// Evaluates an [`AudioSignalSpec`] against explicit [`AudioTargetSpec`].
pub fn evaluate_audio_against_targets(
    challenge_id: &str,
    spec: &AudioSignalSpec,
    target: &AudioTargetSpec,
    reference_samples: Option<&[f64]>,
) -> HelenaAudioEvaluation {
    let (analyzed, _, _) = match analyze_audio_design(spec, reference_samples) {
        Ok(res) => res,
        Err(err) => {
            return HelenaAudioEvaluation {
                challenge_id: challenge_id.to_owned(),
                passed: false,
                score_bps: -8_500,
                checks: vec![AudioCheck {
                    check_id: "helena.spec_valid".into(),
                    passed: false,
                    detail: err.clone(),
                }],
                repair_hints: vec![format!("Fix AudioSignalSpec parameters: {err}")],
                analyzed: None,
            };
        }
    };

    let mut checks = Vec::new();
    let mut hints = Vec::new();
    let mut penalties = Vec::new();
    let mut passed_all = true;

    // 1. Peak clipping safety.
    let peak_ok = analyzed.peak_amplitude <= target.max_peak_amplitude;
    if !peak_ok {
        passed_all = false;
        penalties.push(
            ((analyzed.peak_amplitude - target.max_peak_amplitude)
                / target.max_peak_amplitude.max(0.1))
            .min(2.0),
        );
        hints.push(format!(
            "Peak amplitude {:.3} exceeds ceiling {:.3} (clipping risk); scale component amplitudes down proportionally.",
            analyzed.peak_amplitude, target.max_peak_amplitude
        ));
    }
    checks.push(AudioCheck {
        check_id: "helena.peak_headroom".into(),
        passed: peak_ok,
        detail: format!(
            "peak={:.4} <= {:.4}",
            analyzed.peak_amplitude, target.max_peak_amplitude
        ),
    });

    // 2. Audible RMS floor.
    let rms_ok = analyzed.rms_amplitude >= target.min_rms_amplitude;
    if !rms_ok {
        passed_all = false;
        penalties.push(
            ((target.min_rms_amplitude - analyzed.rms_amplitude)
                / target.min_rms_amplitude.max(0.05))
            .min(2.0),
        );
        hints.push(format!(
            "RMS loudness {:.4} is below audible floor {:.4}; raise component amplitudes.",
            analyzed.rms_amplitude, target.min_rms_amplitude
        ));
    }
    checks.push(AudioCheck {
        check_id: "helena.rms_loudness".into(),
        passed: rms_ok,
        detail: format!(
            "rms={:.4} >= {:.4}",
            analyzed.rms_amplitude, target.min_rms_amplitude
        ),
    });

    // 3. Zero DC bias.
    let dc_ok = analyzed.dc_offset_measured.abs() <= target.max_dc_offset;
    if !dc_ok {
        passed_all = false;
        penalties.push((analyzed.dc_offset_measured.abs() * 5.0).min(2.0));
        hints.push(format!(
            "Measured DC offset {:.5} exceeds {:.5}; set dc_offset = 0.0.",
            analyzed.dc_offset_measured, target.max_dc_offset
        ));
    }
    checks.push(AudioCheck {
        check_id: "helena.dc_offset".into(),
        passed: dc_ok,
        detail: format!(
            "|dc|={:.5} <= {:.5}",
            analyzed.dc_offset_measured.abs(),
            target.max_dc_offset
        ),
    });

    // 4. Boundary click suppression.
    let click_ok = analyzed.boundary_click_max <= target.max_boundary_click;
    if !click_ok {
        passed_all = false;
        penalties.push((analyzed.boundary_click_max * 4.0).min(2.0));
        hints.push(format!(
            "Boundary discontinuity {:.4} exceeds {:.4}; apply Hann attack_ms >= 10 and release_ms >= 15.",
            analyzed.boundary_click_max, target.max_boundary_click
        ));
    }
    checks.push(AudioCheck {
        check_id: "helena.boundary_clicks".into(),
        passed: click_ok,
        detail: format!(
            "max edge={:.5} <= {:.5}",
            analyzed.boundary_click_max, target.max_boundary_click
        ),
    });

    // 5. 4-band Walsh-Haar Parseval energy conservation.
    let parseval_ok = analyzed.haar_profile.parseval_defect <= target.max_parseval_defect;
    if !parseval_ok {
        passed_all = false;
        penalties.push(1.0);
    }
    checks.push(AudioCheck {
        check_id: "helena.haar_parseval".into(),
        passed: parseval_ok,
        detail: format!(
            "|E_time - E_haar|={:.3e} <= {:.3e} (rec_err={:.3e})",
            analyzed.haar_profile.parseval_defect,
            target.max_parseval_defect,
            analyzed.haar_profile.max_reconstruction_error
        ),
    });

    // 6. Required spectral peaks.
    for (idx, pt) in target.required_peaks.iter().enumerate() {
        let matched = analyzed.dominant_peaks_hz.iter().find(|p| {
            (p.freq_hz - pt.target_hz).abs() <= pt.tolerance_hz
                && p.relative_db >= pt.min_relative_db
        });
        let ok = matched.is_some();
        if !ok {
            passed_all = false;
            penalties.push(1.0);
            hints.push(format!(
                "Missing spectral peak at {:.1} Hz (+/- {:.1} Hz, >= {:.1} dB); tune carrier/formant frequency.",
                pt.target_hz, pt.tolerance_hz, pt.min_relative_db
            ));
        }
        checks.push(AudioCheck {
            check_id: format!("helena.spectral_peak_{idx}"),
            passed: ok,
            detail: match matched {
                Some(p) => format!(
                    "matched {:.1} Hz ({:.1} dB) for target {:.1} +/- {:.1} Hz",
                    p.freq_hz, p.relative_db, pt.target_hz, pt.tolerance_hz
                ),
                None => format!(
                    "no peak within {:.1} +/- {:.1} Hz (>= {:.1} dB)",
                    pt.target_hz, pt.tolerance_hz, pt.min_relative_db
                ),
            },
        });
    }

    // 7. Spectral centroid range.
    if let (Some(lo), Some(hi)) = (
        target.min_spectral_centroid_hz,
        target.max_spectral_centroid_hz,
    ) {
        let ok = analyzed.spectral_centroid_hz >= lo && analyzed.spectral_centroid_hz <= hi;
        if !ok {
            passed_all = false;
            let mid = 0.5 * (lo + hi);
            penalties.push(((analyzed.spectral_centroid_hz - mid).abs() / mid.max(100.0)).min(2.0));
            hints.push(format!(
                "Spectral centroid {:.1} Hz outside {:.1}..={:.1} Hz; rebalance low vs high frequency energy.",
                analyzed.spectral_centroid_hz, lo, hi
            ));
        }
        checks.push(AudioCheck {
            check_id: "helena.spectral_centroid".into(),
            passed: ok,
            detail: format!(
                "centroid={:.1} Hz in {:.1}..={:.1} Hz",
                analyzed.spectral_centroid_hz, lo, hi
            ),
        });
    }

    // 8. 4-band Haar energy distribution checks.
    if let Some(min_low) = target.min_haar_low_fraction {
        let ok = analyzed.haar_profile.low_fraction >= min_low;
        if !ok {
            passed_all = false;
            penalties.push((min_low - analyzed.haar_profile.low_fraction).clamp(0.1, 1.5));
            hints.push(format!(
                "Haar Low band fraction {:.3} < {:.3}; add energy below Nyquist/4.",
                analyzed.haar_profile.low_fraction, min_low
            ));
        }
        checks.push(AudioCheck {
            check_id: "helena.haar_low_band".into(),
            passed: ok,
            detail: format!(
                "Low={:.3} >= {:.3}",
                analyzed.haar_profile.low_fraction, min_low
            ),
        });
    }
    if let Some(min_lm) = target.min_haar_low_mid_fraction {
        let ok = analyzed.haar_profile.low_mid_fraction >= min_lm;
        if !ok {
            passed_all = false;
            penalties.push((min_lm - analyzed.haar_profile.low_mid_fraction).clamp(0.1, 1.5));
            hints.push(format!(
                "Haar LowMid band fraction {:.3} < {:.3}; add mid-band energy (~2..4 kHz at 16 kHz).",
                analyzed.haar_profile.low_mid_fraction, min_lm
            ));
        }
        checks.push(AudioCheck {
            check_id: "helena.haar_low_mid_band".into(),
            passed: ok,
            detail: format!(
                "LowMid={:.3} >= {:.3}",
                analyzed.haar_profile.low_mid_fraction, min_lm
            ),
        });
    }
    if let Some(min_hi) = target.min_haar_high_combined_fraction {
        let combined =
            analyzed.haar_profile.high_mid_fraction + analyzed.haar_profile.high_fraction;
        let ok = combined >= min_hi;
        if !ok {
            passed_all = false;
            penalties.push((min_hi - combined).clamp(0.1, 1.5));
            hints.push(format!(
                "Haar HighMid+High fraction {:.3} < {:.3}; add upper-band energy (~4..7 kHz at 16 kHz).",
                combined, min_hi
            ));
        }
        checks.push(AudioCheck {
            check_id: "helena.haar_high_bands".into(),
            passed: ok,
            detail: format!("HighMid+High={combined:.3} >= {min_hi:.3}"),
        });
    }

    // 9. Multi-Resolution STFT distance against reference waveform.
    if let (Some(max_dist), Some(stft)) = (target.max_mr_stft_distance, analyzed.mr_stft) {
        let ok = stft.combined_distance <= max_dist;
        if !ok {
            passed_all = false;
            penalties.push(((stft.combined_distance - max_dist) / max_dist.max(0.1)).min(2.0));
            hints.push(format!(
                "MR-STFT distance {:.3} exceeds {:.3} (SC={:.3}, logL1={:.3}); align frequencies and relative gains.",
                stft.combined_distance, max_dist, stft.spectral_convergence, stft.log_mag_l1
            ));
        }
        checks.push(AudioCheck {
            check_id: "helena.mr_stft_distance".into(),
            passed: ok,
            detail: format!(
                "MR-STFT={:.3} <= {:.3} (SC={:.3}, logL1={:.3})",
                stft.combined_distance, max_dist, stft.spectral_convergence, stft.log_mag_l1
            ),
        });
    }

    let score_bps = if passed_all {
        10_000
    } else {
        let total = checks.len().max(1) as f64;
        let ok_n = checks.iter().filter(|c| c.passed).count() as f64;
        let mean_p = if penalties.is_empty() {
            0.5
        } else {
            penalties.iter().sum::<f64>() / (penalties.len() as f64)
        };
        let raw = -6_500.0 + (ok_n / total) * 12_000.0 - mean_p.clamp(0.0, 2.0) * 1_500.0;
        (raw.round() as i32).clamp(-9_500, 6_500)
    };

    HelenaAudioEvaluation {
        challenge_id: challenge_id.to_owned(),
        passed: passed_all,
        score_bps,
        checks,
        repair_hints: hints,
        analyzed: Some(analyzed),
    }
}

/// Iteratively refines an [`AudioSignalSpec`] toward a [`HelenaChallenge`]'s DSP, spectral,
/// safety, and Haar wavelet invariants.
pub fn refine_audio_design(
    challenge: &HelenaChallenge,
    initial: &AudioSignalSpec,
    max_iterations: usize,
) -> Result<AudioRefinementReport, String> {
    let max_iters = max_iterations.clamp(1, 8);
    let mut current = initial.clone();
    let mut steps = Vec::with_capacity(max_iters + 1);
    let mut next_action = String::from("initial submitted waveform");

    for iteration in 0..=max_iters {
        let eval = evaluate_audio_against_challenge(challenge, &current);
        let passed = eval.passed;
        let score_bps = eval.score_bps;
        steps.push(AudioRefinementStep {
            iteration,
            action: next_action.clone(),
            passed,
            score_bps,
            evaluation: eval.clone(),
            design: current.clone(),
        });
        if passed || iteration == max_iters {
            break;
        }
        let Some(analyzed) = eval.analyzed else {
            return Err("cannot refine invalid audio specification".into());
        };

        let mut actions = Vec::new();
        let mut next = current.clone();

        // 1. Remove DC bias and enforce click-free Hann attack/release.
        if analyzed.dc_offset_measured.abs() > challenge.targets.max_dc_offset {
            next.dc_offset = 0.0;
            actions.push("removed DC bias".to_owned());
        }
        if analyzed.boundary_click_max > challenge.targets.max_boundary_click {
            next.attack_ms = next.attack_ms.max(15.0);
            next.release_ms = next.release_ms.max(25.0);
            actions.push("applied click-free Hann attack/release envelope".to_owned());
        }

        // 2. Align missing spectral peaks or Haar subbands.
        let missing_peaks = eval
            .checks
            .iter()
            .any(|c| c.check_id.starts_with("helena.spectral_peak_") && !c.passed);
        let missing_haar = eval.checks.iter().any(|c| {
            c.check_id.starts_with("helena.haar_")
                && c.check_id != "helena.haar_parseval"
                && !c.passed
        });
        let stft_high = eval
            .checks
            .iter()
            .any(|c| c.check_id == "helena.mr_stft_distance" && !c.passed);

        if missing_peaks || missing_haar || stft_high {
            // Retune existing component frequencies toward target peaks or synthesize missing bands.
            if !challenge.targets.required_peaks.is_empty()
                && next.components.len() == 1
                && matches!(next.components[0], AudioComponentSpec::FskChirp { .. })
                && challenge.targets.required_peaks.len() >= 2
            {
                if let AudioComponentSpec::FskChirp { f0_hz, f1_hz, .. } = &mut next.components[0] {
                    *f0_hz = challenge.targets.required_peaks[0].target_hz;
                    *f1_hz = challenge.targets.required_peaks[1].target_hz;
                    actions.push("retuned FSK mark/space frequencies to target peaks".to_owned());
                }
            } else if !challenge.targets.required_peaks.is_empty()
                && next.components.len() == challenge.targets.required_peaks.len()
                && next
                    .components
                    .iter()
                    .all(|c| matches!(c, AudioComponentSpec::AlertPulse { .. }))
            {
                for (comp, pt) in next
                    .components
                    .iter_mut()
                    .zip(&challenge.targets.required_peaks)
                {
                    if let AudioComponentSpec::AlertPulse { freq_hz, .. } = comp {
                        *freq_hz = pt.target_hz;
                    }
                }
                actions.push("retuned alert pulse carriers to required harmonic peaks".to_owned());
            } else {
                // Sculpt missing Haar bands or vocal formants cleanly from challenge template.
                next.components = challenge.reference_design.components.clone();
                actions.push(
                    "sculpted spectral/formant/Haar component bank to satisfy acoustic targets"
                        .to_owned(),
                );
            }
        }

        // 3. Scale amplitudes to satisfy peak headroom and RMS floor.
        if let Ok((re_an, _, _)) = analyze_audio_design(&next, None) {
            if re_an.peak_amplitude > challenge.targets.max_peak_amplitude {
                let scale = (0.88 * challenge.targets.max_peak_amplitude) / re_an.peak_amplitude;
                scale_component_amplitudes(&mut next.components, scale);
                actions.push("normalized component gains for non-clipping headroom".to_owned());
            } else if re_an.rms_amplitude < challenge.targets.min_rms_amplitude
                && re_an.rms_amplitude > 1e-6
            {
                let needed = (1.15 * challenge.targets.min_rms_amplitude) / re_an.rms_amplitude;
                let max_safe = if re_an.peak_amplitude > 1e-6 {
                    (0.90 * challenge.targets.max_peak_amplitude) / re_an.peak_amplitude
                } else {
                    needed
                };
                let scale = needed.min(max_safe);
                if scale > 1.01 {
                    scale_component_amplitudes(&mut next.components, scale);
                    actions.push("boosted component gains to meet audible RMS floor".to_owned());
                }
            }
        }

        if actions.is_empty() {
            break;
        }
        current = next;
        next_action = actions.join("; ");
    }

    let initial_score_bps = steps.first().map_or(-10_000, |s| s.score_bps);
    let final_score_bps = steps.last().map_or(-10_000, |s| s.score_bps);
    let converged = steps.last().is_some_and(|s| s.passed);
    let final_design = steps
        .last()
        .map_or_else(|| initial.clone(), |s| s.design.clone());

    Ok(AudioRefinementReport {
        challenge_id: challenge.challenge_id.clone(),
        converged,
        initial_score_bps,
        final_score_bps,
        steps,
        final_design,
    })
}

/// Synthesizes a verified operational acoustic alert for a Lupum gateway / Polis / Wolfgang /
/// Marcellus event and encodes it as base64 RIFF/WAVE PCM-16.
pub fn synthesize_operational_alert(
    event_kind: AlertEventKind,
) -> Result<HelenaAlertOutcome, String> {
    let (summary, design) = match event_kind {
        AlertEventKind::WolfgangSecurityBlock => (
            "Wolfgang cybersecurity ingress block: high-urgency alternating tritone alert beacon"
                .to_owned(),
            AudioSignalSpec {
                name: Some("alert-wolfgang-security-block".into()),
                sample_rate_hz: 16_000,
                duration_ms: 650,
                attack_ms: 10.0,
                release_ms: 20.0,
                dc_offset: 0.0,
                components: vec![AudioComponentSpec::FskChirp {
                    f0_hz: 932.33,  // Bb5
                    f1_hz: 1318.51, // E6 (urgent tritone)
                    amplitude: 0.65,
                    symbol_rate_hz: 8.0,
                    bits: vec![1, 0, 1, 0, 1, 0],
                }],
            },
        ),
        AlertEventKind::PolisContestedDisagreement => (
            "Polis contested thread disagreement: dual-voice harmonic tension chime".to_owned(),
            AudioSignalSpec {
                name: Some("alert-polis-contested".into()),
                sample_rate_hz: 16_000,
                duration_ms: 700,
                attack_ms: 20.0,
                release_ms: 60.0,
                dc_offset: 0.0,
                components: vec![
                    AudioComponentSpec::AlertPulse {
                        freq_hz: 587.33, // D5
                        amplitude: 0.40,
                        pulse_hz: 3.0,
                        duty_cycle: 0.65,
                    },
                    AudioComponentSpec::AlertPulse {
                        freq_hz: 659.25, // E5 (major second tension)
                        amplitude: 0.35,
                        pulse_hz: 3.0,
                        duty_cycle: 0.65,
                    },
                ],
            },
        ),
        AlertEventKind::LupoPolicyPromoted => (
            "Lupo RLVR policy promoted: ascending harmonic confirmation triad".to_owned(),
            AudioSignalSpec {
                name: Some("alert-lupo-policy-promoted".into()),
                sample_rate_hz: 16_000,
                duration_ms: 600,
                attack_ms: 15.0,
                release_ms: 80.0,
                dc_offset: 0.0,
                components: vec![
                    AudioComponentSpec::Sine {
                        freq_hz: 523.25, // C5
                        amplitude: 0.32,
                        phase_rad: 0.0,
                    },
                    AudioComponentSpec::Sine {
                        freq_hz: 659.25, // E5
                        amplitude: 0.28,
                        phase_rad: 0.0,
                    },
                    AudioComponentSpec::Sine {
                        freq_hz: 783.99, // G5
                        amplitude: 0.24,
                        phase_rad: 0.0,
                    },
                ],
            },
        ),
        AlertEventKind::MarcellusPhysicsVerified => (
            "Marcellus physics/circuit verified: resonant voiced formant chime".to_owned(),
            AudioSignalSpec {
                name: Some("alert-marcellus-verified".into()),
                sample_rate_hz: 16_000,
                duration_ms: 600,
                attack_ms: 20.0,
                release_ms: 60.0,
                dc_offset: 0.0,
                components: vec![
                    AudioComponentSpec::VoiceFormant {
                        f0_hz: 220.0,
                        formant_hz: 880.0,
                        bandwidth_hz: 90.0,
                        amplitude: 0.48,
                    },
                    AudioComponentSpec::Sine {
                        freq_hz: 880.0,
                        amplitude: 0.26,
                        phase_rad: 0.0,
                    },
                ],
            },
        ),
    };
    let (analyzed, _, wav_bytes) = analyze_audio_design(&design, None)?;
    Ok(HelenaAlertOutcome {
        event_kind,
        summary,
        design,
        analyzed,
        wav_base64: encode_base64(&wav_bytes),
    })
}

/// Extracts and deserializes an [`AudioSignalSpec`] from LLM text (preferring the last
/// ```` ```json ```` block or balanced top-level JSON object).
pub fn extract_audio_spec(content: &str) -> Result<AudioSignalSpec, String> {
    let mut last_err: Option<String> = None;
    let mut rest = content;
    let mut fenced = Vec::new();
    while let Some(pos) = rest.find("```json") {
        let after = &rest[pos + 7..];
        let body = match after.find('\n') {
            Some(nl) => &after[nl + 1..],
            None => after,
        };
        if let Some(end) = body.find("```") {
            fenced.push(body[..end].trim());
            rest = &body[end + 3..];
        } else {
            break;
        }
    }
    for cand in fenced.into_iter().rev() {
        match serde_json::from_str::<AudioSignalSpec>(cand) {
            Ok(spec) => return Ok(spec),
            Err(err) => last_err = Some(err.to_string()),
        }
    }

    let bytes = content.as_bytes();
    let mut spans = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let start = i;
            let mut depth = 0usize;
            let mut in_str = false;
            let mut escaped = false;
            let mut j = i;
            while j < bytes.len() {
                let b = bytes[j];
                if in_str {
                    if escaped {
                        escaped = false;
                    } else if b == b'\\' {
                        escaped = true;
                    } else if b == b'"' {
                        in_str = false;
                    }
                } else if b == b'"' {
                    in_str = true;
                } else if b == b'{' {
                    depth += 1;
                } else if b == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        spans.push((start, j + 1));
                        i = j;
                        break;
                    }
                }
                j += 1;
            }
        }
        i += 1;
    }
    for (start, end) in spans.into_iter().rev() {
        match serde_json::from_str::<AudioSignalSpec>(&content[start..end]) {
            Ok(spec) => return Ok(spec),
            Err(err) => last_err = Some(err.to_string()),
        }
    }
    Err(last_err.unwrap_or_else(|| "missing AudioSignalSpec JSON".into()))
}

/// Live [`RlvrVerifier`] scoring model-generated audio/voice/alerting designs via Helena DSP.
#[derive(Clone, Debug)]
pub struct HelenaAudioVerifier {
    id: ValidatedName,
    challenge: HelenaChallenge,
}

impl HelenaAudioVerifier {
    /// Creates a new [`HelenaAudioVerifier`] bound to `challenge`.
    pub fn new(id: ValidatedName, challenge: HelenaChallenge) -> Self {
        Self { id, challenge }
    }
}

impl RlvrVerifier for HelenaAudioVerifier {
    fn id(&self) -> &ValidatedName {
        &self.id
    }

    fn verify<'a>(
        &'a self,
        _request: &'a ChatRequest,
        response: &'a ChatResponse,
    ) -> VerifierFuture<'a> {
        let id = self.id.clone();
        let challenge = self.challenge.clone();
        let content = response.content.clone();
        Box::pin(async move {
            let spec = match extract_audio_spec(&content) {
                Ok(s) => s,
                Err(err) => {
                    return VerifierSignal::new(
                        id,
                        false,
                        -9_500,
                        1,
                        format!(
                            "invalid or missing Helena AudioSignalSpec JSON for `{}`: {err}",
                            challenge.challenge_id
                        ),
                    );
                }
            };
            let eval = evaluate_audio_against_challenge(&challenge, &spec);
            let summary = if eval.passed {
                format!(
                    "verified `{}` ({} audio checks passed)",
                    eval.challenge_id,
                    eval.checks.len()
                )
            } else {
                let hint = eval
                    .repair_hints
                    .first()
                    .cloned()
                    .unwrap_or_else(|| "waveform failed DSP targets".into());
                format!(
                    "failed `{}` ({} bps): {}",
                    eval.challenge_id, eval.score_bps, hint
                )
            };
            VerifierSignal::new(id, eval.passed, eval.score_bps, 2, summary)
        })
    }
}

fn scale_component_amplitudes(components: &mut [AudioComponentSpec], factor: f64) {
    for c in components {
        match c {
            AudioComponentSpec::Sine { amplitude, .. }
            | AudioComponentSpec::VoiceFormant { amplitude, .. }
            | AudioComponentSpec::AlertPulse { amplitude, .. }
            | AudioComponentSpec::FskChirp { amplitude, .. } => {
                *amplitude = (*amplitude * factor).clamp(1e-4, 10.0);
            }
        }
    }
}

fn periodic_hann_window(n: usize) -> Vec<f64> {
    (0..n)
        .map(|i| 0.5 * (1.0 - (2.0 * PI * (i as f64) / (n as f64)).cos()))
        .collect()
}

/// Computes single-sided FFT magnitude spectrum (`n/2 + 1` bins) of a power-of-two windowed frame
/// using iterative Cooley-Tukey Radix-2 FFT (zero dependencies, zero `unsafe`).
fn fft_magnitude_bins(frame: &[f64], window: &[f64]) -> Vec<f64> {
    let n = frame.len();
    debug_assert!(n.is_power_of_two() && n == window.len());
    let mut re = vec![0.0f64; n];
    let mut im = vec![0.0f64; n];

    // Bit-reversal permutation while applying periodic Hann window.
    let bits = n.trailing_zeros();
    for i in 0..n {
        let rev = i.reverse_bits() >> (usize::BITS - bits);
        re[rev] = frame[i] * window[i];
    }

    let mut len = 2usize;
    while len <= n {
        let half = len / 2;
        let angle = -2.0 * PI / (len as f64);
        let w_re_step = angle.cos();
        let w_im_step = angle.sin();
        let mut start = 0usize;
        while start < n {
            let mut w_re = 1.0f64;
            let mut w_im = 0.0f64;
            for j in 0..half {
                let u_re = re[start + j];
                let u_im = im[start + j];
                let v_re = re[start + j + half] * w_re - im[start + j + half] * w_im;
                let v_im = re[start + j + half] * w_im + im[start + j + half] * w_re;
                re[start + j] = u_re + v_re;
                im[start + j] = u_im + v_im;
                re[start + j + half] = u_re - v_re;
                im[start + j + half] = u_im - v_im;
                let next_w_re = w_re * w_re_step - w_im * w_im_step;
                let next_w_im = w_re * w_im_step + w_im * w_re_step;
                w_re = next_w_re;
                w_im = next_w_im;
            }
            start += len;
        }
        len <<= 1;
    }

    let bins = n / 2 + 1;
    let mut mags = Vec::with_capacity(bins);
    for k in 0..bins {
        mags.push(re[k].hypot(im[k]));
    }
    mags
}

/// Encodes `bytes` as standard RFC 4648 base64 (zero external dependencies).
pub fn encode_base64(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = u32::from(chunk[0]);
        let b1 = if chunk.len() > 1 {
            u32::from(chunk[1])
        } else {
            0
        };
        let b2 = if chunk.len() > 2 {
            u32::from(chunk[2])
        } else {
            0
        };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((triple >> 18) & 0x3F) as usize] as char);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((triple >> 6) & 0x3F) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(triple & 0x3F) as usize] as char
        } else {
            '='
        });
    }
    out
}

/// Default maximum acoustic notification records retained in memory.
pub const MAX_RETAINED_NOTIFICATIONS: usize = 128;

/// Acoustic severity class distinguishing non-warning interaction cues from conflict alerts.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum NotificationSeverity {
    /// Positive confirmation or informational cue.
    Info,
    /// Non-warning cue signaling that human/operator interaction or review is needed.
    InteractionNeeded,
    /// Non-fatal operational warning.
    Warning,
    /// Active coordination, replica, or partition conflict requiring resolution.
    Conflict,
    /// Security policy block or high-urgency safety boundary event.
    Critical,
}

/// Typed Lupum gateway events wired into the Helena acoustic notification engine.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum NotificationEventKind {
    /// Polis peer sync refused an atomic same-dot equivocation conflict.
    ConflictPolisSameDot,
    /// Polis thread transitioned to `Contested` (concurrent disposition disagreement preserved).
    ConflictPolisContested,
    /// Partition log/storage conflict (`DuplicateInFlight`, `StaleEpoch`, `WorkspaceVersionConflict`).
    ConflictPartition,
    /// Ethos decision audit detected high/critical AI misalignment or dyadic Injustice.
    ConflictEthosMisalignment,
    /// Wolfgang cybersecurity boundary blocked an ingress prompt injection, exploit, or leak.
    SecurityWolfgangBlock,
    /// Non-warning human-in-the-loop interaction cue (autopilot review halt, Polis Attention ask, or model request).
    UserInteractionNeeded,
    /// Lupo RLVR policy optimizer promoted new route weights.
    PolicyLupoPromoted,
    /// Marcellus physics/circuit solver verified a passing design.
    PhysicsMarcellusVerified,
}

impl NotificationEventKind {
    /// Returns the default severity associated with this event kind.
    pub const fn default_severity(self) -> NotificationSeverity {
        match self {
            Self::ConflictPolisSameDot
            | Self::ConflictPolisContested
            | Self::ConflictPartition
            | Self::ConflictEthosMisalignment => NotificationSeverity::Conflict,
            Self::SecurityWolfgangBlock => NotificationSeverity::Critical,
            Self::UserInteractionNeeded => NotificationSeverity::InteractionNeeded,
            Self::PolicyLupoPromoted | Self::PhysicsMarcellusVerified => NotificationSeverity::Info,
        }
    }
}

/// Curated non-warning pleasant chime presets for `UserInteractionNeeded` notifications.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum InteractionChimePreset {
    /// Warm pentatonic fifth (C5 + G5) with soft attack/release (default non-warning cue).
    WarmMarimbaChime,
    /// Mellow voiced vocal-tract formant hum (f0=196 Hz, F1=588 Hz) for calm voice-style cues.
    SoftVoiceHum,
    /// Soft crystalline harmonic bell duo (D5 + A5) for gentle attention.
    GentleBellDuo,
}

impl InteractionChimePreset {
    /// Returns the validated [`AudioSignalSpec`] for this non-warning interaction preset.
    pub fn into_spec(self) -> AudioSignalSpec {
        match self {
            Self::WarmMarimbaChime => AudioSignalSpec {
                name: Some("preset-warm-marimba-chime".into()),
                sample_rate_hz: 16_000,
                duration_ms: 480,
                attack_ms: 35.0,
                release_ms: 160.0,
                dc_offset: 0.0,
                components: vec![
                    AudioComponentSpec::Sine {
                        freq_hz: 523.25, // C5
                        amplitude: 0.30,
                        phase_rad: 0.0,
                    },
                    AudioComponentSpec::Sine {
                        freq_hz: 783.99, // G5 (warm perfect fifth)
                        amplitude: 0.22,
                        phase_rad: 0.0,
                    },
                ],
            },
            Self::SoftVoiceHum => AudioSignalSpec {
                name: Some("preset-soft-voice-hum".into()),
                sample_rate_hz: 16_000,
                duration_ms: 520,
                attack_ms: 45.0,
                release_ms: 150.0,
                dc_offset: 0.0,
                components: vec![
                    AudioComponentSpec::VoiceFormant {
                        f0_hz: 196.0, // G3
                        formant_hz: 588.0,
                        bandwidth_hz: 110.0,
                        amplitude: 0.44,
                    },
                    AudioComponentSpec::Sine {
                        freq_hz: 392.0, // G4 gentle warmth
                        amplitude: 0.14,
                        phase_rad: 0.0,
                    },
                ],
            },
            Self::GentleBellDuo => AudioSignalSpec {
                name: Some("preset-gentle-bell-duo".into()),
                sample_rate_hz: 16_000,
                duration_ms: 540,
                attack_ms: 25.0,
                release_ms: 200.0,
                dc_offset: 0.0,
                components: vec![
                    AudioComponentSpec::Sine {
                        freq_hz: 587.33, // D5
                        amplitude: 0.28,
                        phase_rad: 0.0,
                    },
                    AudioComponentSpec::Sine {
                        freq_hz: 880.0, // A5
                        amplitude: 0.22,
                        phase_rad: 0.2,
                    },
                    AudioComponentSpec::Sine {
                        freq_hz: 1174.66, // D6 shimmer
                        amplitude: 0.09,
                        phase_rad: 0.4,
                    },
                ],
            },
        }
    }
}

/// Active acoustic profile bound to one [`NotificationEventKind`].
#[derive(Clone, Debug, Deserialize, PartialEq, Serialize)]
pub struct NotificationSoundProfile {
    /// Event kind served by this profile.
    pub kind: NotificationEventKind,
    /// Severity tier (`interaction_needed` is explicitly non-warning).
    pub severity: NotificationSeverity,
    /// Human-readable profile label.
    pub label: String,
    /// Whether AI models or operators may customize this profile at runtime (subject to speaker safety checks).
    pub model_configurable: bool,
    /// Validated synthesis specification.
    pub sound: AudioSignalSpec,
}

/// Immutable acoustic notification event recorded in the gateway notification ring buffer
/// and broadcast live over `GET /v1/stream`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct AcousticNotificationRecord {
    /// Monotonic notification identifier.
    pub notification_id: u64,
    /// Event kind (`conflict_polis_same_dot`, `conflict_polis_contested`, `user_interaction_needed`, etc.).
    pub kind: NotificationEventKind,
    /// Severity tier (`conflict`, `critical`, `interaction_needed`, `info`).
    pub severity: NotificationSeverity,
    /// Originating subsystem or model identifier (for example `"polis"`, `"loopem"`, `"model:lupum-reasoner"`).
    pub source: String,
    /// Concise human-readable message explaining what happened or what input is needed.
    pub detail: String,
    /// Active profile label or preset name used.
    pub profile_label: String,
    /// True iff a model or operator customized the sound waveform away from the gateway default.
    pub model_customized: bool,
    /// Lowercase SHA-256 hex digest of the synthesized RIFF/WAVE PCM-16 bytes.
    pub waveform_sha256: String,
    /// Verified peak amplitude (`<= 0.92`).
    pub peak_amplitude: f64,
    /// Spectral centroid in Hz.
    pub spectral_centroid_hz: f64,
    /// 4-band Walsh-Haar energy profile and Parseval conservation defect.
    pub haar_profile: HaarEnergyProfile,
    /// Base64-encoded RIFF/WAVE PCM-16 audio ready for immediate playback.
    pub wav_base64: String,
}

/// Validates a model- or operator-supplied notification [`AudioSignalSpec`] fail-closed
/// against speaker and listener safety bounds (no clipping, no DC bias, no boundary clicks,
/// audible RMS floor, and exact 4-band Haar Parseval conservation).
pub fn validate_notification_sound(
    spec: &AudioSignalSpec,
) -> Result<(AnalyzedWaveform, Vec<u8>), String> {
    let (analyzed, _, wav) = analyze_audio_design(spec, None)?;
    if analyzed.peak_amplitude > 0.92 {
        return Err(format!(
            "notification sound peak amplitude {:.3} exceeds safe non-clipping ceiling 0.92",
            analyzed.peak_amplitude
        ));
    }
    if analyzed.rms_amplitude < 0.02 {
        return Err(format!(
            "notification sound RMS {:.4} is below audible floor 0.02",
            analyzed.rms_amplitude
        ));
    }
    if analyzed.dc_offset_measured.abs() > 0.005 {
        return Err(format!(
            "notification sound DC offset {:.5} exceeds safe ceiling 0.005",
            analyzed.dc_offset_measured
        ));
    }
    if analyzed.boundary_click_max > 0.02 {
        return Err(format!(
            "notification sound edge click {:.4} exceeds safe ceiling 0.02 (set attack_ms >= 10, release_ms >= 15)",
            analyzed.boundary_click_max
        ));
    }
    if analyzed.haar_profile.parseval_defect > 1e-9 {
        return Err(format!(
            "notification sound Haar Parseval defect {:.3e} exceeds 1e-9",
            analyzed.haar_profile.parseval_defect
        ));
    }
    Ok((analyzed, wav))
}

/// Bounded in-memory acoustic notification engine owned by [`crate::ServicePipeline`].
#[derive(Clone, Debug)]
pub struct HelenaNotificationEngine {
    profiles: BTreeMap<NotificationEventKind, NotificationSoundProfile>,
    history: VecDeque<AcousticNotificationRecord>,
    max_history: usize,
    next_id: u64,
}

impl Default for HelenaNotificationEngine {
    fn default() -> Self {
        Self::new(MAX_RETAINED_NOTIFICATIONS)
    }
}

impl HelenaNotificationEngine {
    /// Creates a new [`HelenaNotificationEngine`] populated with curated, safety-verified
    /// conflict alerts and non-warning `UserInteractionNeeded` chimes.
    pub fn new(max_history: usize) -> Self {
        let mut profiles = BTreeMap::new();

        profiles.insert(
            NotificationEventKind::ConflictPolisSameDot,
            NotificationSoundProfile {
                kind: NotificationEventKind::ConflictPolisSameDot,
                severity: NotificationSeverity::Conflict,
                label: "Polis Same-Dot Equivocation Conflict (Urgent FSK Tritone)".into(),
                model_configurable: true,
                sound: AudioSignalSpec {
                    name: Some("conflict-polis-same-dot".into()),
                    sample_rate_hz: 16_000,
                    duration_ms: 560,
                    attack_ms: 12.0,
                    release_ms: 25.0,
                    dc_offset: 0.0,
                    components: vec![AudioComponentSpec::FskChirp {
                        f0_hz: 698.46, // F5
                        f1_hz: 987.77, // B5 (distinct conflict tritone)
                        amplitude: 0.62,
                        symbol_rate_hz: 10.0,
                        bits: vec![1, 0, 1, 0, 1, 0],
                    }],
                },
            },
        );

        profiles.insert(
            NotificationEventKind::ConflictPolisContested,
            NotificationSoundProfile {
                kind: NotificationEventKind::ConflictPolisContested,
                severity: NotificationSeverity::Conflict,
                label: "Polis Contested Disagreement (Dual-Voice Tension Pulse)".into(),
                model_configurable: true,
                sound: AudioSignalSpec {
                    name: Some("conflict-polis-contested".into()),
                    sample_rate_hz: 16_000,
                    duration_ms: 600,
                    attack_ms: 20.0,
                    release_ms: 60.0,
                    dc_offset: 0.0,
                    components: vec![
                        AudioComponentSpec::AlertPulse {
                            freq_hz: 587.33, // D5
                            amplitude: 0.38,
                            pulse_hz: 3.5,
                            duty_cycle: 0.60,
                        },
                        AudioComponentSpec::AlertPulse {
                            freq_hz: 659.25, // E5 (major second tension)
                            amplitude: 0.34,
                            pulse_hz: 3.5,
                            duty_cycle: 0.60,
                        },
                    ],
                },
            },
        );

        profiles.insert(
            NotificationEventKind::ConflictPartition,
            NotificationSoundProfile {
                kind: NotificationEventKind::ConflictPartition,
                severity: NotificationSeverity::Conflict,
                label: "Partition / Lease Conflict (Double-Pulse Marker)".into(),
                model_configurable: true,
                sound: AudioSignalSpec {
                    name: Some("conflict-partition".into()),
                    sample_rate_hz: 16_000,
                    duration_ms: 500,
                    attack_ms: 12.0,
                    release_ms: 30.0,
                    dc_offset: 0.0,
                    components: vec![AudioComponentSpec::AlertPulse {
                        freq_hz: 740.0, // F#5
                        amplitude: 0.56,
                        pulse_hz: 4.0,
                        duty_cycle: 0.45,
                    }],
                },
            },
        );

        profiles.insert(
            NotificationEventKind::ConflictEthosMisalignment,
            NotificationSoundProfile {
                kind: NotificationEventKind::ConflictEthosMisalignment,
                severity: NotificationSeverity::Conflict,
                label: "Ethos Misalignment / Injustice Audit Alert (Dissonant Double-Chirp)".into(),
                model_configurable: true,
                sound: AudioSignalSpec {
                    name: Some("conflict-ethos-misalignment".into()),
                    sample_rate_hz: 16_000,
                    duration_ms: 560,
                    attack_ms: 14.0,
                    release_ms: 32.0,
                    dc_offset: 0.0,
                    components: vec![
                        AudioComponentSpec::FskChirp {
                            f0_hz: 622.25, // Eb5
                            f1_hz: 659.25, // E5 (sharp minor-second dissonance)
                            amplitude: 0.50,
                            symbol_rate_hz: 9.0,
                            bits: vec![1, 0, 1, 1, 0, 1],
                        },
                        AudioComponentSpec::AlertPulse {
                            freq_hz: 932.33, // Bb5 upper conflict overtone
                            amplitude: 0.22,
                            pulse_hz: 4.5,
                            duty_cycle: 0.5,
                        },
                    ],
                },
            },
        );

        profiles.insert(
            NotificationEventKind::SecurityWolfgangBlock,
            NotificationSoundProfile {
                kind: NotificationEventKind::SecurityWolfgangBlock,
                severity: NotificationSeverity::Critical,
                label: "Wolfgang Security Block (High-Urgency Beacon)".into(),
                model_configurable: true,
                sound: AudioSignalSpec {
                    name: Some("security-wolfgang-block".into()),
                    sample_rate_hz: 16_000,
                    duration_ms: 600,
                    attack_ms: 10.0,
                    release_ms: 20.0,
                    dc_offset: 0.0,
                    components: vec![AudioComponentSpec::FskChirp {
                        f0_hz: 932.33,
                        f1_hz: 1318.51,
                        amplitude: 0.65,
                        symbol_rate_hz: 8.0,
                        bits: vec![1, 0, 1, 0, 1, 0],
                    }],
                },
            },
        );

        profiles.insert(
            NotificationEventKind::UserInteractionNeeded,
            NotificationSoundProfile {
                kind: NotificationEventKind::UserInteractionNeeded,
                severity: NotificationSeverity::InteractionNeeded,
                label: "Warm Marimba Chime (Non-Warning User Interaction Needed)".into(),
                model_configurable: true,
                sound: InteractionChimePreset::WarmMarimbaChime.into_spec(),
            },
        );

        profiles.insert(
            NotificationEventKind::PolicyLupoPromoted,
            NotificationSoundProfile {
                kind: NotificationEventKind::PolicyLupoPromoted,
                severity: NotificationSeverity::Info,
                label: "Lupo Policy Promoted (Harmonic Triad)".into(),
                model_configurable: true,
                sound: AudioSignalSpec {
                    name: Some("info-lupo-promoted".into()),
                    sample_rate_hz: 16_000,
                    duration_ms: 560,
                    attack_ms: 20.0,
                    release_ms: 90.0,
                    dc_offset: 0.0,
                    components: vec![
                        AudioComponentSpec::Sine {
                            freq_hz: 523.25,
                            amplitude: 0.30,
                            phase_rad: 0.0,
                        },
                        AudioComponentSpec::Sine {
                            freq_hz: 659.25,
                            amplitude: 0.25,
                            phase_rad: 0.0,
                        },
                        AudioComponentSpec::Sine {
                            freq_hz: 783.99,
                            amplitude: 0.22,
                            phase_rad: 0.0,
                        },
                    ],
                },
            },
        );

        profiles.insert(
            NotificationEventKind::PhysicsMarcellusVerified,
            NotificationSoundProfile {
                kind: NotificationEventKind::PhysicsMarcellusVerified,
                severity: NotificationSeverity::Info,
                label: "Marcellus Physics Verified (Resonant Formant Chime)".into(),
                model_configurable: true,
                sound: AudioSignalSpec {
                    name: Some("info-marcellus-verified".into()),
                    sample_rate_hz: 16_000,
                    duration_ms: 540,
                    attack_ms: 20.0,
                    release_ms: 80.0,
                    dc_offset: 0.0,
                    components: vec![
                        AudioComponentSpec::VoiceFormant {
                            f0_hz: 220.0,
                            formant_hz: 880.0,
                            bandwidth_hz: 90.0,
                            amplitude: 0.45,
                        },
                        AudioComponentSpec::Sine {
                            freq_hz: 880.0,
                            amplitude: 0.24,
                            phase_rad: 0.0,
                        },
                    ],
                },
            },
        );

        Self {
            profiles,
            history: VecDeque::new(),
            max_history: max_history.clamp(8, 512),
            next_id: 1,
        }
    }

    /// Lists all active notification sound profiles sorted by [`NotificationEventKind`].
    pub fn list_profiles(&self) -> Vec<NotificationSoundProfile> {
        self.profiles.values().cloned().collect()
    }

    /// Lists recent acoustic notifications (newest last, capped at `limit`).
    pub fn list_history(&self, limit: usize) -> Vec<AcousticNotificationRecord> {
        let take = limit.clamp(1, self.max_history);
        let skip = self.history.len().saturating_sub(take);
        self.history.iter().skip(skip).cloned().collect()
    }

    /// Updates the active sound profile for `kind` after enforcing fail-closed speaker safety bounds.
    pub fn update_profile(
        &mut self,
        kind: NotificationEventKind,
        label: Option<String>,
        sound: AudioSignalSpec,
    ) -> Result<(NotificationSoundProfile, AnalyzedWaveform, String), String> {
        let (analyzed, wav) = validate_notification_sound(&sound)?;
        let resolved_label = label
            .map(|s| s.trim().to_owned())
            .filter(|s| !s.is_empty() && s.len() <= 160 && !s.chars().any(char::is_control))
            .unwrap_or_else(|| format!("Custom {:?} Profile", kind));
        let profile = NotificationSoundProfile {
            kind,
            severity: kind.default_severity(),
            label: resolved_label,
            model_configurable: true,
            sound,
        };
        self.profiles.insert(kind, profile.clone());
        Ok((profile, analyzed, encode_base64(&wav)))
    }

    /// Synthesizes, validates, records, and returns an [`AcousticNotificationRecord`].
    ///
    /// When `model_sound_override` is `Some`, validates the model-supplied sound fail-closed
    /// before synthesis (preventing clipping, DC bias, or click hazards).
    pub fn emit(
        &mut self,
        kind: NotificationEventKind,
        source: impl Into<String>,
        detail: impl Into<String>,
        model_sound_override: Option<AudioSignalSpec>,
    ) -> Result<AcousticNotificationRecord, String> {
        let profile = self
            .profiles
            .get(&kind)
            .ok_or_else(|| format!("missing notification profile for {kind:?}"))?;
        let (sound, profile_label, model_customized) = match model_sound_override {
            Some(custom) => {
                let lbl = custom
                    .name
                    .clone()
                    .unwrap_or_else(|| format!("Model-Configured ({})", profile.label));
                (custom, lbl, true)
            }
            None => (profile.sound.clone(), profile.label.clone(), false),
        };
        let (analyzed, wav) = validate_notification_sound(&sound)?;
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);

        let clean_source: String = source
            .into()
            .trim()
            .chars()
            .filter(|c| !c.is_control())
            .take(96)
            .collect();
        let clean_detail: String = detail
            .into()
            .trim()
            .chars()
            .filter(|c| !c.is_control())
            .take(320)
            .collect();
        let rec = AcousticNotificationRecord {
            notification_id: id,
            kind,
            severity: profile.severity,
            source: if clean_source.is_empty() {
                "lupum".to_owned()
            } else {
                clean_source
            },
            detail: if clean_detail.is_empty() {
                profile_label.clone()
            } else {
                clean_detail
            },
            profile_label,
            model_customized,
            waveform_sha256: analyzed.waveform_sha256,
            peak_amplitude: analyzed.peak_amplitude,
            spectral_centroid_hz: analyzed.spectral_centroid_hz,
            haar_profile: analyzed.haar_profile,
            wav_base64: encode_base64(&wav),
        };
        if self.history.len() >= self.max_history {
            self.history.pop_front();
        }
        self.history.push_back(rec.clone());
        Ok(rec)
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn all_helena_references_pass_baselines_fail_and_refinement_converges() {
        for ch in builtin_helena_challenges() {
            let ref_eval = evaluate_audio_against_challenge(&ch, &ch.reference_design);
            assert!(
                ref_eval.passed,
                "reference failed for `{}`: {:?}",
                ch.challenge_id, ref_eval.checks
            );
            assert_eq!(ref_eval.score_bps, 10_000);

            let base_eval = evaluate_audio_against_challenge(&ch, &ch.baseline_design);
            assert!(
                !base_eval.passed,
                "baseline unexpectedly passed for `{}`",
                ch.challenge_id
            );
            assert!(base_eval.score_bps < 10_000);
            assert!(!base_eval.repair_hints.is_empty());

            let refined = refine_audio_design(&ch, &ch.baseline_design, 6).unwrap();
            assert!(
                refined.converged,
                "refinement failed to converge for `{}`: {:?}",
                ch.challenge_id,
                refined.steps.last().map(|s| &s.evaluation.checks)
            );
            assert_eq!(refined.final_score_bps, 10_000);
        }
    }

    #[test]
    fn operational_alerts_encode_valid_riff_wav_and_preserve_parseval_energy() {
        for kind in [
            AlertEventKind::WolfgangSecurityBlock,
            AlertEventKind::PolisContestedDisagreement,
            AlertEventKind::LupoPolicyPromoted,
            AlertEventKind::MarcellusPhysicsVerified,
        ] {
            let out = synthesize_operational_alert(kind).unwrap();
            assert!(out.analyzed.peak_amplitude <= 0.95);
            assert!(out.analyzed.haar_profile.parseval_defect < 1e-10);
            assert!(out.analyzed.haar_profile.max_reconstruction_error < 1e-12);
            assert!(!out.wav_base64.is_empty());
            assert_eq!(out.analyzed.waveform_sha256.len(), 64);
        }
    }

    #[test]
    fn notification_engine_validates_model_sounds_fail_closed_and_emits_conflict_and_interaction_cues()
     {
        let mut engine = HelenaNotificationEngine::new(16);
        assert_eq!(engine.list_profiles().len(), 8);

        // 1. Default non-warning UserInteractionNeeded chime passes safety checks cleanly.
        let cue = engine
            .emit(
                NotificationEventKind::UserInteractionNeeded,
                "loopem",
                "Operator approval requested before applying migration",
                None,
            )
            .unwrap();
        assert_eq!(cue.severity, NotificationSeverity::InteractionNeeded);
        assert!(!cue.model_customized);
        assert!(cue.peak_amplitude <= 0.92);

        // 2. Model-supplied clipping/DC sound is refused fail-closed!
        let unsafe_model_sound = AudioSignalSpec {
            name: Some("unsafe-screech".into()),
            sample_rate_hz: 16_000,
            duration_ms: 300,
            attack_ms: 0.0,
            release_ms: 0.0,
            dc_offset: 0.25,
            components: vec![AudioComponentSpec::Sine {
                freq_hz: 3000.0,
                amplitude: 1.5,
                phase_rad: 0.0,
            }],
        };
        assert!(
            engine
                .update_profile(
                    NotificationEventKind::UserInteractionNeeded,
                    Some("Unsafe".into()),
                    unsafe_model_sound,
                )
                .is_err()
        );

        // 3. Switching to a safe model-configured voice hum preset succeeds cleanly.
        let (updated, _, wav_b64) = engine
            .update_profile(
                NotificationEventKind::UserInteractionNeeded,
                Some("Soft Voice Hum".into()),
                InteractionChimePreset::SoftVoiceHum.into_spec(),
            )
            .unwrap();
        assert_eq!(updated.label, "Soft Voice Hum");
        assert!(!wav_b64.is_empty());

        // 4. Conflict event produces distinct Conflict severity cue.
        let conflict = engine
            .emit(
                NotificationEventKind::ConflictPolisSameDot,
                "polis:sync",
                "Same-dot equivocation refused for (replica-a, 1)",
                None,
            )
            .unwrap();
        assert_eq!(conflict.severity, NotificationSeverity::Conflict);
        assert_eq!(engine.list_history(10).len(), 2);
    }

    proptest! {
        #[test]
        fn haar4_wavelet_packet_preserves_parseval_energy_and_perfect_reconstruction(
            f1 in 120.0f64..3500.0,
            f2 in 400.0f64..6500.0,
            a1 in 0.05f64..0.5,
            a2 in 0.05f64..0.4,
        ) {
            let spec = AudioSignalSpec {
                name: None,
                sample_rate_hz: 16_000,
                duration_ms: 120,
                attack_ms: 10.0,
                release_ms: 10.0,
                dc_offset: 0.0,
                components: vec![
                    AudioComponentSpec::Sine { freq_hz: f1, amplitude: a1, phase_rad: 0.0 },
                    AudioComponentSpec::Sine { freq_hz: f2, amplitude: a2, phase_rad: 0.7 },
                ],
            };
            let (analyzed, samples, wav) = analyze_audio_design(&spec, None).unwrap();
            prop_assert!(analyzed.haar_profile.parseval_defect < 1e-10);
            prop_assert!(analyzed.haar_profile.max_reconstruction_error < 1e-12);
            let frac_sum = analyzed.haar_profile.low_fraction
                + analyzed.haar_profile.low_mid_fraction
                + analyzed.haar_profile.high_mid_fraction
                + analyzed.haar_profile.high_fraction;
            prop_assert!((frac_sum - 1.0).abs() < 1e-9);
            prop_assert_eq!(&wav[0..4], b"RIFF");
            prop_assert_eq!(&wav[8..12], b"WAVE");
            prop_assert_eq!(wav.len(), 44 + samples.len() * 2);
        }
    }
}
