//! Four-band energy and reconstruction checks on bounded mono PCM16.

use crate::input::Object;
use alloc::vec::Vec;
use core::fmt;
use lupum::prelude::*;
use serde::{Deserialize, Serialize};

/// Low, low-mid, high-mid and high, in order of increasing sign changes.
pub const HAAR_BANDS: usize = 4;
/// Maximum sample count, or 1,024 complete frames.
pub const MAX_SAMPLES: usize = 4096;

/// One orthonormal, self-inverse Walsh-Haar transform.
pub fn walsh_haar([a, b, c, d]: [f64; HAAR_BANDS]) -> [f64; HAAR_BANDS] {
    [
        (a + b + c + d) * 0.5,
        (a + b - c - d) * 0.5,
        (a - b - c + d) * 0.5,
        (a - b + c - d) * 0.5,
    ]
}

/// Four-band orthonormal Walsh-sequency Haar wavelet packet energy profile.
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Serialize)]
pub struct HaarEnergyProfile {
    /// Energy fraction in `Low` band `[+, +, +, +] / 2` (0 sign changes).
    pub low_fraction: f64,
    /// Energy fraction in `LowMid` band `[+, +, -, -] / 2` (1 sign change).
    pub low_mid_fraction: f64,
    /// Energy fraction in `HighMid` band `[+, -, -, +] / 2` (2 sign changes).
    pub high_mid_fraction: f64,
    /// Energy fraction in `High` band `[+, -, +, -] / 2` (3 sign changes).
    pub high_fraction: f64,
    /// Exact time-domain energy `sum(x_i^2)`.
    pub time_energy: f64,
    /// Exact Haar-domain energy `sum(c_k^2)`.
    pub haar_energy: f64,
    /// Parseval conservation defect `|E_time - E_haar|`.
    pub parseval_defect: f64,
    /// Maximum round-trip reconstruction error `max |x - H(H(x))|`.
    pub max_reconstruction_error: f64,
}

/// Analyze whole frames without retaining a second sample buffer.
///
/// PCM16 values normalized by 2^15 give coefficients in units of 2^-16.
/// Energy is at most 2^12, so even in units of 2^-32 its integer numerator
/// is at most 2^44. All sums and both transforms are exact in binary64.
pub fn analyze_pcm16(samples: &[i16]) -> Result<HaarEnergyProfile, AudioError> {
    let (frames, tail) = samples.as_chunks::<HAAR_BANDS>();
    if frames.is_empty() || samples.len() > MAX_SAMPLES || !tail.is_empty() {
        return Err(AudioError::Length);
    }
    let mut time_energy = 0.0;
    let mut bands = [0.0; HAAR_BANDS];
    for samples in frames {
        let frame = samples.map(|s| f64::from(s) / 32768.0);
        let coefficients = walsh_haar(frame);
        if walsh_haar(coefficients) != frame {
            return Err(AudioError::Conservation);
        }
        for x in frame {
            time_energy += x * x;
        }
        for (band, c) in bands.iter_mut().zip(coefficients) {
            *band += c * c;
        }
    }
    let haar_energy = bands.iter().sum::<f64>();
    if haar_energy != time_energy {
        return Err(AudioError::Conservation);
    }
    let [
        low_fraction,
        low_mid_fraction,
        high_mid_fraction,
        high_fraction,
    ] = if haar_energy == 0.0 {
        bands
    } else {
        bands.map(|e| e / haar_energy)
    };
    Ok(HaarEnergyProfile {
        low_fraction,
        low_mid_fraction,
        high_mid_fraction,
        high_fraction,
        time_energy,
        haar_energy,
        parseval_defect: 0.0,
        max_reconstruction_error: 0.0,
    })
}

/// Supplied mono samples. No paths, recording handles or device access.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pcm16 {
    /// One to 1,024 frames of four signed samples.
    #[serde(deserialize_with = "crate::input::list::<_, _, MAX_SAMPLES>")]
    pub samples: Vec<i16>,
}

/// Measure energy in each Walsh-Haar band.
pub struct Haar4;

impl Component for Haar4 {
    type State = ();
    type Input = Object<Pcm16>;
    type Output = HaarEnergyProfile;
    type Error = AudioError;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            "lupum.audio.haar4",
            CapabilitySet::EMPTY,
            Limits::new(16, 1 << 17, 32 * 1024)?,
        )
    }

    fn compute(
        _: &(),
        event: Event<'_, Self::Input>,
        work: &mut Work<'_>,
    ) -> Result<Step<(), Self::Output>, AudioError> {
        let Event::Run(Object(pcm)) = event else {
            return Err(AudioError::Control);
        };
        if pcm.samples.len() > MAX_SAMPLES {
            return Err(AudioError::Length);
        }
        work.charge(pcm.samples.len() as u32)
            .map_err(|_| AudioError::Budget)?;
        Ok(Step::new((), analyze_pcm16(&pcm.samples)?))
    }

    fn view(profile: &HaarEnergyProfile, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        frame.metric("Energy", profile.time_energy)?;
        frame.plot(
            "Energy fractions from low to high",
            Plot::Bars,
            &[
                profile.low_fraction,
                profile.low_mid_fraction,
                profile.high_mid_fraction,
                profile.high_fraction,
            ],
        )
    }
}

/// A refused measurement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AudioError {
    /// Empty, partial or excessive frame count.
    Length,
    /// The exact reconstruction or energy check failed.
    Conservation,
    /// No interactive controls.
    Control,
    /// Insufficient scan budget.
    Budget,
}

impl fmt::Display for AudioError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Length => "expected 1 to 1024 complete PCM16 frames",
            Self::Conservation => "inconsistent Walsh-Haar measurement",
            Self::Control => "unexpected control",
            Self::Budget => "insufficient audio budget",
        })
    }
}

impl core::error::Error for AudioError {}
