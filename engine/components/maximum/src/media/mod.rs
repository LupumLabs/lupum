//! Read raster headers and evaluate a discrete visual adaptation model.
//! No file access, image decoding or texture allocation.

mod color;
mod image;
pub use color::{AdaptationPhase, RgbColor, rgb_profile_after};
pub use image::{
    ImageFormat, ImageHeader, ImageHeaderError, KALOS_DISPLAY_MAX_AXIS, KALOS_DISPLAY_MAX_PIXELS,
    KALOS_SHADER_MODES, KalosImageMetadata, image_header,
};

use crate::input::Object;
use alloc::vec::Vec;
use core::fmt;
use lupum::prelude::*;
use serde::{Deserialize, Serialize};

/// Maximum raster prefix, independent of the outer JSON limit.
pub const MAX_HEADER_BYTES: usize = 8192;

/// Inspect the dimension record of an encoded image prefix.
pub struct Header;

/// Apply the discrete Mary model to one RGB stimulus.
pub struct RgbProfile;

/// Encoded PNG, JPEG or WebP prefix.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Prefix {
    /// Raw bytes, without a path or a data URL.
    #[serde(deserialize_with = "crate::input::list::<_, _, MAX_HEADER_BYTES>")]
    pub bytes: Vec<u8>,
}

/// Input to the discrete color model.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stimulus {
    /// Current state.
    #[serde(deserialize_with = "crate::input::name")]
    pub initial_phase: AdaptationPhase,
    /// Supplied red, green and blue channel values.
    pub stimulus: Object<RgbColor>,
    /// Number of transitions to apply.
    pub steps: u8,
}

/// State and matched color after the requested transitions.
#[derive(Deserialize, Serialize)]
pub struct Profile {
    /// Resulting state.
    pub final_phase: AdaptationPhase,
    /// Channel-wise saturated color.
    pub matched_profile: RgbColor,
}

impl Header {
    fn measure(prefix: &Prefix, work: &mut Work<'_>) -> Result<ImageHeader, MediaError> {
        if prefix.bytes.len() > MAX_HEADER_BYTES {
            return Err(MediaError::Prefix);
        }
        work.charge(prefix.bytes.len() as u64)
            .map_err(|_| MediaError::Budget)?;
        let header = image_header(&prefix.bytes)
            .map_err(MediaError::Invalid)?
            .ok_or(MediaError::Unknown)?;
        if !header.image.fits_kalos_decode_budget {
            return Err(MediaError::Pixels);
        }
        Ok(header)
    }
}

measurement!(Header, Object<Prefix>, ImageHeader, MediaError);

impl Operation for Header {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            "lupum.media.image_header",
            CapabilitySet::EMPTY,
            Limits::new(16, 1 << 18, 64 * 1024)?,
        )
    }
}

impl RgbProfile {
    fn measure(input: &Stimulus, _: &mut Work<'_>) -> Result<Profile, MediaError> {
        let (final_phase, matched_profile) =
            rgb_profile_after(input.initial_phase, input.stimulus.0, input.steps);
        Ok(Profile {
            final_phase,
            matched_profile,
        })
    }
}

measurement!(RgbProfile, Object<Stimulus>, Profile, MediaError);

impl Operation for RgbProfile {
    type Input = Self::Action;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            "lupum.media.rgb_profile",
            CapabilitySet::EMPTY,
            Limits::new(16, 32, 1024)?,
        )
    }
}

/// Refusal without an echo of media bytes or user-provided labels.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MediaError {
    /// More than 8 KiB of prefix.
    Prefix,
    /// Unrecognized signature.
    Unknown,
    /// Recognized format without a readable dimension record.
    Invalid(ImageHeaderError),
    /// The advertised raster exceeds the decode budget.
    Pixels,
    /// Insufficient work for this prefix.
    Budget,
}

impl fmt::Display for MediaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Prefix => "image prefix too large",
            Self::Unknown => "unsupported image signature",
            Self::Invalid(error) => return error.fmt(f),
            Self::Pixels => "image exceeds pixel budget",
            Self::Budget => "insufficient inspection budget",
        })
    }
}

impl core::error::Error for MediaError {}
