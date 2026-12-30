use alloc::{format, string::String};
use serde::{Deserialize, Serialize};

/// Three 8-bit RGB channels for a visual stimulus, adaptation gain, or matched color.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RgbColor {
    /// Red channel (`0..=255`).
    pub r: u8,
    /// Green channel (`0..=255`).
    pub g: u8,
    /// Blue channel (`0..=255`).
    pub b: u8,
}

impl RgbColor {
    /// Constructs an RGB color `(r, g, b)`.
    #[must_use]
    pub const fn new(r: u8, g: u8, b: u8) -> Self {
        Self { r, g, b }
    }

    /// Channel-wise saturating addition (`u8::saturating_add`).
    #[must_use]
    pub const fn add_sat(self, gain: Self) -> Self {
        Self {
            r: self.r.saturating_add(gain.r),
            g: self.g.saturating_add(gain.g),
            b: self.b.saturating_add(gain.b),
        }
    }

    /// Uppercase `#RRGGBB` CSS hex representation.
    #[must_use]
    pub fn to_hex(self) -> String {
        format!("#{:02X}{:02X}{:02X}", self.r, self.g, self.b)
    }

    /// L1 Manhattan distance across RGB channels (`0..=765`).
    #[must_use]
    pub const fn l1_distance(self, other: Self) -> u16 {
        self.r.abs_diff(other.r) as u16
            + self.g.abs_diff(other.g) as u16
            + self.b.abs_diff(other.b) as u16
    }

    /// Approximate sRGB perceptual luminance in `[0.0, 1.0]`.
    #[must_use]
    pub fn relative_luminance(self) -> f64 {
        (0.2126 * f64::from(self.r) + 0.7152 * f64::from(self.g) + 0.0722 * f64::from(self.b))
            / 255.0
    }
}

/// Three-phase visual adaptation state (`Bleary -> Adjusting -> Settled`).
#[derive(Clone, Copy, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AdaptationPhase {
    /// Initial phase with zero additive gain.
    Bleary,
    /// Intermediate adaptation phase (`+4, +5, +4`).
    Adjusting,
    /// Absorbing settled phase (`+8, +9, +8`).
    Settled,
}

impl AdaptationPhase {
    /// Advances the phase by one deterministic step (`Settled` is absorbing).
    #[must_use]
    pub const fn advance(self) -> Self {
        match self {
            Self::Bleary => Self::Adjusting,
            Self::Adjusting | Self::Settled => Self::Settled,
        }
    }

    /// Advances the phase by `steps` in `O(1)` without recursion.
    #[must_use]
    pub const fn advance_by(self, steps: u8) -> Self {
        match (self, steps) {
            (s, 0) => s,
            (Self::Bleary, 1) => Self::Adjusting,
            (Self::Bleary, _) => Self::Settled,
            (Self::Adjusting | Self::Settled, _) => Self::Settled,
        }
    }

    /// Fixed additive RGB gain for this adaptation phase.
    #[must_use]
    pub const fn rgb_gain(self) -> RgbColor {
        match self {
            Self::Bleary => RgbColor::new(0, 0, 0),
            Self::Adjusting => RgbColor::new(4, 5, 4),
            Self::Settled => RgbColor::new(8, 9, 8),
        }
    }
}

/// Evaluates the exact perceptual matching coordinate after `steps` adaptation transitions.
#[must_use]
pub const fn rgb_profile_after(
    initial: AdaptationPhase,
    stimulus: RgbColor,
    steps: u8,
) -> (AdaptationPhase, RgbColor) {
    let final_phase = initial.advance_by(steps);
    (final_phase, stimulus.add_sat(final_phase.rgb_gain()))
}
