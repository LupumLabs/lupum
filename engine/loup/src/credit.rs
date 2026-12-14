//! Fluvio-inspired dual-lane credit flow control and hysteresis mode switching.
//!
//! Guarantees control-lane non-starvation and hysteresis anti-oscillation.

use core::fmt;

use crate::ids::{Offset, SubscriberId};

/// Flow-control lane distinguishing bulk payload traffic from control frames.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lane {
    /// Bulk data frames (model response chunks, episode payloads, log replay).
    Data,
    /// Control frames (`Cancel`, `LeaseRenew`, `Heartbeat`, `Fence`, `CreditGrant`).
    Control,
}

/// Delivery mode for a partition subscriber.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeliveryMode {
    /// Subscriber tracks the live hot tail directly in memory.
    LivePush,
    /// Subscriber fell behind `high_lag` and replays sequentially from cold storage
    /// until its lag drops to or below `low_lag`.
    ColdReplay,
}

/// Errors returned by credit accounting or hysteresis configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CreditError {
    /// Hysteresis configuration violated strict band separation `low_lag < high_lag`.
    InvalidHysteresisBand {
        /// Configured low watermark.
        low_lag: u64,
        /// Configured high watermark.
        high_lag: u64,
    },
    /// Dual-lane credit pool requires `max_control >= 1` so control cannot be permanently starved.
    ZeroControlCapacity,
    /// Requested lane had zero available credits.
    Exhausted {
        /// Lane that ran out of credits.
        lane: Lane,
    },
    /// Attempted to advance a subscriber past the committed tail.
    OffsetPastTail {
        /// Subscriber target offset.
        next_offset: Offset,
        /// Current committed partition tail.
        tail_offset: Offset,
    },
}

impl fmt::Display for CreditError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidHysteresisBand { low_lag, high_lag } => write!(
                f,
                "invalid hysteresis band: low_lag ({low_lag}) must be strictly less than high_lag ({high_lag})"
            ),
            Self::ZeroControlCapacity => {
                f.write_str("dual-lane credit pool requires max_control >= 1")
            }
            Self::Exhausted { lane } => write!(f, "{lane:?} credit lane exhausted"),
            Self::OffsetPastTail {
                next_offset,
                tail_offset,
            } => write!(
                f,
                "subscriber offset {next_offset} exceeds committed tail {tail_offset}"
            ),
        }
    }
}

impl core::error::Error for CreditError {}

/// Strictly separated watermarks preventing `LivePush <-> ColdReplay` thrashing.
///
/// Invariant enforced at construction: `low_lag < high_lag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HysteresisWatermarks {
    low_lag: u64,
    high_lag: u64,
}

impl HysteresisWatermarks {
    /// Constructs a hysteresis band enforcing `low_lag < high_lag`.
    pub const fn new(low_lag: u64, high_lag: u64) -> Result<Self, CreditError> {
        if low_lag >= high_lag {
            return Err(CreditError::InvalidHysteresisBand { low_lag, high_lag });
        }
        Ok(Self { low_lag, high_lag })
    }

    /// Lag threshold at or below which `ColdReplay` catches up to `LivePush`.
    pub const fn low_lag(self) -> u64 {
        self.low_lag
    }

    /// Lag threshold at or above which `LivePush` falls back to `ColdReplay`.
    pub const fn high_lag(self) -> u64 {
        self.high_lag
    }

    /// Strict hysteresis width `high_lag - low_lag >= 1`.
    pub const fn band_width(self) -> u64 {
        self.high_lag - self.low_lag
    }

    /// Deterministic next delivery mode given the current mode and lag `tail - next_offset`.
    pub const fn transition(self, current: DeliveryMode, lag: u64) -> DeliveryMode {
        match current {
            DeliveryMode::LivePush => {
                if lag >= self.high_lag {
                    DeliveryMode::ColdReplay
                } else {
                    DeliveryMode::LivePush
                }
            }
            DeliveryMode::ColdReplay => {
                if lag <= self.low_lag {
                    DeliveryMode::LivePush
                } else {
                    DeliveryMode::ColdReplay
                }
            }
        }
    }
}

/// Separate data and control credit pools guaranteeing control non-starvation.
///
/// Invariant: `data_credits <= max_data`, `control_credits <= max_control`, `max_control >= 1`.
/// Consuming data credits never mutates `control_credits`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DualLaneCredits {
    data_credits: u32,
    control_credits: u32,
    max_data: u32,
    max_control: u32,
}

impl DualLaneCredits {
    /// Creates a full credit pool with strict control-lane reservation (`max_control >= 1`).
    pub const fn new(max_data: u32, max_control: u32) -> Result<Self, CreditError> {
        if max_control == 0 {
            return Err(CreditError::ZeroControlCapacity);
        }
        Ok(Self {
            data_credits: max_data,
            control_credits: max_control,
            max_data,
            max_control,
        })
    }

    /// Available data-lane credits.
    pub const fn data_credits(self) -> u32 {
        self.data_credits
    }

    /// Available control-lane credits.
    pub const fn control_credits(self) -> u32 {
        self.control_credits
    }

    /// Configured data-lane ceiling.
    pub const fn max_data(self) -> u32 {
        self.max_data
    }

    /// Configured control-lane ceiling.
    pub const fn max_control(self) -> u32 {
        self.max_control
    }

    /// Consumes one credit from `lane` without touching the opposite lane.
    pub fn consume(&mut self, lane: Lane) -> Result<(), CreditError> {
        match lane {
            Lane::Data => {
                if self.data_credits == 0 {
                    return Err(CreditError::Exhausted { lane: Lane::Data });
                }
                self.data_credits -= 1;
                Ok(())
            }
            Lane::Control => {
                if self.control_credits == 0 {
                    return Err(CreditError::Exhausted {
                        lane: Lane::Control,
                    });
                }
                self.control_credits -= 1;
                Ok(())
            }
        }
    }

    /// Replenishes credits on `lane`, clamping deterministically at the configured ceiling.
    pub fn grant(&mut self, lane: Lane, amount: u32) {
        match lane {
            Lane::Data => {
                self.data_credits = self.data_credits.saturating_add(amount).min(self.max_data);
            }
            Lane::Control => {
                self.control_credits = self
                    .control_credits
                    .saturating_add(amount)
                    .min(self.max_control);
            }
        }
    }
}

/// Per-subscriber cursor and dual-lane flow-control state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubscriberState {
    /// Subscriber identifier.
    pub id: SubscriberId,
    /// Next partition offset expected by this subscriber.
    pub next_offset: Offset,
    /// Active delivery mode governed by [`HysteresisWatermarks`].
    pub mode: DeliveryMode,
    /// Separate data and control flow-control credits.
    pub credits: DualLaneCredits,
}

impl SubscriberState {
    /// Registers a subscriber starting at `start_offset` with initial mode derived from lag.
    pub const fn new(
        id: SubscriberId,
        start_offset: Offset,
        tail_offset: Offset,
        watermarks: HysteresisWatermarks,
        credits: DualLaneCredits,
    ) -> Result<Self, CreditError> {
        if start_offset.0 > tail_offset.0 {
            return Err(CreditError::OffsetPastTail {
                next_offset: start_offset,
                tail_offset,
            });
        }
        let lag = tail_offset.0 - start_offset.0;
        let mode = if lag >= watermarks.high_lag() {
            DeliveryMode::ColdReplay
        } else {
            DeliveryMode::LivePush
        };
        Ok(Self {
            id,
            next_offset: start_offset,
            mode,
            credits,
        })
    }

    /// Recomputes delivery mode after tail advancement or subscriber progress.
    pub fn refresh_mode(&mut self, tail_offset: Offset, watermarks: HysteresisWatermarks) {
        let lag = tail_offset.0.saturating_sub(self.next_offset.0);
        self.mode = watermarks.transition(self.mode, lag);
    }
}
