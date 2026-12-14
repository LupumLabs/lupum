//! Messages carried by the deterministic longevity fabric.

use minerva::kairos::Kairos;
use minerva::metis::{Cut, Declaration, EpochAddress, RawDot};

use super::{Moves, Text};

/// One plane delta carried by either the old-addressed or native lane.
///
/// Text rides boxed so the message enum stays note-sized.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Delta {
    Text(Box<Text>),
    Moves(Moves),
}

/// Everything stations exchange in this model.
///
/// Retirement has no message because the re-foundation boundary is the sweep.
#[derive(Clone, PartialEq, Eq)]
pub(super) enum Note {
    Old {
        generation: u64,
        dots: Vec<RawDot>,
        delta: Delta,
    },
    Native {
        epoch: EpochAddress,
        stamp: Kairos,
        dots: Vec<RawDot>,
        delta: Delta,
    },
    Report {
        generation: u64,
        station: u32,
        cut: Cut,
    },
    Declare {
        declaration: Declaration,
    },
    Confirm {
        generation: u64,
        epoch: EpochAddress,
        station: u32,
        cut: Cut,
    },
    Adoption {
        generation: u64,
        epoch: EpochAddress,
        station: u32,
        counter: u64,
    },
}
