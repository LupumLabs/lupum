//! A concrete callback with an independently checkable state footprint.

use super::delivery::{self, Callback};
use super::protocol::{Event, Pending, Slot};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Recorder {
    pub allowed: bool,
    pub previous: u32,
    pub latest: u32,
}

impl Callback<u32> for Recorder {
    fn invoke(&mut self, state: &mut u32, value: u32) {
        self.previous = self.latest;
        self.latest = value;
        if self.allowed {
            *state = value;
        }
    }
}

pub fn record_next(
    slot: Slot,
    queued: &mut Option<Event>,
    owner: u32,
    state: &mut u32,
    recorder: &mut Recorder,
) -> Result<(), Pending> {
    delivery::deliver(slot, queued, owner, state, recorder)
}
