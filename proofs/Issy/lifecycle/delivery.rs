//! Consumption precedes invocation; refusal preserves callback and owner state.

use super::protocol::{self, Event, Pending, Slot};

pub trait Callback<S> {
    fn invoke(&mut self, state: &mut S, value: u32);
}

impl<S, F: FnMut(&mut S, u32)> Callback<S> for F {
    fn invoke(&mut self, state: &mut S, value: u32) {
        self(state, value);
    }
}

pub fn deliver<S, F: Callback<S>>(
    slot: Slot,
    queued: &mut Option<Event>,
    owner: u32,
    state: &mut S,
    callback: &mut F,
) -> Result<(), Pending> {
    let event = protocol::take(slot, queued, owner)?;
    callback.invoke(state, event.value);
    Ok(())
}
