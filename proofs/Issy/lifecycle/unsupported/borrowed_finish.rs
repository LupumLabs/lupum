#![no_std]

#[path = "../lease.rs"]
pub mod lease;
#[path = "../protocol.rs"]
pub mod protocol;
#[path = "../release.rs"]
pub mod release;

pub fn borrowed_finish(
    slot: &mut protocol::Slot,
    owner: u32,
    state: u32,
    target: &mut u32,
    ready: bool,
) -> u32 {
    match release::finish(slot, owner, state, lease::CellLease::new(target, ready)) {
        release::Finish::Released(state)
        | release::Finish::Retryable(state, _)
        | release::Finish::Uncertain(state, _)
        | release::Finish::ReservationMismatch(state, _) => state,
    }
}
