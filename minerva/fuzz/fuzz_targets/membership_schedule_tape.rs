#![no_main]

//! Coverage-guided fuzzing of recorded-membership schedules (PRD 0028/0029).
//!
//! This is a sibling of `epoch_schedule_tape`, not an in-place alphabet
//! change: existing epoch tapes remain byte-identical reproducers. The
//! membership alphabet adds partial arrival rounds and departure
//! attestations, installs admitted joiners through the shipped bootstrap
//! carriage, and keeps crashes, partitions, and addressed delivery in the
//! schedule. The closing laws require the surviving fleet to converge and
//! quiesce with every installed admission on every roster and every
//! completed eviction attested everywhere. Each tape runs unchanged through
//! both the crash-only and content-bound recorded-eviction interpreters.
//!
//! Run: `cargo fuzz run membership_schedule_tape -- -max_len=256
//! -max_total_time=300`.

use libfuzzer_sys::fuzz_target;

fuzz_target!(|tape: &[u8]| {
    minerva::metis::fuzz_harness::membership_schedule_tape(tape);
});
