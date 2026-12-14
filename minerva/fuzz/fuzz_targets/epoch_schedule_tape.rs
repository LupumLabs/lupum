#![no_main]

//! Coverage-guided fuzzing of the *epoch protocol itself* (PRD 0024): the
//! fleet's schedule tape, driven by libFuzzer instead of proptest.
//!
//! Every other target here fuzzes a parser or a store kernel. This one
//! fuzzes a protocol: the input is read as an op tape over a fresh
//! three-replica fleet composed entirely from shipped parts (causal pairs,
//! `Stability`, `Epochs`, the stratum, the shadow, the native `EpochGate`,
//! the seal), with declarations racing undelivered traffic, accumulating
//! severance, and members crashing between rounds. After the tape the
//! fleet heals, drains, and must satisfy the charter's fleet-wide laws:
//! one generation, one lineage, one seal record, one pair state,
//! byte-identical frames, and quiescence (no open window, no parked note).
//!
//! # Why this target holds no harness of its own
//!
//! The codec targets each carry a small copy of the shape they drive,
//! which is right at their scale. The fleet's replica recipe alone runs
//! past two thousand lines, so a copy would be a fork that drifts from
//! the tree it defends (ruling R-71's scope discipline). The lawful path the
//! ruling reserved, and S331 took, is a build-cfg-gated exposure:
//! cargo-fuzz sets `--cfg fuzzing` for the whole build, which is what
//! makes `minerva::metis::fuzz_harness` exist. It is not a feature, so no
//! consumer can turn it on, and it is absent from every ordinary build.
//!
//! # The addressed arm
//!
//! The bytes are read from both ends: ops from the front, one delivery
//! address per delivery from the back. The address indexes the deliverable
//! envelope set directly, so the mutator steers *which* note moves as well
//! as *when*, which is precisely the adversariality the seeded in-tree arm
//! samples rather than drives. The proptest twin
//! (`any_addressed_tape_heals_drains_and_converges`) gates the same door
//! under `cargo test`.
//!
//! Run: `cargo fuzz run epoch_schedule_tape -- -max_len=256
//! -max_total_time=300`. A failure's artifact is the tape verbatim: paste
//! it into a directed pin in `src/metis/tests/fleet/tape.rs` beside the
//! S289 catches.

use libfuzzer_sys::fuzz_target;

fuzz_target!(|tape: &[u8]| {
    minerva::metis::fuzz_harness::epoch_schedule_tape(tape);
});
