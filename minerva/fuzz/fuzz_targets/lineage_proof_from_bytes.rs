#![no_main]

//! Fuzz target for the lineage-proof lifecycle frame decoder (S284; PRD 0025
//! section 6, the kind-9 payload). The frame family's decoded forms are
//! report records and its canonical bijection is protocol contract
//! (R-8), so byte identity must be value identity under every
//! adversarial input. The lifecycle wire property suite guards the same
//! invariants under `cargo test`; this drives them far deeper.
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any
//!   panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded
//!   from (the canonical bijection, PRD 0025 requirement R5).

use libfuzzer_sys::fuzz_target;
use minerva::metis::LineageProofRecord;

fuzz_target!(|data: &[u8]| {
    if let Ok(record) = LineageProofRecord::from_bytes(data) {
        assert_eq!(
            record
                .to_bytes()
                .expect("accepted v1 counts remain representable")
                .as_slice(),
            data,
            "an accepted frame must re-encode identically"
        );
    }
});
