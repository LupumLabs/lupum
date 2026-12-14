#![no_main]

//! Fuzz target for the `DotSet` have-set wire decoder (PRD 0016), the crate's
//! second variable-length, untrusted-input parser (the runs give it a nested,
//! per-station variable count the `VersionVector` frame lacks). The proptest
//! `prop_have_set_from_bytes_never_panics` guards the same invariants under
//! `cargo test`; this drives them far deeper.
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded from (the
//!   canonical bijection: byte-equality is value-equality, PRD 0016).

use libfuzzer_sys::fuzz_target;
use minerva::metis::DotSet;

fuzz_target!(|data: &[u8]| {
    if let Ok(set) = DotSet::from_bytes(data) {
        assert_eq!(
            set.encode_v1()
                .expect("accepted v1 counts remain representable")
                .as_bytes(),
            data,
            "an accepted frame must re-encode identically"
        );
    }
});
