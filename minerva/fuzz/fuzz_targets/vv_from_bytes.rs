#![no_main]

//! Fuzz target for the `VersionVector` wire decoder (PRD 0007), the crate's first
//! variable-length, untrusted-input parser. The proptest `prop_vv_from_bytes_never_panics`
//! guards the same invariants under `cargo test`; this drives them far deeper.
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded from (the
//!   canonical bijection: byte-equality is value-equality, PRD 0007 R2).

use libfuzzer_sys::fuzz_target;
use minerva::metis::{VersionVector, VersionVectorEncodeError};

fuzz_target!(|data: &[u8]| {
    if let Ok(vector) = VersionVector::from_bytes(data) {
        match vector.to_bytes() {
            Ok(bytes) => assert_eq!(
                bytes.as_slice(),
                data,
                "an accepted frame must re-encode identically"
            ),
            // Allocator refusal is an operational outcome, not a codec fact.
            Err(VersionVectorEncodeError::ReservationFailed { .. }) => {}
            Err(error) => panic!("a decoded frame stays representable: {error}"),
        }
    }
});
