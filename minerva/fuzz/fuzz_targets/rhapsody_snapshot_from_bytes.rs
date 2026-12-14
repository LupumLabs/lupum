#![no_main]

//! Fuzz target for the `Rhapsody` snapshot wire decoder (PRD 0023), the
//! run-compressed sibling codec: the crate's deepest untrusted-input parser
//! (three variable-length sections, a rank-step expansion, a merged-order
//! walk, and the have-set suffix). The shaped refusal suite and the
//! round-trip properties guard the same invariants under `cargo test`; this
//! drives them far deeper (R-8 prong 2: coverage at the composed
//! adversarial path).
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any
//!   panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded from
//!   (the canonical bijection: the maximal-chain factoring is the value's
//!   only spelling), and
//! * an accepted snapshot round-trips through the canonical v2 frame to an
//!   equal store (the two sibling codecs speak one value space).

use libfuzzer_sys::fuzz_target;
use minerva::metis::Rhapsody;

fuzz_target!(|data: &[u8]| {
    if let Ok(rhapsody) = Rhapsody::from_snapshot_bytes(data) {
        let snapshot = rhapsody
            .to_snapshot_bytes()
            .expect("an accepted snapshot remains v1-encodable");
        assert_eq!(
            snapshot.as_slice(),
            data,
            "an accepted snapshot must re-encode identically"
        );
        let v2 = rhapsody
            .to_bytes()
            .expect("an accepted snapshot remains v1-encodable");
        let through_v2 = Rhapsody::from_bytes(&v2).expect("the v2 sibling round-trips");
        assert_eq!(
            through_v2, rhapsody,
            "the sibling codecs must agree on the value"
        );
    }
});
