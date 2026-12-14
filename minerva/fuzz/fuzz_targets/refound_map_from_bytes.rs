#![no_main]

//! Fuzz target for the refound-map canonical (v1) frame decoder (S278,
//! ruling R-60): the rename-map commitment's byte carrier, minted as the
//! minerva-owned precondition of the S274 lineage recipe (the S275
//! state-identity intake's one standing obligation). The frame is a
//! digest preimage by design, so the canonical bijection is the whole
//! contract: byte identity must be value identity under every
//! adversarial input. The proptests
//! `prop_refound_map_from_bytes_never_panics` and
//! `prop_refound_map_truncation_never_panics` guard the same invariants
//! under `cargo test`; this drives them far deeper.
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any
//!   panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded from
//!   (the canonical bijection: byte-equality is value-equality, the R-8
//!   contract a lineage digest relies on).

use libfuzzer_sys::fuzz_target;
use minerva::metis::RefoundMap;

fuzz_target!(|data: &[u8]| {
    if let Ok(map) = RefoundMap::from_bytes(data) {
        assert_eq!(
            map.to_bytes().as_slice(),
            data,
            "an accepted frame must re-encode identically"
        );
    }
});
