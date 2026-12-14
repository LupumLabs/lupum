#![no_main]

//! Fuzz target for the rhapsody canonical (v2) frame decoder (PRD 0017,
//! sided anchors since PRD 0018), added when the frame's first protocol
//! embedding was observed in a consumer worktree (alma transport v1,
//! ruling R-55). This is *standalone decoder coverage*: the whole-buffer
//! parse under adversarial bytes. The composed consumer receive path
//! (authenticated envelope, MAC-before-decode ordering, section
//! extraction, receiver-owned budgets) is the R-8 obligation that waits,
//! with the protocol pin, for alma's landed commit. The proptests
//! `prop_rhapsody_from_bytes_never_panics` and
//! `prop_rhapsody_truncation_never_panics` guard the same invariants
//! under `cargo test`; this drives them far deeper.
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any
//!   panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded from
//!   (the canonical bijection: byte-equality is value-equality, the R-8
//!   contract the embedding pins).

use libfuzzer_sys::fuzz_target;
use minerva::metis::Rhapsody;

fuzz_target!(|data: &[u8]| {
    if let Ok(store) = Rhapsody::from_bytes(data) {
        let frame = store
            .to_bytes()
            .expect("an accepted frame remains v1-encodable");
        assert_eq!(
            frame.as_slice(),
            data,
            "an accepted frame must re-encode identically"
        );
    }
});
