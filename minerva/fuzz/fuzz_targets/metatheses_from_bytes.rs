#![no_main]

//! Fuzz target for the metatheses canonical (v1) frame decoder (S272,
//! ruling R-56): the movement-record codec minted when its first
//! serializing consumer's layout was audited twice in a live worktree
//! (alma transport, rulings R-55 and R-56). This is *standalone decoder
//! coverage*: the whole-buffer parse under adversarial bytes. The
//! composed consumer receive path (authenticated envelope,
//! MAC-before-decode ordering, section extraction, receiver-owned
//! budgets) is the R-8 obligation that waits, with the protocol pin, for
//! alma's landed commit. The proptests
//! `prop_metatheses_from_bytes_never_panics` and
//! `prop_metatheses_truncation_never_panics` guard the same invariants
//! under `cargo test`; this drives them far deeper.
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any
//!   panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded from
//!   (the canonical bijection: byte-equality is value-equality, the R-8
//!   contract an embedding pins).

use libfuzzer_sys::fuzz_target;
use minerva::metis::Metatheses;

fuzz_target!(|data: &[u8]| {
    if let Ok(record) = Metatheses::from_bytes(data) {
        assert_eq!(
            record.to_bytes().as_slice(),
            data,
            "an accepted frame must re-encode identically"
        );
    }
});
