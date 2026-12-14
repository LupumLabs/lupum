#![no_main]

//! Fuzz target for the epoch-ledger snapshot decoder (S273, ruling
//! R-57): the canonical persistence frame for the epoch lifecycle
//! machine, minted for alma's stage-3 crash-and-reconnect inventory.
//! This is *standalone decoder coverage*: the whole-buffer parse under
//! adversarial bytes, driven under a fixed generous budget so the
//! structural, canonical-form, and machine-invariant refusals are all
//! reachable. The composed consumer path (authenticated checkpoint
//! records, MAC-before-decode ordering, receiver-owned budgets) is the
//! R-8 obligation that rides alma's checkpoint wrapper when it lands.
//! The proptests `prop_epoch_ledger_from_bytes_never_panics` and
//! `prop_epoch_ledger_truncation_never_panics` guard the same
//! invariants under `cargo test`; this drives them far deeper.
//!
//! Invariants asserted on every input:
//! * decode never panics on arbitrary bytes (the harness catches any
//!   panic), and
//! * an accepted frame re-encodes to the exact bytes it was decoded
//!   from (the canonical bijection: byte-equality is value-equality).

use libfuzzer_sys::fuzz_target;
use minerva::metis::{
    EpochLedgerDecodeBudget, EpochLedgerEncodeError, EpochLedgerSnapshot, VersionVectorEncodeError,
};

fuzz_target!(|data: &[u8]| {
    let budget = EpochLedgerDecodeBudget::new(64, 64, 64, 4096, 64);
    if let Ok(snapshot) = EpochLedgerSnapshot::from_bytes(data, budget) {
        match snapshot.to_bytes() {
            Ok(bytes) => assert_eq!(
                bytes.as_slice(),
                data,
                "an accepted frame must re-encode identically"
            ),
            // Allocator refusal, outer or nested, is an operational outcome,
            // not a codec fact.
            Err(EpochLedgerEncodeError::ReservationFailed { .. })
            | Err(EpochLedgerEncodeError::Vector {
                source: VersionVectorEncodeError::ReservationFailed { .. },
                ..
            }) => {}
            Err(error) => panic!("a decoded snapshot stays representable: {error}"),
        }
    }
});
