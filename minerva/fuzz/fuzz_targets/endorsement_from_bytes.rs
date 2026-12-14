#![no_main]

//! Fuzz target for the arrival-endorsement frame decoder (S346; PRD 0028
//! R7). Accepted bytes must be the canonical spelling of the decoded
//! boundary and commitment.

use libfuzzer_sys::fuzz_target;
use minerva::metis::Endorsement;

fuzz_target!(|data: &[u8]| {
    if let Ok(record) = Endorsement::from_bytes(data) {
        assert_eq!(
            record.to_bytes().as_slice(),
            data,
            "an accepted frame must re-encode identically"
        );
    }
});
