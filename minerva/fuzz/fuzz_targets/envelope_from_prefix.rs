#![no_main]

//! Fuzz target for the PRD 0007 `Event` envelope composition, the crate's documented
//! decode recipe: the fixed 17-byte `Kairos` frame, then `VersionVector::from_prefix`
//! over the remainder, with the unconsumed tail handed back as the caller's payload.
//!
//! `vv_from_bytes` drives the whole-buffer vector decoder; this target drives the
//! *prefix seam* under an adversarial tail, which is the shape a wire protocol feeds
//! it. Since `pinax`'s anti-entropy session v1 (its S57), that is no longer
//! hypothetical: `from_prefix` splits a vector frame off the head of every session
//! body, and the stamp frame rides inside every carried event, so both parsers face
//! network bytes, not just durable ones.
//!
//! Invariants asserted on every input:
//! * neither decode panics on arbitrary bytes,
//! * an accepted stamp or vector re-encodes to the exact bytes it consumed (byte
//!   identity, the property signature preimages and protocol frames rely on), and
//! * the tail returned by `from_prefix` is exactly the unconsumed suffix, untouched.

use libfuzzer_sys::fuzz_target;
use minerva::kairos::{KAIROS_WIRE_LEN, Kairos};
use minerva::metis::{VersionVector, VersionVectorEncodeError};

fuzz_target!(|data: &[u8]| {
    let Some(stamp_bytes) = data.get(..KAIROS_WIRE_LEN) else {
        // Too short for the composition to begin; the vector parser must still be
        // panic-free over the whole input.
        let _ = VersionVector::from_prefix(data);
        return;
    };
    if let Ok(stamp) = Kairos::from_bytes(stamp_bytes) {
        assert_eq!(
            stamp.to_bytes().as_slice(),
            stamp_bytes,
            "an accepted stamp frame must re-encode identically"
        );
    }
    // Run the vector decode whether or not the stamp was valid: a real decoder
    // bails first, but the parser's guarantees must not depend on that.
    if let Ok((vector, tail)) = VersionVector::from_prefix(&data[KAIROS_WIRE_LEN..]) {
        let end = data.len() - tail.len();
        match vector.to_bytes() {
            Ok(bytes) => assert_eq!(
                bytes.as_slice(),
                &data[KAIROS_WIRE_LEN..end],
                "an accepted vector prefix must re-encode identically"
            ),
            // Allocator refusal is an operational outcome, not a codec fact.
            Err(VersionVectorEncodeError::ReservationFailed { .. }) => {}
            Err(error) => panic!("a decoded prefix stays representable: {error}"),
        }
        assert_eq!(tail, &data[end..], "the tail must be the untouched suffix");
    }
});
