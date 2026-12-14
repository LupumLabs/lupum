#![no_main]

//! Fuzzes `DotSet` v1 at its first authenticated protocol embedding. Polis
//! possession frames carry a validated exception ceiling, a length-delimited
//! have-set, and a fixed-width signature. Its own target covers the complete
//! authenticated parser; this target keeps Minerva's explicit-budget decode
//! and canonical-byte invariant under the same composition.

use libfuzzer_sys::fuzz_target;
use minerva::metis::{DotSet, HaveSetDecodeBudget};

const HEADER_PREFIX_LEN: usize = 41;
const HEADER_LEN: usize = HEADER_PREFIX_LEN + size_of::<u32>();
const SIGNATURE_LEN: usize = 64;
const MAX_EXCEPTIONS: usize = 256;

fn decode_possession_have_set(
    bytes: &[u8],
) -> Option<(&[u8], Result<DotSet, minerva::metis::HaveSetDecodeError>)> {
    let encoded_len = bytes.get(HEADER_PREFIX_LEN..HEADER_LEN)?;
    let have_len = usize::try_from(u32::from_be_bytes(encoded_len.try_into().ok()?)).ok()?;
    let expected = HEADER_LEN
        .checked_add(have_len)?
        .checked_add(SIGNATURE_LEN)?;
    if expected != bytes.len() {
        return None;
    }
    let have_bytes = &bytes[HEADER_LEN..HEADER_LEN + have_len];
    Some((
        have_bytes,
        DotSet::from_bytes_with_budget(
            have_bytes,
            HaveSetDecodeBudget::new(MAX_EXCEPTIONS),
        ),
    ))
}

fn structured_envelope(data: &[u8]) -> (Vec<u8>, DotSet) {
    let mut set = DotSet::new();
    for record in data.chunks_exact(12).take(32) {
        let station = u32::from_be_bytes(record[..4].try_into().expect("chunk is exact"));
        let raw = u64::from_be_bytes(record[4..].try_into().expect("chunk is exact"));
        // A zero counter is not a dot (ruling R-91), so it is skipped here
        // exactly as `insert` used to refuse it: the identity type carries
        // the law the door used to re-check.
        if let Ok(dot) = minerva::metis::Dot::try_from((station, raw)) {
            let _ = set.insert(dot);
        }
    }
    let have_bytes = set
        .encode_v1()
        .expect("the bounded structured set is v1-encodable")
        .into_bytes();
    let mut envelope = vec![0; HEADER_LEN];
    envelope[..4].copy_from_slice(b"PLSP");
    envelope[4] = 1;
    envelope[5] = 1;
    envelope[HEADER_PREFIX_LEN..HEADER_LEN].copy_from_slice(
        &u32::try_from(have_bytes.len())
            .expect("bounded structured frame length fits")
            .to_be_bytes(),
    );
    envelope.extend_from_slice(&have_bytes);
    envelope.resize(envelope.len() + SIGNATURE_LEN, 0);
    (envelope, set)
}

fuzz_target!(|data: &[u8]| {
    if let Some((have_bytes, Ok(set))) = decode_possession_have_set(data) {
        assert_eq!(
            set.encode_v1()
                .expect("accepted v1 counts remain representable")
                .as_bytes(),
            have_bytes,
            "an accepted embedded have-set must re-encode identically"
        );
    }

    let (envelope, expected) = structured_envelope(data);
    let (have_bytes, decoded) =
        decode_possession_have_set(&envelope).expect("structured outer length is exact");
    assert_eq!(decoded, Ok(expected));
    assert_eq!(
        decoded
            .expect("structured set stays within the receiver budget")
            .encode_v1()
            .expect("decoded v1 counts remain representable")
            .into_bytes(),
        have_bytes,
    );
});
