//! Transport preserves data and leaves semantic acceptance to replay.

use belle::certificate::{DecodeErrorKind, MAX_BYTES, decode};
use proptest::prelude::*;

const CANONICAL: &[u8] = b"ISSY\x01\x02\x14(param (fsuc fzero))\x00\x01\x00\x01";

fn packet(arity: u8, quotation: &[u8], outcomes: [bool; 4]) -> Vec<u8> {
    let mut bytes = vec![b'I', b'S', b'S', b'Y', 1, arity, quotation.len() as u8];
    bytes.extend_from_slice(quotation);
    bytes.extend(outcomes.map(u8::from));
    bytes
}

#[test]
fn selected_subject_retains_borrowed_bytes_and_ordered_outcomes() {
    let candidate = decode(CANONICAL).unwrap();
    assert_eq!(candidate.arity(), 2);
    assert_eq!(candidate.quotation(), b"(param (fsuc fzero))");
    assert_eq!(candidate.quotation().as_ptr(), CANONICAL[7..].as_ptr());
    for first in [false, true] {
        for second in [false, true] {
            assert_eq!(candidate.outcomes().get(first, second), second);
        }
    }
}

#[test]
fn framing_does_not_certify_programs_or_outputs() {
    let raw = packet(255, b"untrusted program", [true, false, true, false]);
    let candidate = decode(&raw).unwrap();
    assert_eq!(candidate.arity(), 255);
    assert_eq!(candidate.quotation(), b"untrusted program");
    assert!(candidate.outcomes().get(false, false));
    assert!(!candidate.outcomes().get(false, true));
    assert!(decode(&packet(0, b"", [false; 4])).is_ok());
}

#[test]
fn incomplete_and_extended_packets_are_refused() {
    for length in 0..CANONICAL.len() {
        let error = decode(&CANONICAL[..length]).unwrap_err();
        assert_eq!(error.kind(), DecodeErrorKind::Truncated);
        assert_eq!(error.offset(), length);
    }
    let mut raw = CANONICAL.to_vec();
    raw.push(0);
    let error = decode(&raw).unwrap_err();
    assert_eq!(error.kind(), DecodeErrorKind::TrailingInput);
    assert_eq!(error.offset(), CANONICAL.len());
}

#[test]
fn rejects_unknown_versions_non_boolean_outcomes_and_overruns() {
    for position in 0..4 {
        let mut raw = CANONICAL.to_vec();
        raw[position] = 0;
        let error = decode(&raw).unwrap_err();
        assert_eq!(error.kind(), DecodeErrorKind::Magic);
        assert_eq!(error.offset(), 0);
    }
    for version in 0..=u8::MAX {
        if version != 1 {
            let mut raw = CANONICAL.to_vec();
            raw[4] = version;
            let error = decode(&raw).unwrap_err();
            assert_eq!(error.kind(), DecodeErrorKind::Version);
            assert_eq!(error.offset(), 4);
        }
    }
    for position in CANONICAL.len() - 4..CANONICAL.len() {
        for invalid in 2..=u8::MAX {
            let mut raw = CANONICAL.to_vec();
            raw[position] = invalid;
            let error = decode(&raw).unwrap_err();
            assert_eq!(error.kind(), DecodeErrorKind::Boolean);
            assert_eq!(error.offset(), position);
        }
    }
    let maximum = packet(2, &[b' '; 255], [false; 4]);
    assert_eq!(maximum.len(), MAX_BYTES);
    assert!(decode(&maximum).is_ok());
    let error = decode(&[0; MAX_BYTES + 1]).unwrap_err();
    assert_eq!(error.kind(), DecodeErrorKind::ByteLimit);
    assert_eq!(error.offset(), 0);
}

#[test]
fn refusal_precedence_is_stable_for_competing_errors() {
    let assert_refused = |bytes: &[u8], kind, offset| {
        let error = decode(bytes).unwrap_err();
        assert_eq!(error.kind(), kind);
        assert_eq!(error.offset(), offset);
    };
    let mut bytes = vec![0; MAX_BYTES + 1];
    assert_refused(&bytes, DecodeErrorKind::ByteLimit, 0);
    bytes.truncate(6);
    assert_refused(&bytes, DecodeErrorKind::Truncated, 6);
    bytes = CANONICAL.to_vec();
    bytes[0] = 0;
    bytes[4] = 0;
    bytes[6] = 255;
    assert_refused(&bytes, DecodeErrorKind::Magic, 0);
    bytes[0] = b'I';
    assert_refused(&bytes, DecodeErrorKind::Version, 4);
    bytes[4] = 1;
    assert_refused(&bytes, DecodeErrorKind::Truncated, CANONICAL.len());
    bytes[6] = 20;
    bytes[27] = 2;
    bytes.push(0);
    assert_refused(&bytes, DecodeErrorKind::TrailingInput, CANONICAL.len());
    bytes.pop();
    bytes[28] = 2;
    assert_refused(&bytes, DecodeErrorKind::Boolean, 27);
}

proptest! {
    #[test]
    fn every_well_framed_packet_round_trips(
        arity in any::<u8>(),
        quotation in prop::collection::vec(any::<u8>(), 0..=255),
        outcomes in any::<[bool; 4]>(),
    ) {
        let bytes = packet(arity, &quotation, outcomes);
        let original = bytes.clone();
        let decoded = decode(&bytes).unwrap();
        prop_assert_eq!(decoded.arity(), usize::from(arity));
        prop_assert_eq!(decoded.quotation(), quotation);
        for (index, (first, second)) in [(false, false), (false, true), (true, false), (true, true)].into_iter().enumerate() {
            prop_assert_eq!(decoded.outcomes().get(first, second), outcomes[index]);
        }
        prop_assert_eq!(bytes, original);
    }

    #[test]
    fn the_first_invalid_outcome_precedes_later_outcomes_but_not_packet_length(
        arity in any::<u8>(),
        quotation in prop::collection::vec(any::<u8>(), 0..=255),
        outcomes in any::<[bool; 4]>(),
        position in 0_usize..4,
        invalid in 2_u8..=255,
    ) {
        let mut bytes = packet(arity, &quotation, outcomes);
        let length = bytes.len();
        let offset = length - 4 + position;
        bytes[offset..].fill(invalid);
        let error = decode(&bytes).unwrap_err();
        prop_assert_eq!(error.kind(), DecodeErrorKind::Boolean);
        prop_assert_eq!(error.offset(), offset);

        bytes.push(0);
        let error = decode(&bytes).unwrap_err();
        let (kind, offset) = if length == MAX_BYTES {
            (DecodeErrorKind::ByteLimit, 0)
        } else {
            (DecodeErrorKind::TrailingInput, length)
        };
        prop_assert_eq!(error.kind(), kind);
        prop_assert_eq!(error.offset(), offset);
    }

    #[test]
    fn declared_lengths_report_the_exact_mismatch(
        arity in any::<u8>(),
        quotation in prop::collection::vec(any::<u8>(), 0..=255),
        outcomes in any::<[bool; 4]>(),
        declared in any::<u8>(),
    ) {
        let declared_length = usize::from(declared);
        prop_assume!(declared_length != quotation.len());
        let mut bytes = packet(arity, &quotation, outcomes);
        bytes[6] = declared;
        let (kind, offset) = if quotation.len() < declared_length {
            (DecodeErrorKind::Truncated, bytes.len())
        } else {
            (DecodeErrorKind::TrailingInput, declared_length + 11)
        };
        let error = decode(&bytes).unwrap_err();
        prop_assert_eq!(error.kind(), kind);
        prop_assert_eq!(error.offset(), offset);
    }

    #[test]
    fn arbitrary_packets_have_bounded_total_admission(bytes in prop::collection::vec(any::<u8>(), 0..=512)) {
        let original = bytes.clone();
        match decode(&bytes) {
            Ok(candidate) => {
                let outcomes = candidate.outcomes();
                let encoded = packet(candidate.arity() as u8, candidate.quotation(), [
                    outcomes.get(false, false), outcomes.get(false, true),
                    outcomes.get(true, false), outcomes.get(true, true),
                ]);
                prop_assert_eq!(&bytes, &encoded);
                prop_assert!(bytes.len() <= MAX_BYTES);
            }
            Err(error) => {
                prop_assert!(error.offset() <= bytes.len().min(MAX_BYTES));
            }
        }
        prop_assert_eq!(bytes, original);
    }
}
