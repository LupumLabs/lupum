//! The public cut codec door: the PRD 0025 section-4 embedding at the
//! witness level (S389, ruling R-108).

extern crate alloc;

use super::super::support::{arb_vv, dot, vv};
use crate::metis::{Cut, DotSet, HaveSetDecodeError, WireCutError};
use alloc::vec::Vec;
use proptest::prelude::*;

/// A cut over dense per-station prefixes, built through the public floor.
fn dense_cut(pairs: &[(u32, u64)]) -> Cut {
    let mut set = DotSet::new();
    for &(station, count) in pairs {
        for counter in 1..=count {
            assert!(set.insert(dot(station, counter)));
        }
    }
    Cut::floor_of(&set)
}

fn cut_frame(cut: &Cut) -> Vec<u8> {
    cut.encode_v1()
        .expect("the bounded fixture cut is v1-encodable")
        .into_bytes()
}

fn set_frame(set: &DotSet) -> Vec<u8> {
    set.encode_v1()
        .expect("the bounded fixture set is v1-encodable")
        .into_bytes()
}

/// The door adds no wire byte: a cut's embedding is byte-identical to the
/// have-set spelling every record frame and every consumer site already
/// uses.
#[test]
fn test_the_door_speaks_the_record_embedding_byte_for_byte() {
    let witness = dense_cut(&[(1, 3), (4, 1)]);
    let bytes = cut_frame(&witness);
    assert_eq!(bytes, set_frame(&witness.to_have_set()));
    assert_eq!(witness.wire_len(), Ok(bytes.len()));
    assert_eq!(cut_frame(&Cut::bottom()), set_frame(&DotSet::new()));
}

/// A gapped embedding refuses with the receiver-proved evidence: the
/// station whose run breaks and the counter it resumes at.
#[test]
fn test_a_gapped_embedding_refuses_with_its_evidence() {
    let mut gapped = DotSet::new();
    assert!(gapped.insert(dot(1, 1)));
    assert!(gapped.insert(dot(1, 3)));
    assert_eq!(
        Cut::from_prefix(&set_frame(&gapped)),
        Err(WireCutError::Gapped {
            station: 1,
            start: 3
        })
    );
}

/// Every other malformation surfaces through the have-set decoder's own
/// refusal, unchanged in vocabulary.
#[test]
fn test_a_malformed_embedding_refuses_through_the_have_set_error() {
    let whole = cut_frame(&dense_cut(&[(2, 2)]));
    let truncated = Cut::from_prefix(&whole[..whole.len() - 1]);
    assert!(matches!(truncated, Err(WireCutError::HaveSet(_))));
}

/// Builds a one-station have-set frame literal with one exception run.
fn one_run_frame(floor: u64, start: u64, len: u64) -> Vec<u8> {
    let mut frame = Vec::new();
    frame.push(0x01u8);
    frame.extend_from_slice(&1u32.to_be_bytes());
    frame.extend_from_slice(&1u32.to_be_bytes());
    frame.extend_from_slice(&floor.to_be_bytes());
    frame.extend_from_slice(&1u32.to_be_bytes());
    frame.extend_from_slice(&start.to_be_bytes());
    frame.extend_from_slice(&len.to_be_bytes());
    frame
}

/// A malformed run keeps its own have-set refusal even at the door's zero
/// budget: a run adjacent to its floor carries no gap and an overflowing
/// run carries no lawful dots, so neither may impersonate the gap
/// evidence (the review's catch: shape refuses before the budget).
#[test]
fn test_a_malformed_run_is_never_reported_as_a_gap() {
    let adjacent = one_run_frame(1, 2, 1);
    assert_eq!(
        Cut::from_prefix(&adjacent),
        Err(WireCutError::HaveSet(HaveSetDecodeError::NonMaximalRun {
            station: 1,
            start: 2,
        }))
    );

    let overflowing = one_run_frame(0, u64::MAX, 2);
    assert_eq!(
        Cut::from_prefix(&overflowing),
        Err(WireCutError::HaveSet(HaveSetDecodeError::RunOverflow {
            station: 1,
            start: u64::MAX,
            len: 2,
        }))
    );
}

/// The whole-buffer twin accepts exactly one embedding: the canonical
/// bytes round-trip, and one trailing byte refuses through the have-set
/// decoder's own length refusal rather than decoding with a silently
/// ignored tail.
#[test]
fn test_from_bytes_spans_the_buffer_exactly() {
    let witness = dense_cut(&[(1, 2), (3, 1)]);
    assert_eq!(Cut::from_bytes(&cut_frame(&witness)), Ok(witness.clone()));

    let mut trailing = cut_frame(&witness);
    trailing.push(0xEE);
    assert!(matches!(
        Cut::from_bytes(&trailing),
        Err(WireCutError::HaveSet(
            HaveSetDecodeError::UnexpectedLength { .. }
        ))
    ));
}

proptest! {
    /// The embedding round-trips through the door at every generated
    /// coordinate, the unconsumed tail is returned exactly, and the
    /// allocation-free length read agrees with the bytes it predicts.
    #[test]
    fn prop_the_embedding_round_trips_with_the_tail_preserved(
        vector in arb_vv(),
        tail in prop::collection::vec(any::<u8>(), 0..16),
    ) {
        let pairs: Vec<(u32, u64)> = vector.iter().collect();
        let witness = dense_cut(&pairs);
        prop_assert_eq!(witness.as_vector(), &vv(&pairs));

        let bytes = cut_frame(&witness);
        prop_assert_eq!(witness.wire_len(), Ok(bytes.len()));

        let mut framed = bytes;
        framed.extend_from_slice(&tail);
        let (decoded, rest) = Cut::from_prefix(&framed).expect("a canonical embedding decodes");
        prop_assert_eq!(&decoded, &witness);
        prop_assert_eq!(rest, tail.as_slice());
    }
}
