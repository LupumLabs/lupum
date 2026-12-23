//! Portable snapshot format, admission and merge contracts.

use std::collections::BTreeMap;

use minerva::kairos::Kairos;
use minerva::metis::{Anchor, Dot, Locus, Rhapsody, SnapshotDecodeError};
use proptest::prelude::*;
use rhapsode::{DocumentId, Error, FrameError, Limits, Rhapsode, Snapshot, Writer};

const DOCUMENT: DocumentId = DocumentId(0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f);
const LIMITS: Limits = Limits::at_most(128);
const SEQUENCE: usize = 8 + 16 + 4;
const ROW: usize = 4 + 8 + 4;

fn replica(station: u32, text: &str) -> Rhapsode {
    let mut replica = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(station), LIMITS);
    replica.insert(0, text).unwrap();
    replica
}

fn capacity(limit: usize, required: usize) -> FrameError {
    FrameError::Invalid(Error::Capacity { limit, required })
}

// Independently seal edited payloads to reach the structural checks.
fn seal(mut payload: Vec<u8>) -> Vec<u8> {
    let mut crc = u32::MAX;
    for &byte in &payload {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            crc = (crc >> 1) ^ if crc & 1 != 0 { 0xedb8_8320 } else { 0 };
        }
    }
    payload.extend_from_slice(&(!crc).to_be_bytes());
    payload
}

fn payload(snapshot: &Snapshot) -> Vec<u8> {
    let mut bytes = snapshot.to_bytes().unwrap();
    bytes.truncate(bytes.len() - 4);
    bytes
}

#[test]
fn empty_v1_frame_at_zero_capacity() {
    let bytes = b"RHAPSNP\x01\
        \x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\
        \x00\x00\x00\x0e\x01\0\0\0\0\0\0\0\0\x01\0\0\0\0\
        \0\0\0\0\x52\xed\x8d\x78";
    let empty = replica(0, "").into_snapshot();
    assert_eq!(empty.to_bytes().unwrap(), bytes);
    assert_eq!(Snapshot::from_bytes(bytes, Limits::at_most(0)), Ok(empty));
    assert_eq!(Snapshot::MAX_BYTES, 90_000_050);
}

#[test]
fn snapshots_admit_only_ranks_a_writer_could_assign() {
    let [first, second] = [1, 2].map(|counter| Dot::from_parts(1, counter).unwrap());
    let rank = |logical, station, tag: u16| Kairos::new(0, logical, station, tag);
    let decode = |a: Locus, b: Locus| {
        let mut sequence = Rhapsody::new();
        assert!(sequence.weave(first, a) && sequence.weave(second, b));
        let characters = BTreeMap::from([(first, 'a'), (second, 'b')]);
        Snapshot::try_from_parts(DOCUMENT, sequence, characters, LIMITS).map(|_| ())
    };
    let root = |rank| Locus {
        anchor: Anchor::Origin,
        rank,
    };
    let next = |rank| Locus {
        anchor: Anchor::After(first.into()),
        rank,
    };
    let start = root(rank(1, 1, 0));
    assert_eq!(decode(start, next(rank(2, 1, 0))), Ok(()));
    let invalid = |dot| Err(Error::InvalidRank { dot });
    // Another station's rank, a tagged rank, a rank that does not rise, and
    // one that leaves a gap.
    assert_eq!(
        decode(root(rank(1, 2, 0)), next(rank(2, 1, 0))),
        invalid(first)
    );
    for second_rank in [rank(2, 1, 7), rank(1, 1, 0), rank(3, 1, 0)] {
        assert_eq!(decode(start, next(second_rank)), invalid(second));
    }
    // Only an empty document takes an insertion at the origin.
    assert_eq!(decode(start, root(rank(2, 1, 0))), invalid(second));
    // An anchor must rank below its dependent.
    let below = Locus {
        anchor: Anchor::After(second.into()),
        rank: rank(1, 1, 0),
    };
    assert_eq!(decode(below, root(rank(2, 1, 0))), invalid(first));
}

#[test]
fn concurrent_ranks_may_repeat_but_not_skip() {
    let origins = [1, 2].map(|station| Dot::from_parts(station, 1).unwrap());
    let reply = |counter| Dot::from_parts(3, counter).unwrap();
    let decode = |ticks: &[u16]| {
        let mut sequence = Rhapsody::new();
        for dot in origins {
            let rank = Kairos::new(0, 1, dot.station(), 0u16);
            let anchor = Anchor::Origin;
            assert!(sequence.weave(dot, Locus { anchor, rank }));
        }
        let mut characters = origins.map(|dot| (dot, 'x')).to_vec();
        for (counter, &tick) in (1..).zip(ticks) {
            let rank = Kairos::new(0, tick, 3, 0u16);
            let anchor = Anchor::After(origins[0].into());
            assert!(sequence.weave(reply(counter), Locus { anchor, rank }));
            characters.push((reply(counter), 'x'));
        }
        Snapshot::try_from_parts(DOCUMENT, sequence, characters.into_iter().collect(), LIMITS)
            .map(|_| ())
    };
    let invalid = |counter| {
        Err(Error::InvalidRank {
            dot: reply(counter),
        })
    };
    assert_eq!(decode(&[2]), Ok(()));
    assert_eq!(decode(&[3]), invalid(1));
    // One station's own ranks always rise.
    assert_eq!(decode(&[2, 3]), Ok(()));
    assert_eq!(decode(&[2, 2]), invalid(2));
}

#[test]
fn restored_tombstones_prevent_resurrection_and_counter_reuse() {
    let mut writer = replica(u32::MAX, "A🦉e\u{301}");
    let stale = writer.snapshot().to_bytes().unwrap();
    writer.delete(0..4).unwrap();
    let saved = writer.into_snapshot().to_bytes().unwrap();
    assert_eq!(
        Snapshot::from_bytes(&saved, Limits::at_most(3)),
        Err(capacity(3, 4))
    );
    let decoded = Snapshot::from_bytes(&saved, Limits::at_most(4)).unwrap();
    let mut writer =
        Rhapsode::restore(Writer::assume_exclusive(u32::MAX), decoded, LIMITS).unwrap();
    writer
        .receive(&Snapshot::from_bytes(&stale, LIMITS).unwrap())
        .unwrap();
    assert!(writer.is_empty());
    writer.insert(0, "\0\u{10ffff}").unwrap();
    assert_eq!(writer.text(), "\0\u{10ffff}");
    assert_eq!(
        writer
            .snapshot()
            .characters()
            .get(&Dot::from_parts(u32::MAX, 5).unwrap()),
        Some(&'\0')
    );
}

#[test]
fn bounds_the_frame_and_sequence_before_decoding() {
    let limits = Limits::at_most(1);
    // A single retained locus allows 50 + 90 bytes, including framing.
    let mut frame = replica(0, "").snapshot().to_bytes().unwrap();
    frame.resize(141, 0);
    assert_eq!(Snapshot::from_bytes(&frame, limits), Err(capacity(1, 2)));

    // Excess sequence bytes cannot consume the unused character budget.
    let mut oversized = payload(replica(0, "").snapshot());
    oversized[SEQUENCE - 4..SEQUENCE].copy_from_slice(&89u32.to_be_bytes());
    oversized.resize(SEQUENCE + 89 + 4, 0);
    assert_eq!(
        Snapshot::from_bytes(&seal(oversized), limits),
        Err(capacity(1, 2))
    );
}

#[test]
fn rejects_every_truncation_and_single_byte_corruption() {
    let mut bytes = replica(7, "a🦉bc").snapshot().to_bytes().unwrap();
    for i in 0..bytes.len() {
        assert!(Snapshot::from_bytes(&bytes[..i], LIMITS).is_err());
        bytes[i] ^= 1;
        assert!(Snapshot::from_bytes(&bytes, LIMITS).is_err());
        bytes[i] ^= 1;
    }
    bytes[8] ^= 1;
    assert_eq!(
        Snapshot::from_bytes(&bytes, LIMITS),
        Err(FrameError::ChecksumMismatch)
    );
}

#[test]
fn rejects_noncanonical_frames_even_with_valid_checksums() {
    let original = payload(replica(7, "ab").snapshot());
    let first = original.len() - 2 * ROW;
    let mut duplicate = original.clone();
    duplicate.copy_within(first..first + ROW, first + ROW);
    let mut reversed = original.clone();
    reversed[first..].rotate_left(ROW);
    let mut trailing = original.clone();
    trailing.push(0);
    for malformed in [duplicate, reversed, trailing] {
        assert_eq!(
            Snapshot::from_bytes(&seal(malformed), LIMITS),
            Err(FrameError::InvalidFormat)
        );
    }
    for (start, bytes) in [
        (0, &b"RHAPCKP"[..]),
        (7, &[2]),
        (SEQUENCE - 4, &u32::MAX.to_be_bytes()),
        (first - 4, &3u32.to_be_bytes()),
        (first + 4, &0u64.to_be_bytes()),
        (first + 12, &0xd800u32.to_be_bytes()),
        (first + 12, &0x11_0000u32.to_be_bytes()),
    ] {
        let mut malformed = original.clone();
        malformed[start..start + bytes.len()].copy_from_slice(bytes);
        assert_eq!(
            Snapshot::from_bytes(&seal(malformed), LIMITS),
            Err(FrameError::InvalidFormat)
        );
    }
}

#[test]
fn refuses_declared_expansion_and_inconsistent_bindings() {
    let original = payload(replica(7, "ab").snapshot());
    let first = original.len() - 2 * ROW;
    // A huge run declaration in a tiny frame must fail before expansion.
    let run_length = SEQUENCE + 9 + 12;
    for index in [run_length, first - 4] {
        let mut bytes = original.clone();
        bytes[index..index + 4].copy_from_slice(&u32::MAX.to_be_bytes());
        assert_eq!(
            Snapshot::from_bytes(&seal(bytes), LIMITS),
            Err(capacity(128, u32::MAX as usize))
        );
    }
    let mut unknown_version = original.clone();
    unknown_version[SEQUENCE] = 0xff;
    assert_eq!(
        Snapshot::from_bytes(&seal(unknown_version), LIMITS),
        Err(FrameError::Invalid(Error::SequenceDecode(
            SnapshotDecodeError::UnknownVersion(0xff)
        )))
    );
    let mut missing = original;
    missing[first - 4..first].copy_from_slice(&1u32.to_be_bytes());
    missing.truncate(first + ROW);
    assert_eq!(
        Snapshot::from_bytes(&seal(missing), LIMITS),
        Err(FrameError::Invalid(Error::MissingCharacter {
            dot: Dot::from_parts(7, 2).unwrap()
        }))
    );
}

proptest! {
    #[test]
    fn merged_unicode_histories_have_one_encoding(
        left in prop::collection::vec(any::<char>(), 0..48),
        right in prop::collection::vec(any::<char>(), 0..48),
        station in 1u32..=u32::MAX,
    ) {
        let mut a = replica(0, &left.iter().collect::<String>());
        let mut b = replica(station, &right.iter().collect::<String>());
        a.delete(0..a.len() / 2).unwrap();
        b.delete(b.len() / 2..b.len()).unwrap();
        let old = a.snapshot().clone();
        a.receive(b.snapshot()).unwrap();
        b.receive(&old).unwrap();
        let bytes = a.snapshot().to_bytes().unwrap();
        prop_assert_eq!(&bytes, &b.snapshot().to_bytes().unwrap());
        let cap = Limits::at_most(left.len() + right.len());
        let decoded = Snapshot::from_bytes(&bytes, cap).unwrap();
        prop_assert_eq!(&decoded, a.snapshot());
        prop_assert_eq!(decoded.to_bytes().unwrap(), bytes);
    }

    #[test]
    fn any_accepted_mutation_reencodes_exactly(index in any::<usize>(), delta in 1u8..=255) {
        let mut bytes = payload(replica(4, "\0a🦉b\u{10ffff}").snapshot());
        let i = index % bytes.len();
        bytes[i] ^= delta;
        let bytes = seal(bytes);
        if let Ok(decoded) = Snapshot::from_bytes(&bytes, LIMITS) {
            prop_assert_eq!(decoded.to_bytes().unwrap(), bytes);
        }
    }
}

#[test]
fn declared_loci_are_charged_before_rank_expansion() {
    let limit = Limits::at_most(5);
    let decode = |frame: &[u8]| {
        Snapshot::try_from_sequence_bytes(DOCUMENT, frame, Default::default(), limit)
    };
    let capacity = |required| Err(Error::Capacity { limit: 5, required });

    // No run table is needed to reject a header whose minimum already exceeds five.
    assert_eq!(decode(&[1, 0, 0, 0, 2, 0, 0, 0, 2]), capacity(6));
    let free = u32::MAX as usize;
    assert_eq!(decode(&[1, 0, 0, 0, 0, 255, 255, 255, 255]), capacity(free));

    // Two runs plus one free locus. Each run fits alone, but their sum
    // exceeds the limit. No rank steps or visibility bytes follow the table.
    let mut frame = vec![1, 0, 0, 0, 2, 0, 0, 0, 1];
    for (station, length) in [(1u32, 2u32), (2, 3)] {
        frame.extend(station.to_be_bytes());
        frame.extend(1u64.to_be_bytes());
        frame.extend(length.to_be_bytes());
        frame.extend([0; 13]);
        frame.extend(minerva::kairos::Kairos::new(0, 1, station, 0u16).to_bytes());
    }
    assert_eq!(decode(&frame), capacity(6));
    frame.pop();
    assert!(matches!(
        decode(&frame),
        Err(Error::SequenceDecode(
            SnapshotDecodeError::UnexpectedLength { .. }
        ))
    ));
}
