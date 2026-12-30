//! What the envelope of a portable frame tells apart, in which order, and its bounds.

use proptest::prelude::*;
use rhapsode::text::{Change, Claim, DocumentId, Snapshot, TextError, TextLimits};
use rhapsode::{Family, FrameError, Header, Kind, Scope, Text, Writer, peek};

const DOCUMENT: DocumentId = DocumentId(0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f);
const LIMITS: TextLimits = TextLimits::MAX.with_max_retained(64);
/// Where the scope of a frame starts, and the body of a text frame.
const SCOPE: usize = 7;
const BODY: usize = SCOPE + 16;

fn text(station: u32) -> Text {
    Text::new(DOCUMENT, Writer::assume_exclusive(station), LIMITS)
}

fn sealed(payload: &[u8]) -> Vec<u8> {
    let crc = payload.iter().fold(u32::MAX, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0xedb8_8320 * (crc & 1))
        })
    });
    [payload, &(!crc).to_be_bytes()].concat()
}

/// The same frame with other bytes at one place and a checksum that holds.
fn altered(frame: &[u8], at: usize, bytes: &[u8]) -> Vec<u8> {
    let mut payload = frame[..frame.len() - 4].to_vec();
    payload[at..at + bytes.len()].copy_from_slice(bytes);
    sealed(&payload)
}

/// The same frame with a checksum that does not hold.
fn damaged(frame: &[u8]) -> Vec<u8> {
    let (last, rest) = frame.split_last().unwrap();
    [rest, &[last ^ 1]].concat()
}

/// A change, a claim and a snapshot, in the order of their codes.
fn small_frames() -> [Vec<u8>; 3] {
    let (mut ada, mut bea) = (text(1), text(7));
    bea.receive(&ada.insert(0, "a🦉b").unwrap()).unwrap();
    let held = ada.claim();
    bea.replace(1..2, "é").unwrap();
    [
        bea.changes_since(&held).unwrap().to_bytes().unwrap(),
        bea.claim().to_bytes().unwrap(),
        bea.snapshot().to_bytes().unwrap(),
    ]
}

/// What every decoder answers: that of changes, claims and snapshots.
fn refusals(bytes: &[u8], limits: TextLimits) -> [Option<FrameError>; 3] {
    [
        Change::from_bytes(bytes, limits).err(),
        Claim::from_bytes(bytes, limits).err(),
        Snapshot::from_bytes(bytes, limits).err(),
    ]
}

fn all_refuse(bytes: &[u8], error: FrameError) {
    let expected = [(); 3].map(|()| Some(error.clone()));
    let start = &bytes[..bytes.len().min(BODY)];
    assert_eq!(refusals(bytes, LIMITS), expected, "{start:x?}");
}

#[test]
fn a_frame_starts_with_its_header_and_scope() {
    let kinds = [Kind::Change, Kind::Claim, Kind::Snapshot];
    for (known, frame) in kinds.into_iter().zip(small_frames()) {
        let kind = known as u8;
        assert_eq!(frame[..SCOPE], [b'R', b'H', b'A', b'P', 1, 4, kind]);
        let header = Header {
            family: Family::Text,
            kind: known,
            scope: Scope {
                object: DOCUMENT.0,
                domain: 0,
                generation: 0,
            },
        };
        assert_eq!(peek(&frame[..BODY]), Ok(header));
        for cut in 0..BODY {
            assert_eq!(peek(&frame[..cut]), Err(FrameError::InvalidFormat));
        }
        assert_eq!(peek(&frame[1..]), Err(FrameError::InvalidFormat));
        assert_eq!(frame[SCOPE..BODY], DOCUMENT.0.to_be_bytes());
        assert_eq!(sealed(&frame[..frame.len() - 4]), frame);
    }
}

#[test]
fn damage_is_never_taken_for_another_format() {
    for frame in small_frames() {
        for cut in 0..frame.len() {
            let error = if cut < 4 {
                FrameError::InvalidFormat
            } else {
                FrameError::ChecksumMismatch
            };
            all_refuse(&frame[..cut], error);
        }
        for bit in 0..8 * frame.len() {
            let mut flipped = frame.clone();
            flipped[bit / 8] ^= 1 << (bit % 8);
            let error = if bit < 8 * 4 {
                FrameError::InvalidFormat
            } else {
                FrameError::ChecksumMismatch
            };
            all_refuse(&flipped, error);
        }
    }
}

#[test]
fn the_header_is_judged_in_order_and_only_if_the_checksum_holds() {
    use Family::{Map, Records, Register, Set, Text};
    use Kind::{AbridgedClaim, Change, Checkpoint, Claim, Snapshot};
    let judged = |header: &[u8], body: &[u8], error: FrameError| {
        let frame = sealed(&[b"RHAP", header, body].concat());
        all_refuse(&frame, error.clone());
        all_refuse(&damaged(&frame), FrameError::ChecksumMismatch);
        // A peek takes damage for what it reads. No scope is this short.
        let says = match error {
            FrameError::Unexpected { .. } => FrameError::InvalidFormat,
            // The checksum is no part of a header, but nothing here says where that ends.
            FrameError::InvalidFormat => return,
            error => error,
        };
        assert_eq!(peek(&frame), Err(says.clone()));
        assert_eq!(peek(&damaged(&frame)), Err(says));
    };
    // No text body is this short, so nothing here may depend on what it says.
    for body in [&b""[..], &[0xff; 8]] {
        for version in [0, 2, 3, 255] {
            judged(&[version], body, FrameError::UnknownVersion(version));
            judged(&[version, 4, 1], body, FrameError::UnknownVersion(version));
            judged(&[version, 9, 9], body, FrameError::UnknownVersion(version));
        }
        for family in [0, 6, 255] {
            for kind in [0, 1, 9] {
                judged(&[1, family, kind], body, FrameError::UnknownFamily(family));
            }
        }
        for (code, family) in (1..).zip([Register, Set, Map, Text, Records]) {
            for kind in [0, 1, 2, 3, 4, 5, 6, 255] {
                let known = match (family, kind) {
                    // These depend on their decoder. The next test is about them.
                    (Text, 1..=3) => continue,
                    (_, 1) => Some(Change),
                    (_, 2) => Some(Claim),
                    (_, 3) => Some(Snapshot),
                    (Records, 4) => Some(AbridgedClaim),
                    (Text, 5) => Some(Checkpoint),
                    _ => None,
                };
                let error = match known {
                    Some(kind) => FrameError::Unexpected { family, kind },
                    None => FrameError::UnknownKind { family, kind },
                };
                judged(&[1, code, kind], body, error);
            }
        }
    }
    // A header cut short is of no other version either.
    for header in [&[][..], &[1], &[1, 4]] {
        judged(header, b"", FrameError::InvalidFormat);
    }
}

#[test]
fn a_text_frame_is_read_as_its_own_kind_and_a_snapshot_as_a_change_too() {
    let kinds = [Kind::Change, Kind::Claim, Kind::Snapshot];
    for (at, frame) in small_frames().iter().enumerate() {
        let unexpected = FrameError::Unexpected {
            family: Family::Text,
            kind: kinds[at],
        };
        // Whatever the receiver's limit is, unless the frame is meant for it.
        for limits in [TextLimits::MAX.with_max_retained(0), LIMITS] {
            let refused = refusals(frame, limits);
            for (decoder, refusal) in refused.iter().enumerate() {
                let reads = [kinds[at], Kind::Change].contains(&kinds[decoder])
                    && (decoder == at || kinds[at] == Kind::Snapshot);
                assert_eq!(refusal.as_ref() != Some(&unexpected), reads);
            }
        }
        assert_eq!(refusals(frame, LIMITS)[at], None);
        // The checksum comes before the body, and the body last.
        let nonsense = altered(frame, BODY, &[0xff; 8]);
        let refusal = |bytes: &[u8]| refusals(bytes, LIMITS)[at].clone();
        assert_ne!(refusal(&nonsense), Some(FrameError::ChecksumMismatch));
        assert_eq!(
            refusal(&damaged(&nonsense)),
            Some(FrameError::ChecksumMismatch)
        );
        let longer = sealed(&[&frame[..frame.len() - 4], &[0]].concat());
        assert_eq!(refusal(&longer), Some(FrameError::InvalidFormat));
    }
}

/// The longest change that inserts this many elements, one from each station.
fn longest_change(elements: u32) -> Vec<u8> {
    let mut payload = small_frames()[0][..BODY].to_vec();
    payload.extend(elements.to_be_bytes());
    for station in 1..=elements {
        payload.extend(station.to_be_bytes());
        payload.extend(1u64.to_be_bytes());
        payload.extend(2u64.to_be_bytes());
        // After the first element of a station that the change leaves out.
        payload.push(1);
        payload.extend(u32::MAX.to_be_bytes());
        payload.extend(1u64.to_be_bytes());
        payload.push(1);
        payload.extend(4u32.to_be_bytes());
        payload.extend("🦉".as_bytes());
    }
    payload.extend(0u32.to_be_bytes());
    sealed(&payload)
}

/// The longest claim on this many elements, one from each station and all removed.
fn longest_claim(elements: u32) -> Vec<u8> {
    let mut payload = small_frames()[1][..BODY].to_vec();
    payload.extend(elements.to_be_bytes());
    for station in 1..=elements {
        payload.extend(station.to_be_bytes());
        payload.extend(1u64.to_be_bytes());
    }
    payload.extend(elements.to_be_bytes());
    for station in 1..=elements {
        payload.extend(station.to_be_bytes());
        payload.extend(1u64.to_be_bytes());
        payload.extend(1u32.to_be_bytes());
    }
    sealed(&payload)
}

/// The longest snapshot of this many elements, 12 bytes short of the bound because
/// the first one follows no other.
fn longest_snapshot(elements: u32) -> Vec<u8> {
    let mut writers: Vec<_> = (0..elements).map(text).collect();
    let mut hub = text(u32::MAX);
    hub.receive(&writers[0].insert(0, "🦉").unwrap()).unwrap();
    let first = hub.snapshot().into();
    for writer in &mut writers[1..] {
        writer.receive(&first).unwrap();
        hub.receive(&writer.insert(1, "🦉").unwrap()).unwrap();
    }
    hub.snapshot().to_bytes().unwrap()
}

#[test]
fn a_frame_at_its_bound_decodes_and_one_byte_more_is_refused_unread() {
    fn check<T>(
        frame: Vec<u8>,
        limit: usize,
        spare: usize,
        decode: fn(&[u8], TextLimits) -> Result<T, FrameError>,
        encode: fn(&T) -> Result<Vec<u8>, FrameError>,
    ) {
        let limits = TextLimits::MAX.with_max_retained(limit);
        let decoded = decode(&frame, limits).ok().unwrap();
        assert_eq!(encode(&decoded).unwrap(), frame);
        // The refusal is the same whether or not the checksum holds.
        let longer = sealed(&[&frame[..frame.len() - 4], &vec![0; spare + 1]].concat());
        for longer in [&damaged(&longer), &longer] {
            let usage = allocation_counter::measure(|| {
                let required = limit + 1;
                let over = TextError::LimitExceeded { limit, required };
                assert_eq!(decode(longer, limits).err(), Some(over.into()));
            });
            assert_eq!(usage.count_total, 0, "{usage:?}");
        }
    }
    // One element alone cannot follow another, which the longest does.
    for elements in [2, 3, 64] {
        let limit = elements as usize;
        let (change, claim) = (longest_change(elements), longest_claim(elements));
        let snapshot = longest_snapshot(elements);
        assert_eq!(change.len(), 35 + 42 * limit);
        assert_eq!(claim.len(), 35 + 28 * limit);
        assert_eq!(snapshot.len(), 35 + 42 * limit - 12);
        check(change, limit, 0, Change::from_bytes, Change::to_bytes);
        check(claim, limit, 0, Claim::from_bytes, Claim::to_bytes);
        check(
            snapshot,
            limit,
            12,
            Snapshot::from_bytes,
            Snapshot::to_bytes,
        );
    }
}

#[test]
fn no_receiver_reads_past_the_greatest_length_of_a_kind() {
    let limits = TextLimits::MAX;
    let (edits, claim) = (limits.max_bytes(), limits.max_claim_bytes());
    assert_eq!((edits, claim), (42_000_035, 28_000_035));
    let lengths = [edits, claim, edits];
    for (at, (kind, max)) in (1..).zip(lengths).enumerate() {
        let mut frame = vec![0; max + 1];
        frame[..SCOPE].copy_from_slice(&[b'R', b'H', b'A', b'P', 1, 4, kind]);
        let usage = allocation_counter::measure(|| {
            // Its checksum is wrong, so an answer about the length did not wait for it.
            let refused = [(); 3].map(|()| Some(FrameError::InvalidFormat));
            assert_eq!(refusals(&frame, limits), refused);
            let fits = refusals(&frame[..max], limits);
            assert_eq!(fits[at], Some(FrameError::ChecksumMismatch));
        });
        assert_eq!(usage.count_total, 0, "{usage:?}");
        // The greatest length of a change holds for every other frame too.
        frame.resize(limits.max_bytes() + 1, 0);
        for start in [&b"RHAP\x03"[..], b"RHAP\x01\x01\x02"] {
            frame[..start.len()].copy_from_slice(start);
            let refusal = Change::from_bytes(&frame, limits).err();
            assert_eq!(refusal, Some(FrameError::InvalidFormat));
        }
    }
    // The decoder's own ceiling comes before the version. That of a claim is the lower one.
    let mut unknown = vec![0; claim + 1];
    unknown[..5].copy_from_slice(b"RHAP\x03");
    let damaged = FrameError::ChecksumMismatch;
    let refused = [damaged.clone(), FrameError::InvalidFormat, damaged].map(Some);
    assert_eq!(refusals(&unknown, limits), refused);
}

proptest! {
    #[test]
    fn what_is_encoded_decodes_to_itself(
        document in any::<u128>(),
        stations in (any::<u32>(), any::<u32>()).prop_filter("two writers", |(a, b)| a != b),
        edits in prop::collection::vec((any::<bool>(), 0..8usize, 0..4usize, "\\PC{0,4}"), 0..12),
        met in 0..12usize,
    ) {
        let writer = |station| {
            Text::new(DocumentId(document), Writer::assume_exclusive(station), LIMITS)
        };
        let (mut ada, mut bea) = (writer(stations.0), writer(stations.1));
        for (index, (mine, start, width, text)) in edits.iter().enumerate() {
            if index == met {
                bea.receive(&ada.snapshot().into()).unwrap();
                ada.receive(&bea.snapshot().into()).unwrap();
            }
            let owner = if *mine { &mut ada } else { &mut bea };
            let start = (*start).min(owner.len());
            let range = start..(start + width).min(owner.len());
            // Refused once the text is full.
            let _ = owner.replace(range, text);
        }

        let change = ada.changes_since(&bea.claim()).unwrap();
        let bytes = change.to_bytes().unwrap();
        let decoded = Change::from_bytes(&bytes, LIMITS);
        prop_assert_eq!(decoded.as_ref(), Ok(&change));

        let snapshot = ada.snapshot().clone();
        let bytes = snapshot.to_bytes().unwrap();
        let decoded = Snapshot::from_bytes(&bytes, LIMITS);
        prop_assert_eq!(decoded.as_ref(), Ok(&snapshot));
        prop_assert_eq!(Change::from_bytes(&bytes, LIMITS), Ok(Change::from(&snapshot)));

        let bytes = ada.claim().to_bytes().unwrap();
        prop_assert_eq!(Claim::from_bytes(&bytes, LIMITS), Ok(ada.claim()));
    }
}
