use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroU32;
use core::str;

use crate::envelope::{self, ENVELOPE_BYTES, Family, Kind, Tag};
use crate::text::{DocumentId, Snapshot, TextLimits};
use crate::wire::{
    FrameError, FrameReader, FrameWriter, ScannedEdits, check_length, snapshot_history_len,
};

use super::{Checkpoint, Decision, DurableError, Manifest, OperationId, Receipt};

// A checkpoint is a frame of its own kind. Integers are big-endian.
//
//   header     `RHAP`, version, family, kind, document
//   length     u32  bytes from here to the checksum
//   station    u32
//   manifest
//     limits      u32  retained elements
//     operations  u32
//     quotas      u32 count, and rows of station u32 and quota u32, ascending
//     base        the body of a snapshot
//   revision   u64
//   decisions  u32 count, and rows in operation order
//     view        u64  the revision that it was made against
//     range       u32, u32
//     receipt     u32, u32  the station's last counter before and after
//     text        u32 length and UTF-8
//   snapshot   the body of a snapshot
//   checksum   u32  CRC-32/ISO-HDLC of every byte before it
//
// The length says where the journal starts, so the checksum is verified before
// anything but the header is believed. Whose checkpoint it is comes next, and the
// snapshot last, because it costs the most to rebuild. A manifest needs no length:
// where it ends follows from its bytes, so equal bytes are an equal manifest.
// Every decision is of this station, and operations count from one.
const CHECKPOINT: Tag = Tag {
    family: Family::Text,
    kind: Kind::Checkpoint,
};
const DECISION_BYTES: usize = 8 + 5 * 4;

pub(super) fn encode_manifest(
    base: &Snapshot,
    quotas: &BTreeMap<u32, u32>,
    limits: TextLimits,
    operation_limit: u32,
) -> Result<Vec<u8>, FrameError> {
    let runs = base.history_runs();
    let body = snapshot_history_len(&runs)?;
    let quota_bytes = quotas
        .len()
        .checked_mul(2 * size_of::<u32>())
        .ok_or(FrameError::InvalidFormat)?;
    let total = (3 * size_of::<u32>())
        .checked_add(quota_bytes)
        .and_then(|n| n.checked_add(body))
        .ok_or(FrameError::InvalidFormat)?;
    let mut frame = FrameWriter::with_capacity(total, usize::MAX)?;
    frame.length(limits.max_retained())?;
    frame.u32(operation_limit)?;
    frame.length(quotas.len())?;
    for (&station, &quota) in quotas {
        frame.u32(station)?;
        frame.u32(quota)?;
    }
    frame.snapshot_history(base, &runs)?;
    Ok(frame.0)
}

pub(super) fn encode(
    manifest: &Manifest,
    station: u32,
    revision: u64,
    snapshot: &Snapshot,
    decisions: &[Decision],
    append: Option<&Decision>,
) -> Result<Vec<u8>, FrameError> {
    let mut budget = text_budget(manifest, station);
    let mut decision_bytes = 0usize;
    for decision in decisions.iter().chain(append) {
        let len = decision.replacement.len();
        budget = budget
            .checked_sub(len as u64)
            .ok_or(FrameError::InvalidFormat)?;
        decision_bytes = decision_bytes
            .checked_add(DECISION_BYTES)
            .and_then(|n| n.checked_add(len))
            .ok_or(FrameError::InvalidFormat)?;
    }
    let runs = snapshot.history_runs();
    let history_bytes = snapshot_history_len(&runs)?;
    let fixed = ENVELOPE_BYTES
        + size_of::<u128>()
        + size_of::<u32>()
        + size_of::<u32>()
        + size_of::<u64>()
        + size_of::<u32>();
    let total = fixed
        .checked_add(manifest.encoding.len())
        .and_then(|n| n.checked_add(decision_bytes))
        .and_then(|n| n.checked_add(history_bytes))
        .ok_or(FrameError::InvalidFormat)?;
    let mut frame = CHECKPOINT.write(
        FrameWriter::with_capacity(total, usize::MAX)?,
        &snapshot.document().0.to_be_bytes(),
    )?;
    frame.u32(0)?; // the length, once it is known
    let start = frame.0.len();
    frame.u32(station)?;
    frame.bytes(&manifest.encoding)?;
    frame.u64(revision)?;
    frame.length(decisions.len() + usize::from(append.is_some()))?;
    for decision in decisions.iter().chain(append) {
        let replacement = decision.replacement.as_bytes();
        frame.u64(decision.base_revision)?;
        frame.length(decision.range.start)?;
        frame.length(decision.range.end)?;
        frame.u32(decision.receipt.before)?;
        frame.u32(decision.receipt.after)?;
        frame.field(replacement)?;
    }
    frame.snapshot_history(snapshot, &runs)?;
    let len = u32::try_from(frame.0.len() - start).map_err(|_| FrameError::InvalidFormat)?;
    frame.0[start - size_of::<u32>()..start].copy_from_slice(&len.to_be_bytes());
    frame.with_checksum()
}

/// The most text that a station can have written, at four bytes an element.
fn text_budget(manifest: &Manifest, station: u32) -> u64 {
    4 * u64::from(manifest.quota(station).expect("writer was enrolled"))
}

/// Decodes the whole checkpoint that a head starts with, and returns its length.
/// Only [`journal`](super::journal) records may follow.
pub(super) fn decode<E: core::error::Error + 'static>(
    manifest: &Manifest,
    station: u32,
    head: &[u8],
) -> Result<(Checkpoint, usize), DurableError<E>> {
    let bytes = extent(head)?;
    let mut frame = envelope::open(bytes, CHECKPOINT, usize::MAX, |tag| {
        check_length(tag, bytes.len())
    })?;
    let document = DocumentId(frame.u128()?);
    let mut body = FrameReader(frame.field()?);
    if document != manifest.base.document() || body.u32()? != station {
        return Err(DurableError::ManifestMismatch);
    }
    let state = body.0.strip_prefix(manifest.encoding.as_slice());
    let mut state = FrameReader(state.ok_or(DurableError::ManifestMismatch)?);
    let scanned = state.scan_checkpoint_tail(manifest, station)?;
    let checkpoint = Checkpoint {
        revision: state.u64()?,
        decisions: state.decisions(manifest, station)?,
        snapshot: Snapshot::from_scanned(document, scanned)?,
    };
    Ok((checkpoint, bytes.len()))
}

/// The bytes of a head that its checksum has to cover, before any is verified.
///
/// Records may follow a checkpoint, and only one of this version says where it
/// ends. So another version is refused here, and damage in that byte looks the
/// same. Nothing follows a frame of another family or kind.
fn extent(head: &[u8]) -> Result<&[u8], FrameError> {
    let mut rest = FrameReader(head);
    match Tag::read(&mut rest) {
        Err(error @ FrameError::UnknownVersion(_)) => Err(error),
        Ok(CHECKPOINT) => {
            let mut skip = || {
                rest.bytes(size_of::<u128>())?;
                rest.field()?;
                rest.u32()
            };
            // It was cut short, or its length is damaged.
            skip().map_err(|_| FrameError::ChecksumMismatch)?;
            Ok(&head[..head.len() - rest.0.len()])
        }
        _ => Ok(head),
    }
}

impl<'a> FrameReader<'a> {
    /// Validates decision rows and the trailing snapshot body before reserving
    /// `Vec<Decision>`, returning the scanned snapshot witness so recovery does
    /// not scan the snapshot body twice.
    fn scan_checkpoint_tail(
        &self,
        manifest: &Manifest,
        station: u32,
    ) -> Result<ScannedEdits<'a>, FrameError> {
        let mut scan = FrameReader(self.0);
        let _revision = scan.u64()?;
        let limit = manifest.operation_limit;
        let mut budget = text_budget(manifest, station);
        let count = scan.u32()?;
        let rows = usize::try_from(count).map_err(|_| FrameError::InvalidFormat)?;
        if count > limit || rows > scan.0.len() / DECISION_BYTES {
            return Err(FrameError::InvalidFormat);
        }
        for _ in 0..count {
            let _base_revision = scan.u64()?;
            let _range = scan.length()?..scan.length()?;
            let (_before, _after) = (scan.u32()?, scan.u32()?);
            let text = scan.field()?;
            budget = budget
                .checked_sub(text.len() as u64)
                .ok_or(FrameError::InvalidFormat)?;
            let _ = str::from_utf8(text).map_err(|_| FrameError::InvalidFormat)?;
        }
        scan.scan_edits(manifest.limits, false)
    }

    /// Reads rows whose checksum holds, and copies no more text than their station
    /// can have written. Whether they make sense together is left to the caller.
    fn decisions(
        &mut self,
        manifest: &Manifest,
        station: u32,
    ) -> Result<Vec<Decision>, FrameError> {
        let limit = manifest.operation_limit;
        let mut budget = text_budget(manifest, station);
        let count = self.u32()?;
        let rows = usize::try_from(count).map_err(|_| FrameError::InvalidFormat)?;
        if count > limit || rows > self.0.len() / DECISION_BYTES {
            return Err(FrameError::InvalidFormat);
        }
        let mut decisions = Vec::new();
        decisions
            .try_reserve_exact(rows)
            .map_err(|_| FrameError::BufferUnavailable)?;
        for operation in 1..=count {
            let base_revision = self.u64()?;
            let range = self.length()?..self.length()?;
            let (before, after) = (self.u32()?, self.u32()?);
            let text = self.field()?;
            budget = budget
                .checked_sub(text.len() as u64)
                .ok_or(FrameError::InvalidFormat)?;
            let text = str::from_utf8(text).map_err(|_| FrameError::InvalidFormat)?;
            let mut replacement = String::new();
            replacement
                .try_reserve_exact(text.len())
                .map_err(|_| FrameError::BufferUnavailable)?;
            replacement.push_str(text);
            let operation = NonZeroU32::new(operation).expect("operations start at one");
            decisions.push(Decision {
                base_revision,
                range,
                replacement,
                receipt: Receipt {
                    operation: OperationId::new(operation),
                    station,
                    before,
                    after,
                },
            });
        }
        Ok(decisions)
    }
}

#[cfg(test)]
mod tests {
    use core::convert::Infallible;
    use core::ops::Range;

    use super::*;
    use crate::durable::{CommitStatus, DurableText, Store};
    use crate::text::{DocumentId, TextError};
    use crate::{Text, Writer};

    const DOCUMENT: DocumentId = DocumentId(1);
    const LIMITS: TextLimits = TextLimits::MAX.with_max_retained(8);
    const STATION: u32 = 7;

    fn decode(
        manifest: &Manifest,
        station: u32,
        head: &[u8],
    ) -> Result<(Checkpoint, usize), DurableError<Infallible>> {
        super::decode(manifest, station, head)
    }

    fn manifest(
        base: Snapshot,
        quotas: BTreeMap<u32, u32>,
        limits: TextLimits,
        operation_limit: u32,
    ) -> Manifest {
        let encoding = encode_manifest(&base, &quotas, limits, operation_limit).unwrap();
        Manifest {
            base,
            quotas,
            limits,
            operation_limit,
            encoding,
        }
    }

    fn decision(
        id: u32,
        base_revision: u64,
        range: Range<usize>,
        replacement: &str,
        before: u32,
        after: u32,
    ) -> Decision {
        Decision {
            base_revision,
            range,
            replacement: String::from(replacement),
            receipt: Receipt {
                operation: OperationId::new(NonZeroU32::new(id).unwrap()),
                station: STATION,
                before,
                after,
            },
        }
    }

    fn seed(document: DocumentId, station: u32, text: &str) -> Snapshot {
        let mut replica = Text::new(document, Writer::assume_exclusive(station), LIMITS);
        replica.insert(0, text).unwrap();
        replica.into_snapshot()
    }

    struct FixedHead(Vec<u8>);

    impl Store for FixedHead {
        type Error = Infallible;

        fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
            Ok(Some(self.0.clone()))
        }

        fn commit(&mut self, _: Option<&[u8]>, _: &[u8]) -> Result<CommitStatus, Self::Error> {
            unreachable!("opening a writer does not write")
        }

        fn append(&mut self, _: &[u8], _: &[u8]) -> Result<bool, Self::Error> {
            unreachable!("opening a writer does not write")
        }
    }

    // Each case breaks one rule of a canonical frame with a valid checksum.
    #[test]
    fn recovery_refuses_every_history_that_no_writer_left() {
        type Corruption<'a> = &'a dyn Fn(&mut Checkpoint);

        const AUTHOR: u32 = 12;
        let base = seed(DOCUMENT, AUTHOR, "x");
        let restore = |station| {
            Text::restore(base.clone(), Writer::assume_exclusive(station), LIMITS).unwrap()
        };
        let quotas = [(STATION, 3), (AUTHOR, 1)].into();
        let manifest = Manifest::new(base.clone(), quotas, LIMITS, 2).unwrap();
        let mut writer = restore(STATION);
        writer.replace(0..1, "🦉ab").unwrap();
        writer.delete(1..3).unwrap();
        let mut peer = restore(AUTHOR);
        peer.insert(1, "y").unwrap();

        let recover = |corrupt: Corruption<'_>| {
            let mut state = Checkpoint {
                revision: 2,
                snapshot: writer.snapshot().clone(),
                decisions: Vec::from([
                    decision(1, 0, 0..1, "🦉ab", 0, 3),
                    decision(2, 1, 1..3, "", 3, 3),
                ]),
            };
            corrupt(&mut state);
            let Checkpoint {
                revision,
                snapshot,
                decisions,
            } = state;
            let head = encode(&manifest, STATION, revision, &snapshot, &decisions, None).unwrap();
            DurableText::open(
                manifest.clone(),
                Writer::assume_exclusive(STATION),
                FixedHead(head),
            )
            .map(|writer| writer.text())
            .map_err(|error| matches!(error.cause(), DurableError::InconsistentHistory))
        };
        assert_eq!(recover(&|_| ()), Ok(String::from("🦉")));

        let cases: [(&str, Corruption<'_>); 11] = [
            ("the first revision holds the base alone", &|state| {
                *state = Checkpoint {
                    revision: 0,
                    snapshot: peer.snapshot().clone(),
                    decisions: Vec::new(),
                };
            }),
            ("the first view is the base", &|state| {
                state.decisions[0].range = 0..2;
            }),
            ("a range does not run backwards", &|state| {
                state.decisions[1].range = Range { start: 3, end: 1 };
            }),
            ("a range lies within the limit", &|state| {
                state.decisions[1].range = 1..9;
            }),
            ("a decision precedes its checkpoint", &|state| {
                state.decisions[1].base_revision = 2;
            }),
            ("each decision sees the one before it", &|state| {
                state.decisions[0].base_revision = 1;
            }),
            ("receipts are contiguous", &|state| {
                state.decisions[1].receipt.before = 2;
            }),
            ("a receipt counts its insertions", &|state| {
                state.decisions[0].receipt.after = 2;
                state.decisions[1].receipt.before = 2;
            }),
            ("a visible insertion matches its intent", &|state| {
                state.decisions[0].replacement = String::from("🦊ab");
            }),
            ("every insertion has a receipt", &|state| {
                state.decisions.clear();
            }),
            ("every receipt has its insertions", &|state| {
                state.snapshot = base.clone();
            }),
        ];
        for (rule, corrupt) in cases {
            assert_eq!(recover(corrupt), Err(true), "{rule}");
        }
    }

    #[test]
    fn round_trips_tombstones_and_exact_retry_intents() {
        let base = seed(DOCUMENT, 12, "x");
        let mut replica =
            Text::restore(base.clone(), Writer::assume_exclusive(STATION), LIMITS).unwrap();
        replica.replace(0..1, "🦉e\u{301}").unwrap();
        replica.delete(1..3).unwrap();
        assert_eq!(replica.text(), "🦉");
        assert_eq!(replica.snapshot().sequence().skeleton_len(), 4);

        let manifest = manifest(base, BTreeMap::from([(STATION, 3)]), LIMITS, 2);
        let first_base_revision = 1 << 40;
        let second_base_revision = first_base_revision + 2;
        let revision = second_base_revision + 1;
        let decisions = [
            decision(1, first_base_revision, 0..1, "🦉e\u{301}", 0, 3),
            decision(2, second_base_revision, 1..3, "", 3, 3),
        ];
        let bytes = encode(
            &manifest,
            STATION,
            revision,
            replica.snapshot(),
            &decisions[..1],
            Some(&decisions[1]),
        )
        .unwrap();
        let (recovered, len) = decode(&manifest, STATION, &bytes).unwrap();
        assert_eq!(len, bytes.len());
        assert_eq!(recovered.revision, revision);
        assert_eq!(&recovered.snapshot, replica.snapshot());
        assert_eq!(recovered.decisions.len(), decisions.len());
        for (expected, recovered) in decisions.iter().zip(&recovered.decisions) {
            assert_eq!(recovered.base_revision, expected.base_revision);
            assert_eq!(recovered.range, expected.range);
            assert_eq!(recovered.replacement, expected.replacement);
            assert_eq!(recovered.receipt.operation(), expected.receipt.operation());
            assert_eq!(recovered.receipt.station, expected.receipt.station);
            assert_eq!(recovered.receipt.before, expected.receipt.before);
            assert_eq!(recovered.receipt.after, expected.receipt.after);
        }
        assert_eq!(
            encode(
                &manifest,
                STATION,
                recovered.revision,
                &recovered.snapshot,
                &recovered.decisions,
                None
            )
            .unwrap(),
            bytes
        );
    }

    #[test]
    fn identity_covers_every_manifest_input_and_station() {
        let base = seed(DOCUMENT, 12, "x");
        let quotas = BTreeMap::from([(8, 2), (STATION, 1)]);
        let expected = manifest(base.clone(), quotas.clone(), LIMITS, 2);
        let bytes = encode(&expected, STATION, 0, &base, &[], None).unwrap();
        let different = [
            manifest(seed(DocumentId(2), 12, "x"), quotas.clone(), LIMITS, 2),
            manifest(seed(DOCUMENT, 13, "x"), quotas.clone(), LIMITS, 2),
            manifest(seed(DOCUMENT, 12, "y"), quotas.clone(), LIMITS, 2),
            manifest(
                base.clone(),
                quotas.clone(),
                TextLimits::MAX.with_max_retained(7),
                2,
            ),
            manifest(base.clone(), quotas, LIMITS, 3),
            manifest(base, BTreeMap::from([(STATION, 2), (8, 1)]), LIMITS, 2),
        ];
        for manifest in &different {
            let refused = decode(manifest, STATION, &bytes).err();
            assert!(matches!(refused, Some(DurableError::ManifestMismatch)));
        }
        let refused = decode(&expected, 8, &bytes).err();
        assert!(matches!(refused, Some(DurableError::ManifestMismatch)));
    }

    // Each case breaks one rule of a body, under a length and a checksum that hold.
    #[test]
    fn a_sealed_checkpoint_still_has_to_be_canonical() {
        let mut replica = Text::new(DOCUMENT, Writer::assume_exclusive(STATION), LIMITS);
        replica.insert(0, "ab").unwrap();
        let limit = Manifest::MAX_OPERATIONS;
        let quotas = BTreeMap::from([(STATION, 2)]);
        let manifest = manifest(Snapshot::empty(DOCUMENT), quotas, LIMITS, limit);
        let decisions = [decision(1, 0, 0..0, "ab", 0, 2)];
        let whole = encode(&manifest, STATION, 1, replica.snapshot(), &decisions, None).unwrap();
        const BODY: usize = 7 + 16 + 4;
        let refusal = |back: usize, bytes: &[u8]| {
            let mut frame = whole[..whole.len() - 4].to_vec();
            let at = frame.len() - back;
            let end = frame.len().min(at + bytes.len());
            frame.splice(at..end, bytes.iter().copied());
            let len = frame.len() - BODY;
            frame[BODY - 4..BODY].copy_from_slice(&(len as u32).to_be_bytes());
            let head = FrameWriter::from(frame).with_checksum().unwrap();
            match decode(&manifest, STATION, &head).err() {
                None => None,
                Some(DurableError::Codec(error)) => Some(error),
                Some(error) => panic!("{error}"),
            }
        };
        // Counted back from the checksum: a snapshot of one run between its two
        // counts, the text of the decision, and the count of decisions.
        const RUN: usize = 28 + 4;
        const TEXT: usize = 2 + 4 + RUN;
        const COUNT: usize = 4 + DECISION_BYTES + TEXT;
        assert_eq!(refusal(COUNT, &1u32.to_be_bytes()), None);
        let gap = TextError::HistoryGap { station: STATION };
        for (at, bytes, error) in [
            (COUNT, &2u32.to_be_bytes()[..], FrameError::InvalidFormat),
            (TEXT, &[0xff], FrameError::InvalidFormat),
            (RUN + 4, &0u32.to_be_bytes(), FrameError::InvalidFormat),
            (RUN - 4, &2u64.to_be_bytes(), gap.into()),
            (4 + 2, &[0xff], FrameError::InvalidFormat),
            (0, &[0], FrameError::InvalidFormat),
        ] {
            assert_eq!(refusal(at, bytes), Some(error), "{at}");
        }
        // The limit admits a million rows, and there are bytes for two.
        let mut refused = None;
        let usage = allocation_counter::measure(|| refused = refusal(COUNT, &limit.to_be_bytes()));
        assert_eq!(refused, Some(FrameError::InvalidFormat));
        assert!(usage.bytes_max < 4096, "{usage:?}");
    }

    #[test]
    fn the_manifest_limits_hold_for_a_stored_history() {
        let base = Snapshot::empty(DOCUMENT);
        let manifest = manifest(base, BTreeMap::from([(STATION, 8)]), LIMITS, 1);
        for len in [8, 9] {
            let mut replica =
                Text::new(DOCUMENT, Writer::assume_exclusive(STATION), TextLimits::MAX);
            replica.insert(0, &"x".repeat(len)).unwrap();
            let bytes = encode(&manifest, STATION, 1, replica.snapshot(), &[], None).unwrap();
            let refused = match decode(&manifest, STATION, &bytes) {
                Err(DurableError::Codec(FrameError::Invalid(error))) => Some(error),
                decoded => decoded.map(|_| None).unwrap(),
            };
            let (limit, required) = (8, 9);
            let over = TextError::LimitExceeded { limit, required };
            assert_eq!(refused, (len > limit).then_some(over));
        }
        let decisions = [1, 2].map(|id| decision(id, u64::from(id) - 1, 0..0, "", 0, 0));
        for count in [1, 2] {
            let decisions = &decisions[..count];
            let bytes = encode(&manifest, STATION, 2, &manifest.base, decisions, None).unwrap();
            let refused = match decode(&manifest, STATION, &bytes) {
                Err(DurableError::Codec(error)) => Some(error),
                decoded => decoded.map(|_| None).unwrap(),
            };
            assert_eq!(refused, (count > 1).then_some(FrameError::InvalidFormat));
        }
    }

    #[test]
    fn encoded_manifest_and_checkpoint_have_exact_capacity() {
        let base = Snapshot::empty(DOCUMENT);
        let manifest = Manifest::new(base, BTreeMap::from([(STATION, 5)]), LIMITS, 10).unwrap();
        assert_eq!(manifest.encoding.capacity(), manifest.encoding.len());

        let mut text = Text::new(DOCUMENT, Writer::assume_exclusive(STATION), manifest.limits);
        text.insert(0, "hello").unwrap();
        let decisions = [
            decision(1, 0, 0..0, "he", 0, 2),
            decision(2, 1, 2..2, "ll", 2, 4),
        ];
        let appended = decision(3, 2, 4..4, "o", 4, 5);
        let without_append =
            encode(&manifest, STATION, 2, text.snapshot(), &decisions, None).unwrap();
        assert_eq!(without_append.capacity(), without_append.len());
        let with_append = encode(
            &manifest,
            STATION,
            3,
            text.snapshot(),
            &decisions,
            Some(&appended),
        )
        .unwrap();
        assert_eq!(with_append.capacity(), with_append.len());
        let recovered = DurableText::open(
            manifest,
            Writer::assume_exclusive(STATION),
            FixedHead(with_append),
        )
        .unwrap();
        assert_eq!(recovered.text(), "hello");
    }

    #[test]
    fn charges_all_replacement_bytes_to_one_station_budget() {
        let base = Snapshot::empty(DOCUMENT);
        let mut replica = Text::new(DOCUMENT, Writer::assume_exclusive(STATION), LIMITS);
        replica.insert(0, "🦉").unwrap();
        let manifest = manifest(base, BTreeMap::from([(STATION, 1)]), LIMITS, 2);
        let mut decisions = [
            decision(1, 0, 0..0, "🦉", 0, 1),
            decision(2, 1, 0..0, "", 1, 1),
        ];
        let encode = |manifest: &Manifest, decisions: &[Decision]| {
            super::encode(manifest, STATION, 2, replica.snapshot(), decisions, None)
        };
        let read = |head: &[u8]| decode(&manifest, STATION, head);
        assert!(read(&encode(&manifest, &decisions).unwrap()).is_ok());

        // One that writes more only claims to have the same manifest.
        let quotas = BTreeMap::from([(STATION, u32::MAX)]);
        let forger = Manifest {
            quotas,
            ..manifest.clone()
        };
        for text in ["x", &"x".repeat(1 << 20)] {
            decisions[1].replacement = String::from(text);
            let refused = encode(&manifest, &decisions);
            assert_eq!(refused, Err(FrameError::InvalidFormat));
            let head = encode(&forger, &decisions).unwrap();
            let mut error = None;
            let usage = allocation_counter::measure(|| error = read(&head).err());
            let invalid = |error| matches!(error, DurableError::Codec(FrameError::InvalidFormat));
            assert!(error.is_some_and(invalid));
            assert!(usage.bytes_max < 1024, "{usage:?}");
        }
    }
}
