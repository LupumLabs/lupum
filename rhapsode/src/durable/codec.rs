use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::num::NonZeroU32;
use core::ops::Range;
use core::str;

use crate::wire::{FrameError, FrameReader, FrameWriter, crc32};
use crate::{Limits, Snapshot};

use super::{Checkpoint, Decision, Manifest, OperationId, Receipt};

// Integers are big-endian. A manifest binds the document, limits, operation
// limit, sorted quotas, and base snapshot. The checkpoint carries its station,
// the exact manifest, the current revision and snapshot, and decisions in
// operation order. Each decision records its base revision. Both snapshots
// contain a length-prefixed Minerva frame and a dot-sorted character table.
// Operation IDs start at one and are implicit. A trailing CRC-32/ISO-HDLC
// covers the entire checkpoint payload.
const MANIFEST_V1: &[u8; 8] = b"RHAPMAN\x01";
const CHECKPOINT_V1: &[u8; 8] = b"RHAPCKP\x01";
const DECISION_HEADER_BYTES: usize = 8 + 5 * 4;

/// Failure to encode or recover durable state.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum CodecError {
    /// The checkpoint belongs to a different manifest or station.
    #[error("checkpoint belongs to a different manifest or station")]
    IdentityMismatch,
    /// The frame is unsupported, malformed, or exceeds its declared bounds.
    #[error("invalid or unsupported durable checkpoint format")]
    InvalidFormat,
    /// The stored checkpoint failed its integrity check.
    #[error("durable checkpoint checksum mismatch")]
    ChecksumMismatch,
    /// A buffer for serialization or recovery could not be reserved.
    #[error("unable to reserve memory for the durable checkpoint")]
    BufferUnavailable,
}

// A checkpoint embeds a snapshot, whose failures mean the checkpoint is malformed.
impl From<FrameError> for CodecError {
    fn from(error: FrameError) -> Self {
        match error {
            FrameError::BufferUnavailable => Self::BufferUnavailable,
            FrameError::ChecksumMismatch => Self::ChecksumMismatch,
            FrameError::InvalidFormat | FrameError::Invalid(_) => Self::InvalidFormat,
        }
    }
}

pub(super) fn encode_manifest(
    base: &Snapshot,
    quotas: &BTreeMap<u32, u32>,
    limits: Limits,
    operation_limit: u32,
) -> Result<Vec<u8>, CodecError> {
    let mut frame = FrameWriter(Vec::new());
    frame.bytes(MANIFEST_V1)?;
    frame.bytes(&base.document().0.to_be_bytes())?;
    frame.length(limits.max_retained)?;
    frame.u32(operation_limit)?;
    frame.length(quotas.len())?;
    for (&station, &quota) in quotas {
        frame.u32(station)?;
        frame.u32(quota)?;
    }
    frame.snapshot(base, limits)?;
    Ok(frame.0)
}

pub(super) fn encode(
    manifest: &Manifest,
    station: u32,
    revision: u64,
    snapshot: &Snapshot,
    decisions: &[Decision],
    append: Option<&Decision>,
) -> Result<Vec<u8>, CodecError> {
    let mut replacement_budget = replacement_budget(manifest, station)?;
    if snapshot.document() != manifest.base.document() {
        return Err(CodecError::IdentityMismatch);
    }
    let decision_count = u32::try_from(decisions.len())
        .ok()
        .and_then(|count| count.checked_add(u32::from(append.is_some())))
        .filter(|&count| count <= manifest.operation_limit)
        .ok_or(CodecError::InvalidFormat)?;

    let mut frame = FrameWriter(Vec::new());
    frame.bytes(CHECKPOINT_V1)?;
    frame.u32(station)?;
    frame.field(&manifest.encoding)?;
    frame.u64(revision)?;
    frame.snapshot(snapshot, manifest.limits)?;
    frame.u32(decision_count)?;
    for (operation, decision) in (1..=decision_count).zip(decisions.iter().chain(append)) {
        if decision.receipt.operation.get() != operation || decision.receipt.station != station {
            return Err(CodecError::InvalidFormat);
        }
        check_range(&decision.range, manifest.limits)?;
        let replacement = decision.replacement.as_bytes();
        let len = u32::try_from(replacement.len()).map_err(|_| CodecError::InvalidFormat)?;
        charge_replacement(&mut replacement_budget, len)?;
        frame.u64(decision.base_revision)?;
        frame.length(decision.range.start)?;
        frame.length(decision.range.end)?;
        frame.u32(decision.receipt.before)?;
        frame.u32(decision.receipt.after)?;
        frame.u32(len)?;
        frame.bytes(replacement)?;
    }
    Ok(frame.with_checksum()?)
}

pub(super) fn decode(
    manifest: &Manifest,
    station: u32,
    bytes: &[u8],
) -> Result<Checkpoint, CodecError> {
    let (payload, stored_checksum) = bytes.split_last_chunk().ok_or(CodecError::InvalidFormat)?;
    let mut frame = FrameReader(payload);
    if frame.fixed()? != CHECKPOINT_V1 {
        return Err(CodecError::InvalidFormat);
    }
    if frame.u32()? != station || frame.field()? != manifest.encoding.as_slice() {
        return Err(CodecError::IdentityMismatch);
    }
    let budget = replacement_budget(manifest, station)?;
    let limits = manifest.limits;
    let revision = frame.u64()?;
    let fields = frame.snapshot(limits)?;
    let decision_count = frame.u32()?;
    let decision_capacity =
        usize::try_from(decision_count).map_err(|_| CodecError::InvalidFormat)?;
    if decision_count > manifest.operation_limit
        || decision_capacity > frame.0.len() / DECISION_HEADER_BYTES
    {
        return Err(CodecError::InvalidFormat);
    }

    // Check the whole borrowed journal, including the aggregate byte budget,
    // before allocating the snapshot or copying any intent.
    let mut preflight = FrameReader(frame.0);
    let mut remaining = budget;
    for _ in 0..decision_count {
        preflight.decision(limits, &mut remaining)?;
    }
    if !preflight.0.is_empty() {
        return Err(CodecError::InvalidFormat);
    }
    if crc32(payload) != u32::from_be_bytes(*stored_checksum) {
        return Err(CodecError::ChecksumMismatch);
    }

    let snapshot = fields.decode(manifest.base.document(), limits)?;

    let mut decisions = Vec::new();
    decisions
        .try_reserve_exact(decision_capacity)
        .map_err(|_| CodecError::BufferUnavailable)?;
    let mut remaining = budget;
    for operation in 1..=decision_count {
        let record = frame.decision(limits, &mut remaining)?;
        let operation =
            OperationId::new(NonZeroU32::new(operation).expect("operations start at one"));
        let mut replacement = String::new();
        replacement
            .try_reserve_exact(record.replacement.len())
            .map_err(|_| CodecError::BufferUnavailable)?;
        replacement.push_str(record.replacement);
        decisions.push(Decision {
            base_revision: record.base_revision,
            range: record.range,
            replacement,
            receipt: Receipt {
                operation,
                station,
                before: record.before,
                after: record.after,
            },
        });
    }
    Ok(Checkpoint {
        revision,
        snapshot,
        decisions,
    })
}

fn replacement_budget(manifest: &Manifest, station: u32) -> Result<u64, CodecError> {
    let &quota = manifest
        .quotas
        .get(&station)
        .ok_or(CodecError::IdentityMismatch)?;
    Ok(4 * u64::from(quota))
}

fn charge_replacement(budget: &mut u64, bytes: u32) -> Result<(), CodecError> {
    *budget = budget
        .checked_sub(u64::from(bytes))
        .ok_or(CodecError::InvalidFormat)?;
    Ok(())
}

fn check_range(range: &Range<usize>, limits: Limits) -> Result<(), CodecError> {
    if range.start > range.end || range.end > limits.max_retained {
        return Err(CodecError::InvalidFormat);
    }
    Ok(())
}

impl<'a> FrameReader<'a> {
    fn decision(
        &mut self,
        limits: Limits,
        budget: &mut u64,
    ) -> Result<DecisionRecord<'a>, CodecError> {
        let base_revision = self.u64()?;
        let range = self.length()?..self.length()?;
        check_range(&range, limits)?;
        let before = self.u32()?;
        let after = self.u32()?;
        let len = self.u32()?;
        charge_replacement(budget, len)?;
        let len = usize::try_from(len).map_err(|_| CodecError::InvalidFormat)?;
        let replacement =
            str::from_utf8(self.bytes(len)?).map_err(|_| CodecError::InvalidFormat)?;
        Ok(DecisionRecord {
            base_revision,
            range,
            before,
            after,
            replacement,
        })
    }
}

struct DecisionRecord<'a> {
    base_revision: u64,
    range: Range<usize>,
    before: u32,
    after: u32,
    replacement: &'a str,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::durable::{CommitStatus, DurableError, DurableWriter, Store};
    use crate::wire::CHARACTER_BYTES;
    use crate::{DocumentId, Rhapsode, Writer};

    const DOCUMENT: DocumentId = DocumentId(1);
    const LIMITS: Limits = Limits::at_most(8);
    const STATION: u32 = 7;

    fn manifest(
        base: Snapshot,
        quotas: BTreeMap<u32, u32>,
        limits: Limits,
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
        let mut replica = Rhapsode::new(document, Writer::assume_exclusive(station), LIMITS);
        replica.insert(0, text).unwrap();
        replica.into_snapshot()
    }

    struct FixedHead(Vec<u8>);

    impl Store for FixedHead {
        type Error = core::convert::Infallible;

        fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
            Ok(Some(self.0.clone()))
        }

        fn commit(&mut self, _: Option<&[u8]>, _: &[u8]) -> Result<CommitStatus, Self::Error> {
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
            Rhapsode::restore(Writer::assume_exclusive(station), base.clone(), LIMITS).unwrap()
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
            DurableWriter::open(
                &manifest,
                Writer::assume_exclusive(STATION),
                FixedHead(head),
            )
            .map(|writer| writer.text())
            .map_err(|error| matches!(error.cause(), DurableError::InconsistentHistory))
        };
        assert_eq!(recover(&|_| ()), Ok(String::from("🦉")));

        let cases: [(&str, Corruption<'_>); 9] = [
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
            Rhapsode::restore(Writer::assume_exclusive(STATION), base.clone(), LIMITS).unwrap();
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
        let recovered = decode(&manifest, STATION, &bytes).unwrap();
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
            manifest(base.clone(), quotas.clone(), Limits::at_most(7), 2),
            manifest(base.clone(), quotas, LIMITS, 3),
            manifest(base, BTreeMap::from([(STATION, 2), (8, 1)]), LIMITS, 2),
        ];
        for manifest in &different {
            assert_eq!(
                decode(manifest, STATION, &bytes).err(),
                Some(CodecError::IdentityMismatch)
            );
        }
        assert_eq!(
            decode(&expected, 8, &bytes).err(),
            Some(CodecError::IdentityMismatch)
        );
    }

    #[test]
    fn rejects_incomplete_and_noncanonical_frames() {
        let base = Snapshot::empty(DOCUMENT);
        let mut replica = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(STATION), LIMITS);
        replica.insert(0, "ab").unwrap();
        let manifest = manifest(base, BTreeMap::from([(STATION, 2)]), LIMITS, 1);
        let decisions = [decision(1, 0, 0..0, "ab", 0, 2)];
        let mut bytes =
            encode(&manifest, STATION, 1, replica.snapshot(), &decisions, None).unwrap();
        for len in 0..bytes.len() {
            assert_eq!(
                decode(&manifest, STATION, &bytes[..len]).err(),
                Some(CodecError::InvalidFormat)
            );
        }

        bytes.truncate(bytes.len() - size_of::<u32>());
        let mut fields = FrameReader(&bytes[CHECKPOINT_V1.len() + 4..]);
        fields.field().unwrap();
        fields.u64().unwrap();
        fields.field().unwrap();
        let characters = bytes.len() - fields.0.len() + 4;
        let journal_count = characters + 2 * CHARACTER_BYTES;
        let mut wrong_version = bytes.clone();
        wrong_version[CHECKPOINT_V1.len() - 1] += 1;
        let mut duplicate_character = bytes.clone();
        duplicate_character.copy_within(
            characters..characters + CHARACTER_BYTES,
            characters + CHARACTER_BYTES,
        );
        let mut surrogate_character = bytes.clone();
        surrogate_character[characters + 12..characters + CHARACTER_BYTES]
            .copy_from_slice(&0xd800u32.to_be_bytes());
        let mut over_operation_limit = bytes.clone();
        over_operation_limit[journal_count..journal_count + 4].copy_from_slice(&2u32.to_be_bytes());
        let mut invalid_utf8 = bytes.clone();
        *invalid_utf8.last_mut().unwrap() = 0xff;
        let mut trailing_bytes = bytes;
        trailing_bytes.push(0);
        for malformed in [
            wrong_version,
            duplicate_character,
            surrogate_character,
            over_operation_limit,
            invalid_utf8,
            trailing_bytes,
        ] {
            let bytes = FrameWriter(malformed).with_checksum().unwrap();
            assert_eq!(
                decode(&manifest, STATION, &bytes).err(),
                Some(CodecError::InvalidFormat)
            );
        }
    }

    #[test]
    fn charges_all_replacement_bytes_to_one_station_budget() {
        let base = Snapshot::empty(DOCUMENT);
        let mut replica = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(STATION), LIMITS);
        replica.insert(0, "🦉").unwrap();
        let manifest = manifest(base, BTreeMap::from([(STATION, 1)]), LIMITS, 2);
        let mut decisions = [
            decision(1, 0, 0..0, "🦉", 0, 1),
            decision(2, 1, 0..0, "", 1, 1),
        ];
        let mut bytes =
            encode(&manifest, STATION, 2, replica.snapshot(), &decisions, None).unwrap();
        assert!(decode(&manifest, STATION, &bytes).is_ok());

        decisions[1].replacement.push('x');
        assert_eq!(
            encode(&manifest, STATION, 2, replica.snapshot(), &decisions, None),
            Err(CodecError::InvalidFormat)
        );
        bytes.truncate(bytes.len() - size_of::<u32>());
        *bytes.last_mut().unwrap() = 1;
        bytes.push(b'x');
        let bytes = FrameWriter(bytes).with_checksum().unwrap();
        assert_eq!(
            decode(&manifest, STATION, &bytes).err(),
            Some(CodecError::InvalidFormat)
        );
    }
}
