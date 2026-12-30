use alloc::vec::Vec;
use core::ops::Range;

use crate::text::Change;
use crate::wire::{FrameError, FrameReader, FrameWriter, crc32, crc32c, crc32c_chained, edits_len};

use super::Manifest;

// Records follow a whole checkpoint in the same head. Integers are big-endian.
//
//   length    u32  bytes of body
//   lead      u32  CRC-32/ISO-HDLC of the seal and the length
//   body
//     revision  u64
//     kind      u8   0 received, 1 decided
//     range     u32, u32  only if decided
//     change    the body of a change
//   checksum  u32  CRC-32C of the seal, length, lead and body
//
// The seal is the checksum that ends the bytes before the record, so a record
// is valid only behind the exact history it was written after, which also names
// its document. The lead tells a damaged length from a record that was cut
// short. A decision's text, dots and base revision follow from its change and
// revision.
const RECEIVED: u8 = 0;
const DECIDED: u8 = 1;
const SEAL_BYTES: usize = 4;
const LEAD_BYTES: usize = 4 + 4;

/// One commit after the checkpoint.
pub(super) struct Record {
    pub(super) revision: u64,
    /// The range that a local decision replaced.
    pub(super) range: Option<Range<usize>>,
    pub(super) change: Change,
}

/// How long a record is whose change has a body of this length.
pub(super) const fn len(decided: bool, change: usize) -> usize {
    LEAD_BYTES + 8 + 1 + if decided { 4 + 4 } else { 0 } + change + 4
}

/// Encodes the record that extends `head`.
pub(super) fn encode(
    head: &[u8],
    revision: u64,
    range: Option<&Range<usize>>,
    change: &Change,
) -> Result<Vec<u8>, FrameError> {
    // Every head ends in the checksum of its last part.
    let seal: &[u8; SEAL_BYTES] = head.last_chunk().ok_or(FrameError::InvalidFormat)?;
    let change_bytes = edits_len(change.runs(), change.removed());
    let decided = range.is_some();
    let body_len =
        size_of::<u64>() + 1 + if decided { 2 * size_of::<u32>() } else { 0 } + change_bytes;
    let body_len_u32 = u32::try_from(body_len).map_err(|_| FrameError::InvalidFormat)?;
    let total = len(decided, change_bytes);
    let mut frame = FrameWriter::with_capacity(total, usize::MAX)?;
    let mut lead = [0u8; SEAL_BYTES + size_of::<u32>()];
    lead[..SEAL_BYTES].copy_from_slice(seal);
    lead[SEAL_BYTES..].copy_from_slice(&body_len_u32.to_be_bytes());
    frame.u32(body_len_u32)?;
    frame.u32(crc32(&lead))?;
    frame.u64(revision)?;
    match range {
        None => frame.bytes(&[RECEIVED])?,
        Some(range) => {
            frame.bytes(&[DECIDED])?;
            frame.length(range.start)?;
            frame.length(range.end)?;
        }
    }
    frame.edits(change)?;
    let checksum = crc32c_chained(seal, &frame.0);
    frame.u32(checksum)?;
    Ok(frame.0)
}

#[cfg(test)]
fn frame(head: &[u8], body: &[u8]) -> Result<Vec<u8>, FrameError> {
    let seal: &[u8; SEAL_BYTES] = head.last_chunk().ok_or(FrameError::InvalidFormat)?;
    let body_len = u32::try_from(body.len()).map_err(|_| FrameError::InvalidFormat)?;
    let mut frame = FrameWriter::with_capacity(LEAD_BYTES + body.len() + 4, usize::MAX)?;
    let mut lead = [0u8; SEAL_BYTES + size_of::<u32>()];
    lead[..SEAL_BYTES].copy_from_slice(seal);
    lead[SEAL_BYTES..].copy_from_slice(&body_len.to_be_bytes());
    frame.u32(body_len)?;
    frame.u32(crc32(&lead))?;
    frame.bytes(body)?;
    let checksum = crc32c_chained(seal, &frame.0);
    frame.u32(checksum)?;
    Ok(frame.0)
}

/// Reads the record at `at`, and where the next one starts.
///
/// `None` is the end of the journal. Bytes may still follow it: the start of a
/// record that was never finished, and so never acknowledged. A record that has
/// all its bytes and fails its checks may have been acknowledged, so it is
/// refused, even as the last one.
pub(super) fn next(
    manifest: &Manifest,
    head: &[u8],
    at: usize,
) -> Result<Option<(Record, usize)>, FrameError> {
    // The seal and the record together.
    let sealed = head
        .get(at.wrapping_sub(SEAL_BYTES)..)
        .ok_or(FrameError::InvalidFormat)?;
    let mut frame = FrameReader(sealed);
    frame.bytes(SEAL_BYTES)?;
    if frame.0.len() < LEAD_BYTES {
        return Ok(None);
    }
    let len = frame.length()?;
    if frame.u32()? != crc32(&sealed[..SEAL_BYTES + 4]) {
        return Err(FrameError::ChecksumMismatch);
    }
    let Some((body, rest)) = frame.0.split_at_checked(len) else {
        return Ok(None);
    };
    let Some((checksum, _)) = rest.split_first_chunk() else {
        return Ok(None);
    };
    let end = SEAL_BYTES + LEAD_BYTES + len;
    if crc32c(&sealed[..end]) != u32::from_be_bytes(*checksum) {
        return Err(FrameError::ChecksumMismatch);
    }

    let mut frame = FrameReader(body);
    let revision = frame.u64()?;
    let range = match *frame.fixed()? {
        [RECEIVED] => None,
        [DECIDED] => Some(frame.length()?..frame.length()?),
        _ => return Err(FrameError::InvalidFormat),
    };
    let record = Record {
        revision,
        range,
        change: Change::from_body(manifest.base.document(), frame, manifest.limits)?,
    };
    Ok(Some((record, at + LEAD_BYTES + len + 4)))
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use core::num::NonZeroU32;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use minerva::metis::{Anchor, RawDot};

    use super::*;
    use crate::durable::{CommitStatus, DurableError, DurableText, OperationId, Store, codec};
    use crate::text::sync::Admission;
    use crate::text::{DocumentId, Snapshot, TextLimits};
    use crate::{Text, Writer};

    const DOCUMENT: DocumentId = DocumentId(1);
    const LIMITS: TextLimits = TextLimits::MAX.with_max_retained(8);
    const STATION: u32 = 7;
    const PEER: u32 = 12;
    const OTHER: u32 = 20;

    /// A store that accepts everything, or declines to append.
    struct Head {
        bytes: Vec<u8>,
        appends: bool,
    }

    impl Store for Head {
        type Error = core::convert::Infallible;

        fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
            Ok(Some(self.bytes.clone()))
        }

        fn commit(&mut self, _: Option<&[u8]>, next: &[u8]) -> Result<CommitStatus, Self::Error> {
            self.bytes = next.to_vec();
            Ok(CommitStatus::Committed)
        }

        fn append(&mut self, _: &[u8], tail: &[u8]) -> Result<bool, Self::Error> {
            self.bytes.extend(tail.iter().filter(|_| self.appends));
            Ok(self.appends)
        }
    }

    // Each case breaks one rule of a record whose checksums hold.
    #[test]
    fn recovery_refuses_every_record_that_no_writer_left() {
        let replica = |station| Text::new(DOCUMENT, Writer::assume_exclusive(station), LIMITS);
        let mut seed = replica(PEER);
        seed.insert(0, "xyz").unwrap();
        let base = seed.snapshot();
        let quotas = [(STATION, 2), (PEER, 1), (OTHER, 1)].into();
        let manifest = Manifest::new(base.clone(), quotas, LIMITS, 2).unwrap();
        let head = codec::encode(&manifest, STATION, 0, base, &[], None).unwrap();
        let recover = |records: &[(u64, Option<Range<usize>>, &Change)]| {
            let mut bytes = head.clone();
            for (revision, range, change) in records {
                let record = encode(&bytes, *revision, range.as_ref(), change).unwrap();
                bytes.extend(record);
            }
            let (writer, appends) = (Writer::assume_exclusive(STATION), false);
            DurableText::open(manifest.clone(), writer, Head { bytes, appends })
                .map(|writer| writer.text())
                .map_err(|error| matches!(error.cause(), DurableError::InconsistentHistory))
        };

        let join = |station, base: &Snapshot| {
            let writer = Writer::assume_exclusive(station);
            Text::restore(base.clone(), writer, LIMITS).unwrap()
        };
        let edit = |range, text| join(STATION, base).replace(range, text).unwrap();
        let mut peer = join(PEER, base);
        let theirs = peer.insert(3, "!").unwrap();
        let ours = edit(1..2, "ab");
        let text = |text| Ok(String::from(text));
        assert_eq!(recover(&[(1, Some(1..2), &ours)]), text("xabz"));
        assert_eq!(recover(&[(1, None, &theirs)]), text("xyz!"));
        let after = join(STATION, peer.snapshot()).replace(1..2, "ab").unwrap();
        let both = [(1, None, &theirs), (2, Some(1..2), &after)];
        assert_eq!(recover(&both), text("xabz!"));

        let nothing = edit(0..0, "");
        let removal = edit(1..2, "");
        let insertion = edit(1..1, "a");
        let longer = edit(1..1, "ab");
        // Another version may pick another anchor for the same place, but no other place.
        let anchored = |anchor| {
            let mut span = insertion.inserted()[0].span;
            assert_ne!(span.anchor, anchor);
            span.anchor = anchor;
            let text = String::from(insertion.run_text(&insertion.inserted()[0]).unwrap());
            Change::from_edit(DOCUMENT, Some((span, text)), insertion.removed().clone())
        };
        let element = |offset| base.sequence().order_at(offset).unwrap().into();
        let same = anchored(Anchor::After(element(0)));
        assert_eq!(recover(&[(1, Some(1..1), &same)]), text("xayz"));
        let misplaced = anchored(Anchor::After(element(2)));
        let absent = anchored(Anchor::After(RawDot::new(OTHER, 1)));
        let foreign = join(OTHER, base).insert(1, "a").unwrap();
        let known = peer.changes_since(&replica(OTHER).claim()).unwrap();
        let mut hidden = join(STATION, base);
        hidden.insert(1, "ab").unwrap();
        hidden.delete(1..3).unwrap();
        let hidden = hidden.changes_since(&base.claim()).unwrap();
        type Records<'a> = &'a [(u64, Option<Range<usize>>, &'a Change)];
        let cases: [(&str, Records<'_>); 17] = [
            ("a revision is not repeated", &[(0, None, &theirs)]),
            ("a revision is not skipped", &[(2, Some(1..2), &ours)]),
            (
                "a decision covers its removals",
                &[(1, Some(2..3), &removal)],
            ),
            ("a decision covers no others", &[(1, Some(1..3), &ours)]),
            (
                "a decision covers what it removes",
                &[(1, Some(1..1), &ours)],
            ),
            (
                "an insertion starts its range",
                &[(1, Some(2..2), &insertion)],
            ),
            ("a range lies in its view", &[(1, Some(4..4), &nothing)]),
            (
                "an insertion ranks above its view",
                &[(1, None, &theirs), (2, Some(1..2), &ours)],
            ),
            (
                "an insertion lands at its range",
                &[(1, Some(1..1), &misplaced)],
            ),
            ("an anchor is held", &[(1, Some(1..1), &absent)]),
            (
                "a decision is the station's own",
                &[(1, Some(1..1), &foreign)],
            ),
            (
                "a decision spends new dots",
                &[(1, Some(1..1), &insertion), (2, Some(2..2), &longer)],
            ),
            (
                "a decision inserts visible text",
                &[(1, Some(1..1), &hidden)],
            ),
            ("own dots need a decision", &[(1, None, &ours)]),
            ("a received change adds history", &[(1, None, &nothing)]),
            ("a received change adds nothing else", &[(1, None, &known)]),
            (
                "decisions stay within their limit",
                &[1, 2, 3].map(|revision| (revision, Some(0..0), &nothing)),
            ),
        ];
        for (rule, records) in cases {
            assert_eq!(recover(records), Err(true), "{rule}");
        }
        // Three dots pass the quota of two.
        assert_eq!(recover(&[(1, Some(0..0), &edit(0..0, "abc"))]), Err(true));
    }

    // A frame of the same body answers for every change, and every limit.
    #[test]
    fn a_change_in_a_record_is_as_canonical_as_in_a_frame() {
        let quotas = [(STATION, 4), (PEER, 4)].into();
        let manifest = Manifest::empty(DOCUMENT, quotas, LIMITS, 1).unwrap();
        let mut ada = Text::new(DOCUMENT, Writer::assume_exclusive(STATION), LIMITS);
        let mut bea = Text::new(DOCUMENT, Writer::assume_exclusive(PEER), LIMITS);
        let seen = ada.insert(0, "abc").unwrap();
        bea.receive(&seen).unwrap();
        ada.receive(&bea.insert(1, "é").unwrap()).unwrap();
        let before = bea.claim();
        bea.receive(&ada.insert(2, "xy").unwrap()).unwrap();
        bea.delete(0..1).unwrap();
        bea.insert(0, "z").unwrap();
        let change = bea.changes_since(&before).unwrap();
        assert_eq!(
            (change.inserted().len(), change.removed().run_count()),
            (2, 1)
        );

        let frame = change.to_bytes().unwrap();
        let (start, body) = frame[..frame.len() - 4].split_at(7 + 16);
        let recorded = |kind: &[u8], body: &[u8]| {
            let seal = [0; SEAL_BYTES];
            let record = [&1u64.to_be_bytes(), kind, body].concat();
            let head = [&seal[..], &super::frame(&seal, &record).unwrap()].concat();
            next(&manifest, &head, SEAL_BYTES).map(|record| record.unwrap().0.change)
        };
        let agree = |body: &[u8]| {
            let framed = FrameWriter::from([start, body].concat())
                .with_checksum()
                .unwrap();
            let decoded = Change::from_bytes(&framed, LIMITS);
            assert_eq!(recorded(&[RECEIVED], body), decoded, "{body:x?}");
        };
        assert_eq!(recorded(&[RECEIVED], body), Ok(change));
        assert_eq!(recorded(&[2], body), Err(FrameError::InvalidFormat));
        for at in 0..body.len() {
            for byte in (0..=9).chain([0x7f, 0x80, 0xff]) {
                let mut other = body.to_vec();
                other[at] = byte;
                agree(&other);
            }
            agree(&body[..at]);
        }
        // The longest of these takes more elements than the limit to explain.
        for more in [1, 100, 1_000] {
            agree(&[body, &[0; 1_000][..more]].concat());
        }
    }

    #[test]
    fn a_record_past_its_bounds_reserves_nothing() {
        let quotas = [(STATION, 8)].into();
        let manifest = Manifest::empty(DOCUMENT, quotas, LIMITS, 1).unwrap();
        // Each of these runs is there, and one more than the limit.
        let mut peer = Text::new(
            DOCUMENT,
            Writer::assume_exclusive(PEER),
            TextLimits::MAX.with_max_retained(9),
        );
        let nothing = peer.claim();
        let edits = [(); 9].map(|()| peer.insert(0, "a").unwrap());
        let change = peer.changes_since(&nothing).unwrap();
        let seal = [0; SEAL_BYTES];
        let over = encode(&seal, 1, None, &change).unwrap();
        // And here the count alone says that there are eight.
        let absent = [&1u64.to_be_bytes()[..], &[RECEIVED], &8u32.to_be_bytes()].concat();
        let absent = frame(&seal, &absent).unwrap();
        // One valid run, in a body as long as nine need.
        let first = edits[0].to_bytes().unwrap();
        let one = &first[7 + 16..first.len() - 4];
        let start = [&1u64.to_be_bytes()[..], &[RECEIVED], one].concat();
        let padded = frame(&seal, &[&start[..], &[0; 8 * 42]].concat()).unwrap();
        let (limit, required) = (8, 9);
        let capacity = FrameError::from(crate::text::TextError::LimitExceeded { limit, required });
        for (record, error) in [
            (over, capacity.clone()),
            (absent, FrameError::InvalidFormat),
            (padded, capacity),
        ] {
            let head = [&seal[..], &record].concat();
            let usage = allocation_counter::measure(|| {
                assert_eq!(next(&manifest, &head, SEAL_BYTES).err(), Some(error));
            });
            assert_eq!(usage.count_total, 0, "{usage:?}");
        }
    }

    #[test]
    fn a_refusal_after_a_declined_append_leaves_the_writer_active() {
        let quotas = [(STATION, 2)].into();
        let manifest = Manifest::empty(DOCUMENT, quotas, LIMITS, 2).unwrap();
        let station = Writer::assume_exclusive(STATION);
        let (bytes, appends) = (Vec::new(), false);
        let store = Head { bytes, appends };
        let mut writer = DurableText::create(manifest.clone(), station, store).unwrap();
        let id = |number| OperationId::new(NonZeroU32::new(number).unwrap());
        writer.insert(id(1), writer.view_version(), 0, "a").unwrap();
        assert_eq!(writer.journal, Some(0));

        // More text than the station can have written cannot be encoded.
        let intent = core::mem::replace(&mut writer.decisions[0].replacement, "a".repeat(9));
        let view = writer.view_version();
        assert!(matches!(
            writer.insert(id(2), view, 1, "b"),
            Err(DurableError::Codec(FrameError::InvalidFormat))
        ));
        writer.decisions[0].replacement = intent;
        writer.insert(id(2), view, 1, "b").unwrap();
        assert_eq!(writer.text(), String::from("ab"));
    }

    #[test]
    fn a_reload_recovers_an_edit_that_could_not_be_applied() {
        let quotas = [(STATION, 2), (PEER, 2)].into();
        let manifest = Manifest::empty(DOCUMENT, quotas, LIMITS, 2).unwrap();
        let station = Writer::assume_exclusive(STATION);
        let (bytes, appends) = (Vec::new(), true);
        let store = Head { bytes, appends };
        let mut writer = DurableText::create(manifest.clone(), station, store).unwrap();
        let mut peer = Text::new(DOCUMENT, Writer::assume_exclusive(PEER), LIMITS);
        let change = peer.insert(0, "a").unwrap();

        writer.receive(&change).unwrap();
        let change = peer.insert(1, "b").unwrap();

        // The view already holds the edit, so applying it panics.
        let admit = |view: &Snapshot| Admission::check(view, STATION, LIMITS, &change).unwrap();
        let admission = admit(writer.snapshot());
        admit(writer.snapshot()).apply(&mut writer.replica.snapshot);
        let attempt = catch_unwind(AssertUnwindSafe(|| writer.commit(admission, None)));
        assert!(attempt.is_err());
        // Not even part of the edit shows.
        assert_eq!(writer.text(), "");
        assert_eq!(
            writer.claim(),
            Text::new(DOCUMENT, Writer::assume_exclusive(PEER), LIMITS).claim()
        );
        let view = writer.view_version();
        assert_eq!(view.revision, 1);
        let id = OperationId::new(NonZeroU32::MIN);
        assert!(matches!(
            writer.insert(id, view, 0, "c"),
            Err(DurableError::Inactive)
        ));
        writer.reload().unwrap();
        assert_eq!(writer.view_version().revision, 2);
        assert_eq!(writer.snapshot(), peer.snapshot());
        writer.insert(id, writer.view_version(), 2, "c").unwrap();
        assert_eq!(writer.text(), "abc");
    }

    #[test]
    fn a_change_too_long_for_a_record_is_never_encoded() {
        const RUNS: usize = 2_000;
        let limits = TextLimits::MAX.with_max_retained(RUNS);
        let manifest = Manifest::empty(DOCUMENT, [(STATION, 1)].into(), limits, 1).unwrap();
        let station = Writer::assume_exclusive(STATION);
        let (bytes, appends) = (Vec::new(), true);
        let store = Head { bytes, appends };
        let mut writer = DurableText::create(manifest.clone(), station, store).unwrap();
        let mut peer = Text::new(DOCUMENT, Writer::assume_exclusive(PEER), limits);
        for _ in 0..RUNS {
            peer.insert(0, "a").unwrap();
        }
        let change = peer.changes_since(&writer.claim()).unwrap();
        let empty = Snapshot::empty(DOCUMENT);
        let admission = Admission::check(&empty, STATION, limits, &change).unwrap();
        let usage = allocation_counter::measure(|| {
            assert!(writer.next_record(1, None, &admission).is_none());
        });
        assert_eq!(usage.count_total, 0);
    }
}
