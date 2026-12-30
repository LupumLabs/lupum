//! Crash-recovery, torn-write, corrupted-tail, and replay-idempotence stress tests
//! for `DurableText` and `Domain`.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io;
use std::num::NonZeroU32;
use std::rc::Rc;

use proptest::prelude::*;
use rhapsode::domain::{
    Change as DomainChange, Domain, DomainError, DomainLimits, Dot, Frames, Resource, Scope,
};
use rhapsode::durable::{
    CommitStatus, DurableError, DurableText, HistoryError, Manifest, OperationId, Receipt, Store,
    ViewVersion,
};
use rhapsode::text::{DocumentId, Snapshot, TextLimits};
use rhapsode::{FrameError, Text, Writer};

const DOCUMENT: DocumentId = DocumentId(0x42);
const STATION: u32 = 1;
const PEER: u32 = 2;
const BASE_AUTHOR: u32 = 10;

fn id(number: u32) -> OperationId {
    OperationId::new(NonZeroU32::new(number).unwrap())
}

fn crc32(bytes: &[u8]) -> u32 {
    let crc = bytes.iter().fold(u32::MAX, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0xedb8_8320 * (crc & 1))
        })
    });
    !crc
}

fn crc32c(bytes: &[u8]) -> u32 {
    let crc = bytes.iter().fold(u32::MAX, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0x82f6_3b78 * (crc & 1))
        })
    });
    !crc
}

fn seal_crc32(payload: &[u8]) -> Vec<u8> {
    [payload, &crc32(payload).to_be_bytes()].concat()
}

/// Seals a journal record (lead CRC-32 + body + CRC-32C) after `head`.
fn seal_journal_record(head: &[u8], body: &[u8]) -> Vec<u8> {
    let seal = head.last_chunk::<4>().expect("head ends with checksum");
    let mut buf = Vec::with_capacity(4 + 8 + body.len() + 4);
    buf.extend_from_slice(seal);
    buf.extend_from_slice(&(body.len() as u32).to_be_bytes());
    let lead = crc32(&buf);
    buf.extend_from_slice(&lead.to_be_bytes());
    buf.extend_from_slice(body);
    let checksum = crc32c(&buf);
    buf.extend_from_slice(&checksum.to_be_bytes());
    buf.drain(..4);
    buf
}

#[derive(Clone, Copy, Debug)]
enum WriteFault {
    /// Fail before changing durable state (simulates crash before rename/append).
    BeforeDurable,
    /// Persist completely, then fail acknowledgement (simulates crash after fsync/rename).
    AfterDurable,
    /// Append only `prefix` bytes of the WAL record, then fail.
    TornAppend(usize),
    /// Append `prefix` real bytes followed by `zeros` preallocated unwritten zero bytes, then fail.
    ZeroExtendedAppend { prefix: usize, zeros: usize },
    /// Append the full record with one flipped byte, then fail.
    CorruptedAppend { byte_offset: usize },
}

#[derive(Default)]
struct CrashSlot {
    head: Option<Vec<u8>>,
    allow_append: bool,
    write_fault: Option<WriteFault>,
    load_failures_remaining: usize,
    replacements: usize,
    appends: usize,
}

#[derive(Clone)]
struct CrashStore(Rc<RefCell<CrashSlot>>);

impl CrashStore {
    fn new(allow_append: bool) -> Self {
        Self(Rc::new(RefCell::new(CrashSlot {
            allow_append,
            ..CrashSlot::default()
        })))
    }

    fn head(&self) -> Option<Vec<u8>> {
        self.0.borrow().head.clone()
    }

    fn set_head(&self, head: Option<Vec<u8>>) {
        self.0.borrow_mut().head = head;
    }

    fn inject_write_fault(&self, fault: WriteFault) {
        self.0.borrow_mut().write_fault = Some(fault);
    }

    fn inject_load_failures(&self, count: usize) {
        self.0.borrow_mut().load_failures_remaining = count;
    }
}

impl Store for CrashStore {
    type Error = io::Error;

    fn load(&mut self) -> io::Result<Option<Vec<u8>>> {
        let mut slot = self.0.borrow_mut();
        if slot.load_failures_remaining > 0 {
            slot.load_failures_remaining -= 1;
            return Err(io::Error::other("injected transient load failure"));
        }
        Ok(slot.head.clone())
    }

    fn commit(&mut self, expected: Option<&[u8]>, next: &[u8]) -> io::Result<CommitStatus> {
        let mut slot = self.0.borrow_mut();
        if slot.head.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        match slot.write_fault.take() {
            Some(WriteFault::BeforeDurable) => Err(io::Error::other("crash before commit")),
            Some(WriteFault::AfterDurable) => {
                slot.head = Some(next.to_vec());
                slot.replacements += 1;
                Err(io::Error::other("crash after commit before ack"))
            }
            Some(other) => {
                // Non-append faults on a full replacement act as crash before durable rename.
                let _ = other;
                Err(io::Error::other("crash during replacement"))
            }
            None => {
                slot.head = Some(next.to_vec());
                slot.replacements += 1;
                Ok(CommitStatus::Committed)
            }
        }
    }

    fn append(&mut self, expected: &[u8], tail: &[u8]) -> io::Result<bool> {
        let mut slot = self.0.borrow_mut();
        if !slot.allow_append {
            return Ok(false);
        }
        if slot.head.as_deref() != Some(expected) {
            return Ok(false);
        }
        let fault = slot.write_fault.take();
        match fault {
            Some(WriteFault::BeforeDurable) => Err(io::Error::other("crash before append")),
            Some(WriteFault::AfterDurable) => {
                slot.head.as_mut().unwrap().extend_from_slice(tail);
                slot.appends += 1;
                Err(io::Error::other("crash after append before ack"))
            }
            Some(WriteFault::TornAppend(prefix)) => {
                let cut = prefix.min(tail.len());
                slot.head.as_mut().unwrap().extend_from_slice(&tail[..cut]);
                Err(io::Error::other("torn append"))
            }
            Some(WriteFault::ZeroExtendedAppend { prefix, zeros }) => {
                let cut = prefix.min(tail.len());
                let head = slot.head.as_mut().unwrap();
                head.extend_from_slice(&tail[..cut]);
                head.resize(head.len() + zeros, 0);
                Err(io::Error::other("zero-extended torn append"))
            }
            Some(WriteFault::CorruptedAppend { byte_offset }) => {
                let mut damaged = tail.to_vec();
                let at = byte_offset % damaged.len();
                damaged[at] ^= 0x80;
                slot.head.as_mut().unwrap().extend_from_slice(&damaged);
                Err(io::Error::other("corrupted append"))
            }
            None => {
                slot.head.as_mut().unwrap().extend_from_slice(tail);
                slot.appends += 1;
                Ok(true)
            }
        }
    }
}

/// Builds a charged base with one visible character `'a'` at `(BASE_AUTHOR, 1)` and one
/// tombstoned character `'x'` at `(BASE_AUTHOR, 2)`.
fn charged_base(limits: TextLimits) -> Snapshot {
    let mut seed = Text::new(DOCUMENT, Writer::assume_exclusive(BASE_AUTHOR), limits);
    seed.insert(0, "ax").unwrap();
    seed.delete(1..2).unwrap();
    seed.into_snapshot()
}

/// Extracts `(station_and_manifest_len, body_start)` from a valid checkpoint frame.
/// Checkpoint header layout: 7B tag + 16B document + 4B body_len = 27B.
const CHECKPOINT_BODY_OFFSET: usize = 7 + 16 + 4;

fn reframe_checkpoint(header_prefix: &[u8], body: &[u8]) -> Vec<u8> {
    let mut raw = Vec::with_capacity(CHECKPOINT_BODY_OFFSET + body.len() + 4);
    raw.extend_from_slice(&header_prefix[..23]);
    raw.extend_from_slice(&(body.len() as u32).to_be_bytes());
    raw.extend_from_slice(body);
    seal_crc32(&raw)
}

#[test]
fn truncated_or_mutated_manifest_tail_in_checkpoint_is_refused_cleanly() {
    let limits = TextLimits::MAX.with_max_retained(12);
    let base = charged_base(limits);
    let quotas = [(STATION, 4), (PEER, 4), (BASE_AUTHOR, 0)].into();
    let authority = Manifest::new(base, quotas, limits, 6).unwrap();

    let store = CrashStore::new(false);
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(STATION),
        store.clone(),
    )
    .unwrap();
    let v0 = writer.view_version();
    let r1 = writer.insert(id(1), v0, 0, "hi").unwrap();
    let valid_head = store.head().unwrap();
    let valid_body_len = u32::from_be_bytes(valid_head[23..27].try_into().unwrap()) as usize;
    let valid_body = &valid_head[CHECKPOINT_BODY_OFFSET..CHECKPOINT_BODY_OFFSET + valid_body_len];

    // The checkpoint body starts with: station (4B) + manifest encoding + revision (8B) + ...
    // Find where the revision (u64 = 1) begins after station + manifest encoding.
    let mut probe = DurableText::open(
        authority.clone(),
        Writer::assume_exclusive(STATION),
        store.clone(),
    )
    .unwrap();
    let rev0_store = CrashStore::new(false);
    let _ = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(STATION),
        rev0_store.clone(),
    )
    .unwrap();
    let rev0_head = rev0_store.head().unwrap();
    let rev0_body_len = u32::from_be_bytes(rev0_head[23..27].try_into().unwrap()) as usize;
    let rev0_body = &rev0_head[CHECKPOINT_BODY_OFFSET..CHECKPOINT_BODY_OFFSET + rev0_body_len];
    // For rev 0: body = 4B station + manifest + 8B rev(0) + 4B decisions(0) + base_snapshot_body.
    let base_frame = charged_base(limits).to_bytes().unwrap();
    let base_snap_body = &base_frame[23..base_frame.len() - 4];
    let manifest_end = rev0_body.len() - base_snap_body.len() - 12;
    assert!(manifest_end > 4, "manifest must follow the 4-byte station");
    assert_eq!(
        &rev0_body[manifest_end..manifest_end + 8],
        &0u64.to_be_bytes()
    );
    assert_eq!(
        &valid_body[manifest_end..manifest_end + 8],
        &1u64.to_be_bytes()
    );

    // Truncate the checkpoint body across station, manifest, and revision header, re-sealed with valid CRC.
    for cut in 0..manifest_end + 8 {
        let truncated = reframe_checkpoint(&valid_head, &valid_body[..cut]);
        store.set_head(Some(truncated.clone()));

        let open_err = DurableText::open(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap_err();
        let reload_err = probe.reload().unwrap_err();
        for err in [open_err.cause(), &reload_err] {
            let expected = if cut < 4 || cut >= manifest_end {
                matches!(err, DurableError::Codec(FrameError::InvalidFormat))
            } else {
                matches!(err, DurableError::ManifestMismatch)
            };
            assert!(
                expected,
                "cut={cut}, manifest_end={manifest_end}, err={err:?}"
            );
        }
        assert_eq!(probe.text(), "hia");
        assert!(matches!(
            probe.insert(id(2), probe.view_version(), 0, "x"),
            Err(DurableError::Inactive)
        ));
        assert_eq!(store.head().as_deref(), Some(truncated.as_slice()));
    }

    // Mutate every byte of the manifest encoding (station + limits + op_limit + quotas + base tail).
    for at in 0..manifest_end {
        let mut mutated_body = valid_body.to_vec();
        mutated_body[at] ^= 0x01;
        let mutated = reframe_checkpoint(&valid_head, &mutated_body);
        store.set_head(Some(mutated));

        let err = DurableText::open(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap_err();
        assert!(
            matches!(err.cause(), DurableError::ManifestMismatch),
            "at={at}, err={:?}",
            err.cause()
        );
    }

    // Restore valid head -> reload recovers and replays idempotently.
    store.set_head(Some(valid_head));
    probe.reload().unwrap();
    assert_eq!(probe.text(), "hia");
    assert_eq!(probe.insert(id(1), v0, 0, "hi").unwrap(), r1);
}

#[test]
fn quota_exceeded_and_base_mismatch_across_live_receive_and_stored_recovery() {
    let limits = TextLimits::MAX.with_max_retained(12);
    let base = charged_base(limits);
    let quotas = [(STATION, 2), (PEER, 1), (BASE_AUTHOR, 0)].into();
    let authority = Manifest::new(base.clone(), quotas, limits, 6).unwrap();

    let store = CrashStore::new(true);
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(STATION),
        store.clone(),
    )
    .unwrap();
    let v0 = writer.view_version();
    let r1 = writer.insert(id(1), v0, 0, "k").unwrap();
    let good_head = store.head().unwrap();
    let good_view = writer.view_version();

    // 1. Live QuotaExceeded via inserted run.
    let mut over_peer =
        Text::restore(base.clone(), Writer::assume_exclusive(PEER), limits).unwrap();
    let over_insert = over_peer.insert(0, "pq").unwrap();
    assert!(matches!(
        writer.receive(&over_insert),
        Err(DurableError::History(HistoryError::QuotaExceeded {
            station: PEER,
            ceiling: 1,
        }))
    ));

    // 2. Live QuotaExceeded via anchor-only reference to an over-quota dot while keeping the
    // local insertion within STATION's ceiling (2) yet ahead of writer's held counter (1).
    // Must refuse with PEER's QuotaExceeded before witnessing, leaving the writer active.
    let mut peer2_at_2 =
        Text::restore(base.clone(), Writer::assume_exclusive(PEER), limits).unwrap();
    peer2_at_2.insert(0, "pq").unwrap(); // "pqa": (PEER, 2) is 'q' at offset 1
    let mut local_ahead = Text::restore(
        peer2_at_2.snapshot().clone(),
        Writer::assume_exclusive(STATION),
        limits,
    )
    .unwrap();
    let _ = local_ahead.insert(0, "k").unwrap(); // "kpqa": (STATION, 1); (PEER, 2) is at offset 2
    let local_on_over_anchor = local_ahead.insert(3, "m").unwrap(); // (STATION, 2) anchored after (PEER, 2)
    assert!(matches!(
        writer.receive(&local_on_over_anchor),
        Err(DurableError::History(HistoryError::QuotaExceeded {
            station: PEER,
            ceiling: 1,
        }))
    ));

    // 3. Live QuotaExceeded via removed-only dot (deleting an over-quota dot).
    let over_delete = peer2_at_2.delete(1..2).unwrap();
    assert!(matches!(
        writer.receive(&over_delete),
        Err(DurableError::History(HistoryError::QuotaExceeded {
            station: PEER,
            ceiling: 1,
        }))
    ));

    // 4. Live QuotaExceeded on changes_since with a claim naming local station ahead of held!
    // Must refuse with QuotaExceeded without fencing the writer.
    let mut ahead_over_claim = Text::new(DOCUMENT, Writer::assume_exclusive(STATION), limits);
    ahead_over_claim.insert(0, "abc").unwrap(); // counter 3 > ceiling 2 AND > held 1
    assert!(matches!(
        writer.changes_since(&ahead_over_claim.claim()),
        Err(DurableError::History(HistoryError::QuotaExceeded {
            station: STATION,
            ceiling: 2,
        }))
    ));

    // 5. Live BaseMismatch: different glyph on visible base dot, visible glyph on tombstoned base dot,
    // and different locus on base dot.
    let mut wrong_visible = Text::new(DOCUMENT, Writer::assume_exclusive(BASE_AUTHOR), limits);
    let bad_glyph = wrong_visible.insert(0, "b").unwrap();
    assert!(matches!(
        writer.receive(&bad_glyph),
        Err(DurableError::History(HistoryError::BaseMismatch(dot)))
            if dot == Dot::from_parts(BASE_AUTHOR, 1).unwrap()
    ));

    // Visible glyph `'x'` on dot `(BASE_AUTHOR, 2)` which is tombstoned in `base`.
    let mut unremoved_base = Text::new(DOCUMENT, Writer::assume_exclusive(BASE_AUTHOR), limits);
    unremoved_base.insert(0, "ax").unwrap();
    assert!(matches!(
        writer.receive(&unremoved_base.snapshot().into()),
        Err(DurableError::History(HistoryError::BaseMismatch(dot)))
            if dot == Dot::from_parts(BASE_AUTHOR, 2).unwrap()
    ));

    // Different locus (anchor) on tombstoned base dot `(BASE_AUTHOR, 2)`: insert before `'a'` instead of after.
    let mut wrong_locus = Text::new(DOCUMENT, Writer::assume_exclusive(BASE_AUTHOR), limits);
    wrong_locus.insert(0, "a").unwrap();
    wrong_locus.insert(0, "x").unwrap(); // anchored Before(1) instead of After(1)
    wrong_locus.delete(0..1).unwrap(); // tombstoned just like base, but wrong locus!
    assert!(matches!(
        writer.receive(&wrong_locus.snapshot().into()),
        Err(DurableError::History(HistoryError::BaseMismatch(dot)))
            if dot == Dot::from_parts(BASE_AUTHOR, 2).unwrap()
    ));

    // None of those refusals mutated state, wrote to store, or disabled/fenced the writer!
    assert_eq!(store.head().as_deref(), Some(good_head.as_slice()));
    assert_eq!(writer.view_version(), good_view);
    assert_eq!(writer.text(), "ka");

    // 6. Stored WAL record carrying QuotaExceeded or BaseMismatch is refused on open & reload.
    for bad_change in [&over_insert, &bad_glyph, &wrong_locus.snapshot().into()] {
        let change_bytes = bad_change.to_bytes().unwrap();
        // Text change frame: 7B tag + 16B doc + body + 4B crc.
        let change_body = &change_bytes[23..change_bytes.len() - 4];
        let mut rec_body = Vec::new();
        rec_body.extend_from_slice(&(good_view.revision + 1).to_be_bytes());
        rec_body.push(0); // RECEIVED
        rec_body.extend_from_slice(change_body);
        let mut forged = good_head.clone();
        forged.extend_from_slice(&seal_journal_record(&good_head, &rec_body));
        store.set_head(Some(forged));

        let open_err = DurableText::open(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap_err();
        assert!(matches!(
            open_err.cause(),
            DurableError::InconsistentHistory
        ));
        assert!(matches!(
            writer.reload(),
            Err(DurableError::InconsistentHistory)
        ));
    }

    // 7. Stored whole checkpoint whose snapshot violates QuotaExceeded or BaseMismatch is refused
    // with the exact HistoryError variant on both open and reload.
    let clean_rev0 = CrashStore::new(false);
    let _ = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(STATION),
        clean_rev0.clone(),
    )
    .unwrap();
    let rev0_head = clean_rev0.head().unwrap();
    let rev0_body_len = u32::from_be_bytes(rev0_head[23..27].try_into().unwrap()) as usize;
    let rev0_body = &rev0_head[CHECKPOINT_BODY_OFFSET..CHECKPOINT_BODY_OFFSET + rev0_body_len];
    let base_frame = base.to_bytes().unwrap();
    let base_snap_body = &base_frame[23..base_frame.len() - 4];
    // rev0_body ends with: revision(8) + decisions_count(4) + base_snap_body.
    let prefix_before_rev = &rev0_body[..rev0_body.len() - base_snap_body.len() - 12];

    for (bad_snap, expect_quota) in [
        (over_peer.snapshot().clone(), true),
        (unremoved_base.snapshot().clone(), false),
        (wrong_locus.snapshot().clone(), false),
    ] {
        let snap_frame = bad_snap.to_bytes().unwrap();
        let snap_body = &snap_frame[23..snap_frame.len() - 4];
        let mut forged_body = Vec::new();
        forged_body.extend_from_slice(prefix_before_rev);
        forged_body.extend_from_slice(&1u64.to_be_bytes()); // revision 1
        forged_body.extend_from_slice(&0u32.to_be_bytes()); // 0 decisions
        forged_body.extend_from_slice(snap_body);
        let forged = reframe_checkpoint(&rev0_head, &forged_body);
        store.set_head(Some(forged));

        let open_err = DurableText::open(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap_err();
        let reload_err = writer.reload().unwrap_err();
        for err in [open_err.cause(), &reload_err] {
            if expect_quota {
                assert!(
                    matches!(
                        err,
                        DurableError::History(HistoryError::QuotaExceeded {
                            station: PEER,
                            ceiling: 1,
                        })
                    ),
                    "expected QuotaExceeded, got {err:?}"
                );
            } else {
                assert!(
                    matches!(err, DurableError::History(HistoryError::BaseMismatch(_))),
                    "expected BaseMismatch, got {err:?}"
                );
            }
        }
    }

    // Restoring the valid head lets reload recover and replay idempotently, and new edits proceed.
    store.set_head(Some(good_head));
    writer.reload().unwrap();
    assert_eq!(writer.insert(id(1), v0, 0, "k").unwrap(), r1);
    let r2 = writer.insert(id(2), writer.view_version(), 1, "m").unwrap();
    assert_eq!(r2.first_dot().unwrap().counter(), 2);
    assert_eq!(writer.text(), "kma");
}

#[test]
fn load_failed_and_torn_or_zero_extended_wal_tails_preserve_replay_idempotence() {
    let limits = TextLimits::MAX.with_max_retained(16);
    let authority = Manifest::empty(DOCUMENT, [(STATION, 8)].into(), limits, 8).unwrap();

    // Capture exact length of a WAL record for edit 2.
    let probe_store = CrashStore::new(true);
    let mut probe = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(STATION),
        probe_store.clone(),
    )
    .unwrap();
    probe.insert(id(1), probe.view_version(), 0, "a").unwrap();
    let len_after_1 = probe_store.head().unwrap().len();
    let v1 = probe.view_version();
    let expected_r2 = probe.replace(id(2), v1, 0..1, "é🦉").unwrap();
    let record_len = probe_store.head().unwrap().len() - len_after_1;

    // 1. Torn append at every cut 0..=record_len, followed by 2 consecutive LoadFailed errors,
    // then reload + exact replay.
    for cut in 0..=record_len {
        let store = CrashStore::new(true);
        let mut writer = DurableText::create(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap();
        writer.insert(id(1), writer.view_version(), 0, "a").unwrap();
        let view = writer.view_version();

        store.inject_write_fault(WriteFault::TornAppend(cut));
        assert!(matches!(
            writer.replace(id(2), view, 0..1, "é🦉"),
            Err(DurableError::OutcomeUnknown(_))
        ));
        assert_eq!(writer.text(), "a");

        // Consecutive LoadFailed errors leave the writer inactive and state intact.
        store.inject_load_failures(2);
        for _ in 0..2 {
            assert!(matches!(writer.reload(), Err(DurableError::LoadFailed(_))));
            assert!(matches!(
                writer.replace(id(2), view, 0..1, "é🦉"),
                Err(DurableError::Inactive)
            ));
            assert_eq!(writer.text(), "a");
        }

        // Recovery succeeds once load works.
        writer.reload().unwrap();
        let landed = cut == record_len;
        assert_eq!(
            writer.receipt(id(2), view, &(0..1), "é🦉").unwrap(),
            landed.then_some(expected_r2)
        );
        assert_eq!(writer.text(), if landed { "é🦉" } else { "a" });
        // Idempotent replay produces the exact same receipt and final state in both cases.
        let r2 = writer.replace(id(2), view, 0..1, "é🦉").unwrap();
        assert_eq!(r2, expected_r2);
        assert_eq!(
            writer.replace(id(2), view, 0..1, "é🦉").unwrap(),
            expected_r2
        );
        assert_eq!(writer.text(), "é🦉");
        // Reopened handle agrees completely.
        let reopened = DurableText::open(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap();
        assert_eq!(reopened.snapshot(), writer.snapshot());
    }

    // 2. Zero-extended torn tails: < 8 bytes total are indistinguishable from a cut lead and
    // safely ignored; >= 8 zero bytes (with prefix 0 or partial prefix) fail lead or CRC-32C
    // checks and are refused with ChecksumMismatch.
    for (prefix, zeros, expect_ignored) in [
        (0usize, 1usize, true),
        (0, 7, true),
        (0, 8, false),
        (0, 16, false),
        (0, record_len, false),
        (4, 8, false),
        (8, record_len - 8, false),
        (record_len / 2, record_len - record_len / 2, false),
    ] {
        let store = CrashStore::new(true);
        let mut writer = DurableText::create(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap();
        writer.insert(id(1), writer.view_version(), 0, "a").unwrap();
        let clean_head = store.head().unwrap();
        let view = writer.view_version();

        store.inject_write_fault(WriteFault::ZeroExtendedAppend { prefix, zeros });
        assert!(matches!(
            writer.replace(id(2), view, 0..1, "é🦉"),
            Err(DurableError::OutcomeUnknown(_))
        ));
        if expect_ignored {
            writer.reload().unwrap();
            assert_eq!(writer.text(), "a");
            assert_eq!(
                writer.replace(id(2), view, 0..1, "é🦉").unwrap(),
                expected_r2
            );
        } else {
            assert!(
                matches!(
                    writer.reload(),
                    Err(DurableError::Codec(FrameError::ChecksumMismatch))
                ),
                "prefix={prefix}, zeros={zeros}"
            );
            assert!(matches!(
                writer.replace(id(2), view, 0..1, "é🦉"),
                Err(DurableError::Inactive)
            ));
            // Restoring the clean pre-damage bytes recovers cleanly.
            store.set_head(Some(clean_head));
            writer.reload().unwrap();
            assert_eq!(
                writer.replace(id(2), view, 0..1, "é🦉").unwrap(),
                expected_r2
            );
        }
    }

    // 3. Corrupted full append (1 bit flipped anywhere in lead, body, or CRC-32C) is refused.
    for offset in [0, 4, 8, record_len / 2, record_len - 1] {
        let store = CrashStore::new(true);
        let mut writer = DurableText::create(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        )
        .unwrap();
        writer.insert(id(1), writer.view_version(), 0, "a").unwrap();
        let view = writer.view_version();
        store.inject_write_fault(WriteFault::CorruptedAppend {
            byte_offset: offset,
        });
        assert!(matches!(
            writer.replace(id(2), view, 0..1, "é🦉"),
            Err(DurableError::OutcomeUnknown(_))
        ));
        assert!(matches!(
            writer.reload(),
            Err(DurableError::Codec(FrameError::ChecksumMismatch))
        ));
    }
}

#[test]
fn explicit_torn_append_cut_lead_vs_valid_lead_crc_truncated_body() {
    let limits = TextLimits::MAX.with_max_retained(32);
    let authority = Manifest::empty(DOCUMENT, [(STATION, 16)].into(), limits, 16).unwrap();

    // Capture the clean checkpoint after edit 1 and the exact sealed WAL record for edit 2.
    let probe_store = CrashStore::new(true);
    let mut probe = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(STATION),
        probe_store.clone(),
    )
    .unwrap();
    probe
        .insert(id(1), probe.view_version(), 0, "hello")
        .unwrap();
    let base_checkpoint = probe_store.head().unwrap();
    let v1 = probe.view_version();
    let expected_r2 = probe.insert(id(2), v1, 5, " world🦉").unwrap();
    let full_after_2 = probe_store.head().unwrap();
    let record = &full_after_2[base_checkpoint.len()..];
    assert!(
        record.len() > 16,
        "WAL record must have 8-byte lead + body + 4-byte CRC"
    );

    // Verify the 8-byte lead checksum itself is valid against the base checkpoint's tail seal.
    let body_len = u32::from_be_bytes(record[0..4].try_into().unwrap()) as usize;
    assert_eq!(record.len(), 8 + body_len + 4);
    let mut lead_input = Vec::with_capacity(8);
    lead_input.extend_from_slice(&base_checkpoint[base_checkpoint.len() - 4..]);
    lead_input.extend_from_slice(&record[0..4]);
    assert_eq!(
        crc32(&lead_input).to_be_bytes(),
        record[4..8],
        "captured WAL record must carry a valid 8-byte lead CRC"
    );

    // Explicit cases:
    // - `< 8` bytes: cut lead header (`1`, `4`, `7`)
    // - `>= 8` bytes: complete valid lead CRC + truncated body/checksum (`8`, `9`, `8 + body_len / 2`, `record.len() - 1`)
    for cut in [1usize, 4, 7, 8, 9, 8 + body_len / 2, record.len() - 1] {
        let mut torn_bytes = base_checkpoint.clone();
        torn_bytes.extend_from_slice(&record[..cut]);

        // 1. Fresh `DurableText::open` over the torn tail recovers cleanly to edit 1.
        let open_store = CrashStore::new(true);
        open_store.set_head(Some(torn_bytes.clone()));
        let mut opened = DurableText::open(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            open_store.clone(),
        )
        .unwrap();
        assert_eq!(opened.text(), "hello", "cut={cut}");
        assert_eq!(
            opened.receipt(id(2), v1, &(5..5), " world🦉").unwrap(),
            None
        );
        assert_eq!(
            opened.insert(id(2), v1, 5, " world🦉").unwrap(),
            expected_r2
        );
        let v2 = opened.view_version();
        opened.insert(id(3), v2, opened.len(), "!").unwrap();
        assert_eq!(opened.text(), "hello world🦉!");

        // 2. Live handle experiencing `TornAppend(cut)` -> `OutcomeUnknown` -> `reload()`
        // recovers cleanly to edit 1 and replays edit 2 + commits edit 3 cleanly.
        let live_store = CrashStore::new(true);
        let mut writer = DurableText::create(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            live_store.clone(),
        )
        .unwrap();
        writer
            .insert(id(1), writer.view_version(), 0, "hello")
            .unwrap();
        live_store.inject_write_fault(WriteFault::TornAppend(cut));
        assert!(matches!(
            writer.insert(id(2), v1, 5, " world🦉"),
            Err(DurableError::OutcomeUnknown(_))
        ));
        writer.reload().unwrap();
        assert_eq!(writer.text(), "hello", "reload cut={cut}");
        assert_eq!(
            writer.receipt(id(2), v1, &(5..5), " world🦉").unwrap(),
            None
        );
        assert_eq!(
            writer.insert(id(2), v1, 5, " world🦉").unwrap(),
            expected_r2
        );
        let v2_live = writer.view_version();
        writer.insert(id(3), v2_live, writer.len(), "!").unwrap();
        assert_eq!(writer.text(), "hello world🦉!");
    }
}

#[derive(Clone, Debug)]
enum DurableOp {
    Edit {
        start: prop::sample::Index,
        len: usize,
        text: String,
        fault: Option<u8>,
        load_fails: u8,
    },
    PeerSync {
        text: String,
        fault: Option<u8>,
        load_fails: u8,
    },
    InvalidPeerQuota,
    InvalidPeerBase,
    ReplayPrevious(prop::sample::Index),
    Reopen,
}

fn durable_op() -> impl Strategy<Value = DurableOp> {
    let fault = prop_oneof![
        4 => Just(None),
        1 => (0u8..5).prop_map(Some),
    ];
    prop_oneof![
        5 => (any::<prop::sample::Index>(), 0usize..3, "[a-c🦉]{0,3}", fault.clone(), 0u8..3)
            .prop_map(|(start, len, text, fault, load_fails)| DurableOp::Edit {
                start, len, text, fault, load_fails
            }),
        2 => ("[x-z]{1,2}", fault, 0u8..2)
            .prop_map(|(text, fault, load_fails)| DurableOp::PeerSync {
                text, fault, load_fails
            }),
        1 => Just(DurableOp::InvalidPeerQuota),
        1 => Just(DurableOp::InvalidPeerBase),
        2 => any::<prop::sample::Index>().prop_map(DurableOp::ReplayPrevious),
        1 => Just(DurableOp::Reopen),
    ]
}

proptest! {
    #[test]
    fn durable_crash_recovery_preserves_receipts_and_replay_idempotence(
        ops in prop::collection::vec(durable_op(), 1..40),
    ) {
        let limits = TextLimits::MAX.with_max_retained(300);
        let base = charged_base(limits);
        let quotas = [(STATION, 140), (PEER, 140), (BASE_AUTHOR, 0)].into();
        let authority = Manifest::new(base.clone(), quotas, limits, 120).unwrap();

        let store = CrashStore::new(true);
        let mut writer = DurableText::create(
            authority.clone(),
            Writer::assume_exclusive(STATION),
            store.clone(),
        ).unwrap();
        let mut peer = Text::restore(base.clone(), Writer::assume_exclusive(PEER), limits).unwrap();
        let mut peer_inserted = 0usize;
        let mut decided: Vec<(OperationId, ViewVersion, std::ops::Range<usize>, String, Receipt)> =
            Vec::new();

        let decode_fault = |code: u8| match code {
            0 => WriteFault::BeforeDurable,
            1 => WriteFault::AfterDurable,
            2 => WriteFault::TornAppend(0),
            3 => WriteFault::TornAppend(7),
            _ => WriteFault::TornAppend(17),
        };

        for op in ops {
            match op {
                DurableOp::Edit { start, len, text, fault, load_fails } => {
                    let Some(next) = writer.next_operation() else { continue };
                    let view = writer.view_version();
                    let cur_len = writer.len();
                    let s = start.index(cur_len + 1);
                    let e = (s + len).min(cur_len);
                    let range = s..e;
                    let injected = fault.map(decode_fault);
                    if let Some(write_fault) = injected {
                        store.inject_write_fault(write_fault);
                    }
                    let attempt = writer.replace(next, view, range.clone(), &text);
                    let receipt = match attempt {
                        Ok(receipt) => {
                            prop_assert!(injected.is_none());
                            prop_assert_eq!(writer.view_version().revision, view.revision + 1);
                            receipt
                        }
                        Err(DurableError::OutcomeUnknown(_)) => {
                            let landed = matches!(injected, Some(WriteFault::AfterDurable));
                            store.inject_load_failures(usize::from(load_fails));
                            for _ in 0..load_fails {
                                prop_assert!(matches!(writer.reload(), Err(DurableError::LoadFailed(_))));
                            }
                            writer.reload().unwrap();
                            // Verify receipt presence and revision match the injected fault outcome
                            // before replaying replace().
                            let recovered_receipt = writer.receipt(next, view, &range, &text).unwrap();
                            prop_assert_eq!(recovered_receipt.is_some(), landed);
                            prop_assert_eq!(
                                writer.view_version().revision,
                                view.revision + u64::from(landed)
                            );
                            // Exact replay after recovery must resolve to one receipt and one revision.
                            let r = writer.replace(next, view, range.clone(), &text).unwrap();
                            if let Some(existing) = recovered_receipt {
                                prop_assert_eq!(r, existing);
                            }
                            prop_assert_eq!(writer.view_version().revision, view.revision + 1);
                            prop_assert_eq!(writer.replace(next, view, range.clone(), &text).unwrap(), r);
                            prop_assert_eq!(writer.view_version().revision, view.revision + 1);
                            r
                        }
                        Err(other) => {
                            return Err(TestCaseError::fail(format!(
                                "unexpected edit error: {other:?}"
                            )));
                        }
                    };
                    decided.push((next, view, range, text, receipt));
                }
                DurableOp::PeerSync { text, fault, load_fails } => {
                    let chars = text.chars().count();
                    if peer_inserted + chars > 140 {
                        continue;
                    }
                    peer_inserted += chars;
                    let change = peer.insert(0, &text).unwrap();
                    let prev_rev = writer.view_version().revision;
                    let injected = fault.map(decode_fault);
                    if let Some(write_fault) = injected {
                        store.inject_write_fault(write_fault);
                    }
                    match writer.receive(&change) {
                        Ok(learned) => {
                            prop_assert!(injected.is_none());
                            prop_assert!(learned, "fresh peer change must report learned=true");
                            prop_assert_eq!(writer.view_version().revision, prev_rev + 1);
                        }
                        Err(DurableError::OutcomeUnknown(_)) => {
                            let landed = matches!(injected, Some(WriteFault::AfterDurable));
                            store.inject_load_failures(usize::from(load_fails));
                            for _ in 0..load_fails {
                                prop_assert!(matches!(writer.reload(), Err(DurableError::LoadFailed(_))));
                            }
                            writer.reload().unwrap();
                            prop_assert_eq!(
                                writer.view_version().revision,
                                prev_rev + u64::from(landed)
                            );
                            let retry_learned = writer.receive(&change).unwrap();
                            prop_assert_eq!(retry_learned, !landed);
                            prop_assert_eq!(writer.view_version().revision, prev_rev + 1);
                            // Second delivery is always idempotent.
                            prop_assert!(!writer.receive(&change).unwrap());
                            prop_assert_eq!(writer.view_version().revision, prev_rev + 1);
                        }
                        Err(other) => {
                            return Err(TestCaseError::fail(format!(
                                "unexpected receive error: {other:?}"
                            )));
                        }
                    }
                }
                DurableOp::InvalidPeerQuota => {
                    let before_snap = writer.snapshot().clone();
                    let before_view = writer.view_version();
                    let mut bad = Text::new(DOCUMENT, Writer::assume_exclusive(99), limits);
                    let change = bad.insert(0, "q").unwrap();
                    prop_assert!(matches!(
                        writer.receive(&change),
                        Err(DurableError::History(HistoryError::NotEnrolled(99)))
                    ));
                    prop_assert_eq!(writer.snapshot(), &before_snap);
                    prop_assert_eq!(writer.view_version(), before_view);
                }
                DurableOp::InvalidPeerBase => {
                    let before_snap = writer.snapshot().clone();
                    let before_view = writer.view_version();
                    let mut bad = Text::new(DOCUMENT, Writer::assume_exclusive(BASE_AUTHOR), limits);
                    let change = bad.insert(0, "z").unwrap();
                    prop_assert!(matches!(
                        writer.receive(&change),
                        Err(DurableError::History(HistoryError::BaseMismatch(_)))
                    ));
                    prop_assert_eq!(writer.snapshot(), &before_snap);
                    prop_assert_eq!(writer.view_version(), before_view);
                }
                DurableOp::ReplayPrevious(pick) => {
                    if decided.is_empty() {
                        continue;
                    }
                    let (op_id, view, range, text, expected) = &decided[pick.index(decided.len())];
                    let before_rev = writer.view_version().revision;
                    prop_assert_eq!(writer.receipt(*op_id, *view, range, text).unwrap(), Some(*expected));
                    prop_assert_eq!(writer.replace(*op_id, *view, range.clone(), text).unwrap(), *expected);
                    prop_assert_eq!(writer.view_version().revision, before_rev);
                }
                DurableOp::Reopen => {
                    let snap = writer.snapshot().clone();
                    let view = writer.view_version();
                    writer = DurableText::open(
                        authority.clone(),
                        Writer::assume_exclusive(STATION),
                        store.clone(),
                    ).unwrap();
                    prop_assert_eq!(writer.snapshot(), &snap);
                    prop_assert_eq!(writer.view_version(), view);
                }
            }
        }

        // Final reopened handle agrees on view version, every stored receipt, and snapshot.
        let mut final_writer = DurableText::open(
            authority,
            Writer::assume_exclusive(STATION),
            store,
        ).unwrap();
        let final_view = writer.view_version();
        prop_assert_eq!(final_writer.view_version(), final_view);
        prop_assert_eq!(final_writer.snapshot(), writer.snapshot());
        for (op_id, view, range, text, expected) in &decided {
            prop_assert_eq!(
                final_writer.receipt(*op_id, *view, range, text).unwrap(),
                Some(*expected)
            );
            prop_assert_eq!(final_writer.replace(*op_id, *view, range.clone(), text).unwrap(), *expected);
            prop_assert_eq!(final_writer.view_version(), final_view);
        }
    }
}

#[test]
fn domain_persisted_snapshot_and_wal_tails_recover_cleanly_on_truncation_and_corruption() {
    let scope = Scope {
        object: 7,
        domain: 3,
        generation: 1,
    };
    let frames = Frames::records(1 << 20);
    let limits = DomainLimits::default();
    let mut live = Domain::<Vec<u8>>::new(limits);
    let w1 = Writer::assume_exclusive(1);
    let w2 = Writer::assume_exclusive(2);

    // Base state persisted as a snapshot.
    let (d1, p1) = live.write(&w1, b"alpha".to_vec(), []).unwrap();
    p1.commit().unwrap();
    let snap_bytes = frames.encode_snapshot(scope, &live.snapshot()).unwrap();

    // Subsequent writes persisted as an append-only log of length-prefixed Change frames.
    let mut wal_frames: Vec<Vec<u8>> = Vec::new();
    let (d2, p2) = live.write(&w1, b"beta".to_vec(), [d1]).unwrap();
    let c2 = frames.encode_change(scope, &p2.change()).unwrap();
    p2.commit().unwrap();
    wal_frames.push(c2);

    let (d3, p3) = live.write(&w2, b"gamma".to_vec(), []).unwrap();
    let c3 = frames.encode_change(scope, &p3.change()).unwrap();
    p3.commit().unwrap();
    wal_frames.push(c3);

    // Dropping an uncommitted Ready preview leaves Domain completely untouched (no dot spent).
    let before_drop = live.clone();
    let (uncommitted_dot, uncommitted) = live.write(&w1, b"dropped".to_vec(), [d2]).unwrap();
    let ready = uncommitted.ready().unwrap();
    drop(ready);
    assert_eq!(live, before_drop);
    // Next write reuses the uncommitted dot cleanly.
    let (d4, p4) = live.write(&w1, b"delta".to_vec(), [d2]).unwrap();
    assert_eq!(d4, uncommitted_dot);
    let c4 = frames.encode_change(scope, &p4.change()).unwrap();
    p4.commit().unwrap();
    wal_frames.push(c4);

    // 1. Every truncation and single-byte corruption of the persisted snapshot frame is refused.
    for cut in 0..snap_bytes.len() {
        let err = frames
            .decode_snapshot::<Vec<u8>>(&snap_bytes[..cut])
            .unwrap_err();
        assert!(matches!(
            err,
            FrameError::InvalidFormat | FrameError::ChecksumMismatch
        ));
    }
    for byte_at in 0..snap_bytes.len() {
        let mut damaged = snap_bytes.clone();
        damaged[byte_at] ^= 0x01;
        let err = frames.decode_snapshot::<Vec<u8>>(&damaged).unwrap_err();
        let expected = if byte_at < 4 {
            FrameError::InvalidFormat
        } else {
            FrameError::ChecksumMismatch
        };
        assert_eq!(err, expected, "snapshot byte_at={byte_at}");
    }

    // 2. Torn or corrupted final WAL record: replay valid prefix, refuse truncated or corrupted
    // tail at every byte offset, and verify recovery converges once the full frame is re-delivered.
    let last_frame = wal_frames.last().unwrap();
    for byte_at in 0..last_frame.len() {
        let mut damaged = last_frame.clone();
        damaged[byte_at] ^= 0x01;
        let err = frames.decode_change::<Vec<u8>>(&damaged).unwrap_err();
        let expected = if byte_at < 4 {
            FrameError::InvalidFormat
        } else {
            FrameError::ChecksumMismatch
        };
        assert_eq!(err, expected, "wal byte_at={byte_at}");
    }
    for cut in 1..last_frame.len() {
        let mut recovered = Domain::<Vec<u8>>::new(limits);
        let (s, snap) = frames.decode_snapshot::<Vec<u8>>(&snap_bytes).unwrap();
        assert_eq!(s, scope);
        recovered.preview(&snap).unwrap().commit().unwrap();

        for frame in &wal_frames[..wal_frames.len() - 1] {
            let (_, ch) = frames.decode_change::<Vec<u8>>(frame).unwrap();
            recovered.preview(&ch).unwrap().commit().unwrap();
        }
        let state_before_torn = recovered.clone();
        assert!(frames.decode_change::<Vec<u8>>(&last_frame[..cut]).is_err());
        assert_eq!(recovered, state_before_torn);

        // Replaying the full final frame (and replaying earlier frames twice) converges identically.
        let (_, full_last) = frames.decode_change::<Vec<u8>>(last_frame).unwrap();
        recovered.preview(&full_last).unwrap().commit().unwrap();
        for frame in &wal_frames {
            let (_, ch) = frames.decode_change::<Vec<u8>>(frame).unwrap();
            let effect = recovered.preview(&ch).unwrap().commit().unwrap();
            assert!(effect.added.is_empty() && effect.removed.is_empty());
        }
        assert_eq!(recovered, live);
    }

    // 3. Refusals (LimitExceeded and Conflict) leave the recovering Domain completely unchanged.
    let tight = DomainLimits::default().with_max_live(1);
    let mut bounded = Domain::<Vec<u8>>::new(tight);
    let (_, snap) = frames.decode_snapshot::<Vec<u8>>(&snap_bytes).unwrap();
    bounded.preview(&snap).unwrap().commit().unwrap();
    let (_, ch2) = frames.decode_change::<Vec<u8>>(&wal_frames[0]).unwrap();
    bounded.preview(&ch2).unwrap().commit().unwrap();
    let (_, ch3) = frames.decode_change::<Vec<u8>>(&wal_frames[1]).unwrap();
    let before_refusal = bounded.clone();
    assert_eq!(
        bounded.preview(&ch3).unwrap().ready().unwrap_err(),
        DomainError::LimitExceeded {
            resource: Resource::Live,
            limit: 1,
            required: 2,
        }
    );
    assert_eq!(bounded, before_refusal);

    // Conflict refusal leaves Domain unchanged; retiring the conflicting dot unblocks replay.
    let mut conflicting = Domain::<Vec<u8>>::new(limits);
    let mut forged_writer = Domain::<Vec<u8>>::new(limits);
    forged_writer
        .write(&w2, b"OTHER".to_vec(), [])
        .unwrap()
        .1
        .commit()
        .unwrap();
    conflicting
        .preview(&forged_writer.snapshot())
        .unwrap()
        .commit()
        .unwrap();
    let before_conflict = conflicting.clone();
    assert_eq!(
        conflicting.preview(&ch3).unwrap_err(),
        DomainError::Conflict { dot: d3 }
    );
    assert_eq!(conflicting, before_conflict);
    conflicting.retire([d3]).unwrap().commit().unwrap();
    conflicting.preview(&ch3).unwrap().commit().unwrap();
    assert_eq!(conflicting.get(d3), None);
}

proptest! {
    #[test]
    fn domain_wal_replay_is_idempotent_across_splits_shuffles_and_joins(
        ops in prop::collection::vec((1u32..4, "[a-d]{1,4}", any::<bool>()), 1..25),
        split_budget in 1usize..4,
    ) {
        let scope = Scope { object: 1, domain: 2, generation: 0 };
        let frames = Frames::records(1 << 20);
        let limits = DomainLimits::default();
        let mut origin = Domain::<Vec<u8>>::new(limits);
        let mut live_dots: Vec<Dot> = Vec::new();
        let mut log: Vec<Vec<u8>> = Vec::new();

        for (station, payload, retire_prev) in ops {
            let writer = Writer::assume_exclusive(station);
            let replaces: Vec<Dot> = if retire_prev && !live_dots.is_empty() {
                vec![live_dots.remove(0)]
            } else {
                Vec::new()
            };
            let (dot, preview) = origin.write(&writer, payload.into_bytes(), replaces).unwrap();
            log.push(frames.encode_change(scope, &preview.change()).unwrap());
            preview.commit().unwrap();
            live_dots.push(dot);
        }

        // Decode all WAL frames, split each into bounded chunks, replay in reverse + duplicate,
        // and also replay joined chunks onto a second domain.
        let mut chunks: Vec<DomainChange<Vec<u8>>> = Vec::new();
        for raw in &log {
            let (_, change) = frames.decode_change::<Vec<u8>>(raw).unwrap();
            chunks.extend(change.split(split_budget, |_| 1));
        }

        // Reverse delivery alone must converge completely.
        let mut replayed = Domain::<Vec<u8>>::new(limits);
        for chunk in chunks.iter().rev() {
            let raw = frames.encode_change(scope, chunk).unwrap();
            let (_, decoded) = frames.decode_change::<Vec<u8>>(&raw).unwrap();
            replayed.preview(&decoded).unwrap().commit().unwrap();
        }
        prop_assert_eq!(&replayed, &origin);

        // Forward duplicate replay must be a strict no-op on every chunk.
        for chunk in &chunks {
            let raw = frames.encode_change(scope, chunk).unwrap();
            let (_, decoded) = frames.decode_change::<Vec<u8>>(&raw).unwrap();
            let preview = replayed.preview(&decoded).unwrap();
            prop_assert!(preview.is_empty());
            let effect = preview.commit().unwrap();
            prop_assert!(effect.added.is_empty() && effect.removed.is_empty());
        }
        prop_assert_eq!(&replayed, &origin);

        // Joining all chunks in reverse order yields an equivalent single change.
        let joined = DomainChange::join(chunks.into_iter().rev()).unwrap();
        let mut via_join = Domain::<Vec<u8>>::new(limits);
        via_join.preview(&joined).unwrap().commit().unwrap();
        prop_assert_eq!(&via_join, &origin);
        let expected_live: BTreeMap<_, _> = origin.live().collect();
        let actual_live: BTreeMap<_, _> = via_join.live().collect();
        prop_assert_eq!(actual_live, expected_live);
    }
}
