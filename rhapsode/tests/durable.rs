//! Durable edit, authority recovery and operation replay controls.

use std::cell::RefCell;
use std::io;
use std::num::NonZeroU32;
use std::rc::Rc;

use minerva::metis::Dot;
use proptest::prelude::*;
use rhapsode::durable::{
    CommitStatus, DurableError, DurableText, HistoryError, Manifest, ManifestError, OperationId,
    Store,
};
use rhapsode::text::{DocumentId, TextError, TextLimits};
use rhapsode::{FrameError, Text, Writer};

#[derive(Clone, Default)]
struct MemoryStore(Rc<RefCell<Slot>>);

#[derive(Default)]
struct Slot {
    head: Option<Vec<u8>>,
    fault: Option<Fault>,
}

#[derive(Clone, Copy)]
enum Fault {
    BeforeCommit,
    AfterCommit,
    AfterCommitUnwind,
}

impl Store for MemoryStore {
    type Error = io::Error;

    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        Ok(self.0.borrow().head.clone())
    }

    fn commit(
        &mut self,
        expected: Option<&[u8]>,
        next: &[u8],
    ) -> Result<CommitStatus, Self::Error> {
        let mut slot = self.0.borrow_mut();
        if slot.head.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        let fault = slot.fault.take();
        if matches!(fault, Some(Fault::BeforeCommit)) {
            return Err(io::Error::other("interrupted before commit"));
        }
        slot.head = Some(next.to_owned());
        drop(slot);
        match fault {
            Some(Fault::AfterCommit) => Err(io::Error::other("lost commit acknowledgement")),
            Some(Fault::AfterCommitUnwind) => panic!("commit callback unwound"),
            _ => Ok(CommitStatus::Committed),
        }
    }

    fn append(&mut self, _: &[u8], _: &[u8]) -> Result<bool, Self::Error> {
        Ok(false)
    }
}

#[derive(Default)]
struct UniqueStore {
    head: Option<Vec<u8>>,
    interrupt: Option<InitializationInterruption>,
    refuse_next_load: bool,
}

enum InitializationInterruption {
    BeforeCommit,
    AfterCommit,
}

impl Store for UniqueStore {
    type Error = io::Error;

    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        if std::mem::take(&mut self.refuse_next_load) {
            return Err(io::Error::other("temporary load failure"));
        }
        Ok(self.head.clone())
    }

    fn commit(
        &mut self,
        expected: Option<&[u8]>,
        next: &[u8],
    ) -> Result<CommitStatus, Self::Error> {
        if self.head.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        let interrupt = self.interrupt.take();
        if matches!(interrupt, Some(InitializationInterruption::BeforeCommit)) {
            return Err(io::Error::other("interrupted before initialization"));
        }
        self.head = Some(next.to_vec());
        if matches!(interrupt, Some(InitializationInterruption::AfterCommit)) {
            return Err(io::Error::other("lost initialization acknowledgement"));
        }
        Ok(CommitStatus::Committed)
    }

    fn append(&mut self, _: &[u8], _: &[u8]) -> Result<bool, Self::Error> {
        Ok(false)
    }
}

fn id(number: u32) -> OperationId {
    OperationId::new(NonZeroU32::new(number).unwrap())
}

fn manifest(capacity: u32, decisions: u32) -> Manifest {
    Manifest::empty(
        DocumentId(1),
        [(1, capacity)].into(),
        TextLimits::MAX.with_max_retained(capacity as usize),
        decisions,
    )
    .unwrap()
}

#[test]
fn a_station_outside_the_roster_is_refused_without_a_write() {
    let authority = manifest(2, 2);
    let store = MemoryStore::default();
    for start in [DurableText::create, DurableText::open] {
        let error = start(
            authority.clone(),
            Writer::assume_exclusive(2),
            store.clone(),
        )
        .unwrap_err();
        assert!(matches!(error.cause(), DurableError::NotEnrolled(2)));
        assert_eq!(error.code(), "NotEnrolled");
        // The cause alone holds no store.
        assert_eq!(Rc::strong_count(&store.0), 2);
        let cause = DurableError::from(error);
        assert!(matches!(cause, DurableError::NotEnrolled(2)));
        assert_eq!(Rc::strong_count(&store.0), 1);
    }
    assert!(store.0.borrow().head.is_none());
}

#[test]
fn an_interrupted_initialization_retries_only_after_confirming_absence() {
    let authority = manifest(2, 2);
    let store = UniqueStore {
        interrupt: Some(InitializationInterruption::BeforeCommit),
        ..UniqueStore::default()
    };
    let error = DurableText::create(authority, Writer::assume_exclusive(1), store).unwrap_err();
    let (cause, authority, assignment, store) = error.into_parts();
    assert!(matches!(cause, DurableError::OutcomeUnknown(_)));

    let error = DurableText::open(authority, assignment, store).unwrap_err();
    let (cause, authority, assignment, store) = error.into_parts();
    assert!(matches!(cause, DurableError::MissingCheckpoint));

    let writer = DurableText::create(authority, assignment, store).unwrap();
    assert_eq!(writer.view_version().revision, 0);
}

#[test]
fn a_committed_initialization_recovers_the_same_authority_through_a_load_failure() {
    let authority = manifest(2, 2);
    let store = UniqueStore {
        interrupt: Some(InitializationInterruption::AfterCommit),
        refuse_next_load: true,
        ..UniqueStore::default()
    };
    let error = DurableText::create(authority, Writer::assume_exclusive(1), store).unwrap_err();
    let (cause, authority, assignment, store) = error.into_parts();
    assert!(matches!(cause, DurableError::OutcomeUnknown(_)));

    let error = DurableText::open(authority, assignment, store).unwrap_err();
    let (cause, authority, assignment, store) = error.into_parts();
    assert!(matches!(cause, DurableError::LoadFailed(_)));

    let mut writer = DurableText::open(authority, assignment, store).unwrap();
    let view = writer.view_version();
    assert_eq!(view.revision, 0);
    let receipt = writer.insert(id(1), view, 0, "a").unwrap();
    assert_eq!(receipt.first_dot().unwrap().counter(), 1);
    assert_eq!(writer.text(), "a");
}

#[test]
fn an_error_chain_says_each_thing_once() {
    let told = |error: &dyn std::error::Error| {
        let chain = std::iter::successors(Some(error), |error| error.source());
        chain.map(ToString::to_string).collect::<Vec<_>>()
    };
    let store = UniqueStore {
        refuse_next_load: true,
        ..UniqueStore::default()
    };
    let start = DurableText::open(manifest(1, 1), Writer::assume_exclusive(1), store);
    let load = "cannot read the authoritative checkpoint";
    assert_eq!(told(&start.unwrap_err()), [load, "temporary load failure"]);

    let gap = TextError::HistoryGap { station: 1 };
    assert_eq!(told(&FrameError::Invalid(gap.clone())), [gap.to_string()]);
}

#[test]
fn a_stale_writer_cannot_spend_or_overwrite_a_committed_operation() {
    let authority = manifest(2, 3);
    let store = MemoryStore::default();
    let mut first = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    let mut stale =
        DurableText::open(authority.clone(), Writer::assume_exclusive(1), store).unwrap();
    let view = first.view_version();
    let receipt = first.insert(id(1), view, 0, "a").unwrap();

    assert!(matches!(
        stale.insert(id(1), stale.view_version(), 0, "b"),
        Err(DurableError::Stale)
    ));
    assert_eq!(stale.text(), "");
    assert!(matches!(
        stale.insert(id(1), stale.view_version(), 0, "a"),
        Err(DurableError::Inactive)
    ));
    stale.reload().unwrap();
    assert_eq!(stale.text(), "a");
    assert!(matches!(
        stale.receipt(id(1), view, &(0..0), "b"),
        Err(DurableError::OperationReused(1))
    ));
    assert_eq!(
        stale.receipt(id(1), view, &(0..0), "a").unwrap(),
        Some(receipt)
    );
    assert_eq!(stale.insert(id(1), view, 0, "a").unwrap(), receipt);
    assert!(matches!(
        stale.insert(id(1), view, 0, "b"),
        Err(DurableError::OperationReused(1))
    ));
    assert_eq!(
        stale
            .insert(id(2), stale.view_version(), 1, "b")
            .unwrap()
            .first_dot()
            .unwrap()
            .counter(),
        2
    );
    assert_eq!(stale.text(), "ab");
}

#[test]
fn an_undecided_range_requires_rebasing_after_a_peer_receive() {
    let authority = Manifest::empty(
        DocumentId(9),
        [(1, 2), (2, 1)].into(),
        TextLimits::MAX.with_max_retained(3),
        4,
    )
    .unwrap();
    let store = MemoryStore::default();
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    writer
        .insert(id(1), writer.view_version(), 0, "ab")
        .unwrap();
    let mut stale =
        DurableText::open(authority.clone(), Writer::assume_exclusive(1), store).unwrap();
    let planned = stale.view_version();
    let mut peer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(2),
        MemoryStore::default(),
    )
    .unwrap();
    peer.receive(&writer.snapshot().into()).unwrap();
    peer.insert(id(1), peer.view_version(), 0, "x").unwrap();
    writer.receive(&peer.snapshot().into()).unwrap();
    assert_eq!(writer.text(), "xab");

    assert!(matches!(
        stale.delete(id(2), planned, 0..1),
        Err(DurableError::Stale)
    ));
    assert!(matches!(
        stale.receipt(id(2), planned, &(0..1), ""),
        Err(DurableError::Inactive)
    ));
    stale.reload().unwrap();
    let current = stale.view_version();
    assert_eq!(current.revision, planned.revision + 1);
    assert_eq!(stale.receipt(id(2), planned, &(0..1), "").unwrap(), None);
    assert!(matches!(
        stale.delete(id(2), planned, 0..1),
        Err(DurableError::ViewChanged { .. })
    ));
    assert_eq!(stale.text(), "xab");
    stale.receive(&peer.snapshot().into()).unwrap();
    assert_eq!(stale.view_version(), current);
    stale.delete(id(2), current, 1..2).unwrap();
    assert_eq!(stale.text(), "xb");
}

#[test]
fn a_peer_witness_fences_a_recovered_old_checkpoint_until_the_store_catches_up() {
    let authority = manifest(2, 3);
    let store = MemoryStore::default();
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    let backup = store.0.borrow().head.clone();
    let view = writer.view_version();
    let receipt = writer.insert(id(1), view, 0, "a").unwrap();
    let witness = writer.snapshot().clone();
    drop(writer);
    let latest = std::mem::replace(&mut store.0.borrow_mut().head, backup);

    // Restoring the whole slot violates Store's nonrollback premise. Here a
    // genuine peer witness makes that failure observable to the new handle.
    let mut recovered = DurableText::open(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    assert!(matches!(
        recovered.receive(&(&witness).into()),
        Err(DurableError::Edit(TextError::WriterBehind {
            incoming: 1,
            ..
        }))
    ));
    assert!(matches!(
        recovered.reload(),
        Err(DurableError::CheckpointBehind)
    ));
    assert!(matches!(
        recovered.insert(id(1), recovered.view_version(), 0, "b"),
        Err(DurableError::Inactive)
    ));

    store.0.borrow_mut().head = latest;
    recovered.reload().unwrap();
    assert_eq!(recovered.insert(id(1), view, 0, "a").unwrap(), receipt);
    assert_eq!(recovered.text(), "a");
}

#[test]
fn a_peer_change_commits_once_and_fences_like_a_snapshot() {
    let document = DocumentId(3);
    let limits = TextLimits::MAX.with_max_retained(8);
    let authority = Manifest::empty(document, [(1, 4), (2, 4)].into(), limits, 8).unwrap();
    let store = MemoryStore::default();
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    let mut peer = Text::new(document, Writer::assume_exclusive(2), limits);
    let first = peer.insert(0, "ab").unwrap();
    let second = peer.delete(0..1).unwrap();

    let before = store.0.borrow().head.clone();
    assert!(matches!(
        writer.receive(&second),
        Err(DurableError::Edit(TextError::Premature { .. }))
    ));
    assert_eq!(store.0.borrow().head, before);
    let owed = peer.changes_since(&writer.claim()).unwrap();
    assert!(writer.receive(&owed).unwrap());
    let view = writer.view_version();
    for repeat in [&owed, &first, &second] {
        assert!(!writer.receive(repeat).unwrap());
        assert_eq!(writer.view_version(), view);
    }
    let backup = store.0.borrow().head.clone();
    writer.insert(id(1), view, 1, "!").unwrap();
    peer.receive(&writer.changes_since(&peer.claim()).unwrap())
        .unwrap();
    assert_eq!(peer.text(), "b!");
    assert_eq!(peer.snapshot(), writer.snapshot());

    for (station, text, refusal) in [
        (3, "x", HistoryError::NotEnrolled(3)),
        (
            2,
            "abcde",
            HistoryError::QuotaExceeded {
                station: 2,
                ceiling: 4,
            },
        ),
    ] {
        let mut outside = Text::new(document, Writer::assume_exclusive(station), limits);
        let change = outside.insert(0, text).unwrap();
        assert!(matches!(
            writer.receive(&change),
            Err(DurableError::History(error)) if error == refusal
        ));
    }

    // Only the peer still holds the local insertion after a rollback.
    let witness =
        peer.changes_since(&Text::new(document, Writer::assume_exclusive(4), limits).claim());
    drop(writer);
    let latest = std::mem::replace(&mut store.0.borrow_mut().head, backup);
    let mut recovered = DurableText::open(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    assert!(matches!(
        recovered.receive(&witness.unwrap()),
        Err(DurableError::Edit(TextError::WriterBehind {
            incoming: 1,
            ..
        }))
    ));
    assert!(matches!(
        recovered.reload(),
        Err(DurableError::CheckpointBehind)
    ));
    store.0.borrow_mut().head = latest;
    recovered.reload().unwrap();
    assert_eq!(recovered.snapshot(), peer.snapshot());
}

#[test]
fn an_anchor_or_a_claim_alone_fences_a_rolled_back_writer() {
    let document = DocumentId(3);
    let limits = TextLimits::MAX.with_max_retained(8);
    let authority = Manifest::empty(document, [(1, 4), (2, 4)].into(), limits, 8).unwrap();
    let store = MemoryStore::default();
    let open = |start: fn(_, _, _) -> _| {
        start(
            authority.clone(),
            Writer::assume_exclusive(1),
            store.clone(),
        )
    };
    let mut writer = open(DurableText::create).unwrap();
    let backup = store.0.borrow().head.clone();
    writer.insert(id(1), writer.view_version(), 0, "a").unwrap();
    let mut peer = Text::new(document, Writer::assume_exclusive(2), limits);
    let owed = writer.changes_since(&peer.claim()).unwrap();
    peer.receive(&owed).unwrap();
    let anchored = peer.insert(1, "b").unwrap();
    drop(writer);
    let latest = std::mem::replace(&mut store.0.borrow_mut().head, backup);

    let ahead = |refusal: Option<DurableError<_>>| {
        assert!(matches!(
            refusal,
            Some(DurableError::Edit(TextError::WriterBehind {
                incoming: 1,
                ..
            }))
        ));
    };
    let mut by_anchor = open(DurableText::open).unwrap();
    ahead(by_anchor.receive(&anchored).err());
    let mut by_claim = open(DurableText::open).unwrap();
    ahead(by_claim.changes_since(&peer.claim()).err());
    for fenced in [&mut by_anchor, &mut by_claim] {
        assert!(matches!(
            fenced.insert(id(1), fenced.view_version(), 0, "x"),
            Err(DurableError::Inactive)
        ));
        assert!(matches!(
            fenced.reload(),
            Err(DurableError::CheckpointBehind)
        ));
        // Other peers can still learn the confirmed history.
        let fresh = Text::new(document, Writer::assume_exclusive(2), limits);
        assert!(fenced.changes_since(&fresh.claim()).unwrap().is_empty());
    }
    store.0.borrow_mut().head = latest;
    for fenced in [&mut by_anchor, &mut by_claim] {
        fenced.reload().unwrap();
        fenced.receive(&anchored).unwrap();
        assert_eq!(fenced.text(), "ab");
    }
}

#[test]
fn an_inactive_writer_still_records_stronger_witnesses() {
    let document = DocumentId(3);
    let limits = TextLimits::MAX.with_max_retained(8);
    let authority = Manifest::empty(document, [(1, 4), (2, 4)].into(), limits, 8).unwrap();
    let store = MemoryStore::default();
    let open = |start: fn(_, _, _) -> _| {
        start(
            authority.clone(),
            Writer::assume_exclusive(1),
            store.clone(),
        )
    };
    let mut writer: DurableText<_> = open(DurableText::create).unwrap();
    let mut peer = Text::new(document, Writer::assume_exclusive(2), limits);
    let mut heads = vec![store.0.borrow().head.clone()];
    let mut witnesses = Vec::new();
    for (number, text) in [(1, "a"), (2, "b"), (3, "c")] {
        writer
            .insert(id(number), writer.view_version(), 0, text)
            .unwrap();
        heads.push(store.0.borrow().head.clone());
        let change = writer.changes_since(&peer.claim()).unwrap();
        peer.receive(&change).unwrap();
        witnesses.push((change, peer.snapshot().clone(), peer.claim()));
    }
    drop(writer);

    // The first witness fences the writer. A later one of each kind raises
    // what recovery has to cover.
    type Witness<'a> = &'a dyn Fn(&mut DurableText<MemoryStore>) -> bool;
    let ahead = |refusal: Option<DurableError<_>>| {
        matches!(
            refusal,
            Some(DurableError::Edit(TextError::WriterBehind { .. }))
        )
    };
    let later: [Witness<'_>; 3] = [
        &|writer| ahead(writer.receive(&witnesses[1].0).err()),
        &|writer| ahead(writer.receive(&(&witnesses[1].1).into()).err()),
        &|writer| ahead(writer.changes_since(&witnesses[1].2).err()),
    ];
    for witness in later {
        store.0.borrow_mut().head = heads[0].clone();
        let mut restored = open(DurableText::open).unwrap();
        assert!(ahead(restored.receive(&witnesses[0].0).err()));
        assert!(witness(&mut restored));
        store.0.borrow_mut().head = heads[1].clone();
        assert!(matches!(
            restored.reload(),
            Err(DurableError::CheckpointBehind)
        ));
        store.0.borrow_mut().head = heads[2].clone();
        restored.reload().unwrap();
        assert_eq!(restored.text(), "ba");
    }
}

#[test]
fn sync_records_must_fit_the_manifest() {
    let document = DocumentId(3);
    let limits = TextLimits::MAX.with_max_retained(8);
    let mut seed = Text::new(document, Writer::assume_exclusive(1), limits);
    seed.insert(0, "a").unwrap();
    let authority = Manifest::new(seed.snapshot().clone(), [(1, 2)].into(), limits, 8).unwrap();
    let store = MemoryStore::default();
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    writer.delete(id(1), writer.view_version(), 0..1).unwrap();
    let head = store.0.borrow().head.clone();

    // The writer no longer holds the base character, but the manifest does.
    let replica = |station| Text::new(document, Writer::assume_exclusive(station), limits);
    let conflict = replica(1).insert(0, "b").unwrap();
    assert!(matches!(
        writer.receive(&conflict),
        Err(DurableError::History(HistoryError::BaseMismatch(_)))
    ));
    writer.receive(&replica(1).insert(0, "a").unwrap()).unwrap();

    let foreign = Text::new(DocumentId(4), Writer::assume_exclusive(1), limits);
    assert!(matches!(
        writer.receive(&foreign.snapshot().into()),
        Err(DurableError::History(HistoryError::DocumentMismatch {
            expected: DocumentId(3),
            received: DocumentId(4)
        }))
    ));
    let mut stranger = replica(3);
    stranger.insert(0, "x").unwrap();
    assert!(matches!(
        writer.changes_since(&stranger.claim()),
        Err(DurableError::History(HistoryError::NotEnrolled(3)))
    ));
    let mut over = replica(1);
    over.insert(0, "abcd").unwrap();
    assert!(matches!(
        writer.changes_since(&over.claim()),
        Err(DurableError::History(HistoryError::QuotaExceeded {
            ceiling: 3,
            ..
        }))
    ));
    assert_eq!(store.0.borrow().head, head);
    writer.insert(id(2), writer.view_version(), 0, "b").unwrap();
}

#[test]
fn recovery_cannot_forget_a_confirmed_zero_debit_decision() {
    let authority = manifest(1, 3);
    let store = MemoryStore::default();
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    writer.insert(id(1), writer.view_version(), 0, "x").unwrap();
    let backup = store.0.borrow().head.clone();
    let view = writer.view_version();
    let receipt = writer.delete(id(2), view, 0..1).unwrap();
    assert_eq!(receipt.debit(), 0);
    let latest = std::mem::replace(&mut store.0.borrow_mut().head, backup);
    assert!(matches!(
        writer.reload(),
        Err(DurableError::CheckpointBehind)
    ));
    assert!(matches!(
        writer.delete(id(2), writer.view_version(), 0..1),
        Err(DurableError::Inactive)
    ));
    assert!(writer.text().is_empty());

    store.0.borrow_mut().head = latest;
    writer.reload().unwrap();
    assert_eq!(writer.delete(id(2), view, 0..1).unwrap(), receipt);
}

#[test]
fn recovery_rejects_corruption_in_a_tombstoned_insertion_intent() {
    let authority = manifest(1, 2);
    let store = MemoryStore::default();
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    let view = writer.view_version();
    let receipt = writer.insert(id(1), view, 0, "a").unwrap();
    writer.delete(id(2), writer.view_version(), 0..1).unwrap();
    drop(writer);

    let reopened = DurableText::open(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    assert!(reopened.text().is_empty());
    assert_eq!(
        reopened.receipt(id(1), view, &(0..0), "a").unwrap(),
        Some(receipt)
    );
    drop(reopened);

    {
        let mut slot = store.0.borrow_mut();
        let checkpoint = slot.head.as_mut().unwrap();
        // The insertion byte precedes the deletion header, a snapshot of one
        // removed run, and the checksum.
        let tail = size_of::<u64>() + 5 * size_of::<u32>() + (4 + 26 + 4) + 4;
        let intent_byte = checkpoint.len() - tail - 1;
        assert_eq!(checkpoint[intent_byte], b'a');
        checkpoint[intent_byte] ^= 2;
        assert_eq!(checkpoint[intent_byte], b'c');
    }
    let error =
        DurableText::open(authority.clone(), Writer::assume_exclusive(1), store).unwrap_err();
    assert!(matches!(
        error.cause(),
        DurableError::Codec(FrameError::ChecksumMismatch)
    ));
}

#[test]
fn an_unknown_commit_resolves_to_one_durable_edit_or_an_unspent_id() {
    for fault in [
        Fault::BeforeCommit,
        Fault::AfterCommit,
        Fault::AfterCommitUnwind,
    ] {
        let authority = manifest(3, 3);
        let store = MemoryStore::default();
        let mut writer = DurableText::create(
            authority.clone(),
            Writer::assume_exclusive(1),
            store.clone(),
        )
        .unwrap();
        let view = writer.view_version();
        store.0.borrow_mut().fault = Some(fault);
        let try_edit = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            writer.insert(id(1), view, 0, "a☕")
        }));
        if matches!(fault, Fault::AfterCommitUnwind) {
            assert!(try_edit.is_err());
        } else {
            assert!(matches!(
                try_edit.unwrap(),
                Err(DurableError::OutcomeUnknown(_))
            ));
        }
        assert_eq!(writer.text(), "");
        assert!(matches!(
            writer.insert(id(1), writer.view_version(), 0, "a☕"),
            Err(DurableError::Inactive)
        ));
        drop(writer);

        let mut writer =
            DurableText::open(authority.clone(), Writer::assume_exclusive(1), store).unwrap();
        let recovered = writer.text();
        assert_eq!(
            recovered,
            if matches!(fault, Fault::BeforeCommit) {
                ""
            } else {
                "a☕"
            }
        );
        let decision = writer.receipt(id(1), view, &(0..0), "a☕").unwrap();
        assert_eq!(decision.is_none(), matches!(fault, Fault::BeforeCommit));
        let receipt = writer.insert(id(1), view, 0, "a☕").unwrap();
        assert_eq!(receipt.first_dot().unwrap().counter(), 1);
        assert_eq!(receipt.debit(), 2);
        assert_eq!(writer.text(), "a☕");
        assert_eq!(
            writer
                .insert(id(2), writer.view_version(), 2, "z")
                .unwrap()
                .first_dot()
                .unwrap()
                .counter(),
            3
        );
    }
}

#[test]
fn an_edit_past_its_quota_is_told_what_is_left() {
    let assignment = Writer::assume_exclusive(1);
    let mut writer =
        DurableText::create(manifest(2, 1), assignment, MemoryStore::default()).unwrap();
    let view = writer.view_version();
    let error = writer.insert(id(1), view, 0, "abc").unwrap_err();
    assert!(matches!(
        error,
        DurableError::QuotaExhausted { remaining: 2 }
    ));
    let message = "the edit inserts more than the 2 characters left of its quota";
    assert_eq!(error.to_string(), message);
    writer.insert(id(1), view, 0, "ab").unwrap();
}

#[test]
fn replay_resolves_before_range_checks_and_consumes_no_new_quota_or_slots() {
    let authority = manifest(1, 3);
    let store = MemoryStore::default();
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        store.clone(),
    )
    .unwrap();
    assert!(matches!(
        writer.insert(id(2), writer.view_version(), 0, "x"),
        Err(DurableError::OutOfOrder {
            expected: 1,
            provided: 2
        })
    ));
    let initial = writer.view_version();
    let a = writer.insert(id(1), initial, 0, "λ").unwrap();
    let deletion_view = writer.view_version();
    let deletion = writer.delete(id(2), deletion_view, 0..1).unwrap();
    assert_eq!(deletion.debit(), 0);
    assert_eq!(deletion.first_dot(), None);
    drop(writer);

    let mut writer =
        DurableText::open(authority.clone(), Writer::assume_exclusive(1), store).unwrap();
    assert_eq!(writer.next_operation(), Some(id(3)));
    assert!(writer.text().is_empty());
    assert_eq!(writer.delete(id(2), deletion_view, 0..1).unwrap(), deletion);
    assert_eq!(writer.insert(id(1), initial, 0, "λ").unwrap(), a);
    assert!(matches!(
        writer.delete(id(2), deletion_view, 0..0),
        Err(DurableError::OperationReused(2))
    ));
    assert!(matches!(
        writer.delete(id(2), writer.view_version(), 0..1),
        Err(DurableError::OperationReused(2))
    ));
    assert!(matches!(
        writer.insert(id(3), writer.view_version(), 0, "y"),
        Err(DurableError::QuotaExhausted { remaining: 0 })
    ));
    let empty_view = writer.view_version();
    let empty = writer.delete(id(3), empty_view, 0..0).unwrap();
    assert_eq!(writer.next_operation(), None);
    assert!(matches!(
        writer.delete(id(4), writer.view_version(), 0..0),
        Err(DurableError::JournalFull)
    ));
    assert_eq!(writer.delete(id(3), empty_view, 0..0).unwrap(), empty);
}

#[test]
fn fixed_quotas_share_one_charged_base_and_refuse_outside_histories() {
    let document = DocumentId(2);
    let limits = TextLimits::MAX.with_max_retained(3);
    let mut original = Text::new(document, Writer::assume_exclusive(10), limits);
    original.insert(0, "x").unwrap();
    original.delete(0..1).unwrap();
    let base = original.into_snapshot();
    for (quota, needed) in [(2, 4), (u32::MAX, (u32::MAX as usize).saturating_add(2))] {
        let quotas = [(1, quota), (2, 1), (10, 0)].into();
        assert!(matches!(
            Manifest::new(base.clone(), quotas, limits, 5),
            Err(ManifestError::LimitExceeded { limit: 3, required }) if required == needed
        ));
    }
    let authority =
        Manifest::new(base.clone(), [(1, 1), (2, 1), (10, 0)].into(), limits, 5).unwrap();
    let a_store = MemoryStore::default();
    let mut a = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        a_store.clone(),
    )
    .unwrap();
    let mut b = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(2),
        MemoryStore::default(),
    )
    .unwrap();
    a.insert(id(1), a.view_version(), 0, "a").unwrap();
    b.insert(id(1), b.view_version(), 0, "b").unwrap();
    let left = a.snapshot().into();
    let right = b.snapshot().into();
    for changed in [true, false] {
        assert_eq!(a.receive(&right).unwrap(), changed);
        assert_eq!(b.receive(&left).unwrap(), changed);
    }
    assert_eq!(a.snapshot(), b.snapshot());
    assert_eq!(a.snapshot().sequence().skeleton_len(), 3);
    let merged = a.snapshot().clone();
    drop(a);
    let mut a = DurableText::open(authority.clone(), Writer::assume_exclusive(1), a_store).unwrap();
    assert_eq!(a.snapshot(), &merged);

    let mut extra = Text::restore(base, Writer::assume_exclusive(2), limits).unwrap();
    extra.insert(0, "bc").unwrap();
    assert!(matches!(
        a.receive(&extra.snapshot().into()),
        Err(DurableError::History(HistoryError::QuotaExceeded {
            station: 2,
            ceiling: 1
        }))
    ));
    assert_eq!(a.snapshot(), &merged);

    // Another base shows once it says something else of the same element.
    let mut other_base = Text::new(document, Writer::assume_exclusive(10), limits);
    assert!(!a.receive(&other_base.snapshot().into()).unwrap());
    other_base.insert(0, "y").unwrap();
    assert!(matches!(
        a.receive(&other_base.snapshot().into()),
        Err(DurableError::History(HistoryError::BaseMismatch(_)))
    ));
}

#[test]
fn an_existing_slot_cannot_be_reinitialized_or_recovered_under_another_allocation() {
    let authority = manifest(2, 2);
    let other = manifest(2, 3);
    let store = UniqueStore::default();
    let mut writer =
        DurableText::create(authority.clone(), Writer::assume_exclusive(1), store).unwrap();
    let view = writer.view_version();
    let receipt = writer.insert(id(1), view, 0, "a").unwrap();
    let error = DurableText::create(authority, Writer::assume_exclusive(1), writer.into_store())
        .unwrap_err();
    let (cause, authority, assignment, store) = error.into_parts();
    assert!(matches!(cause, DurableError::AlreadyInitialized));

    let error = DurableText::open(other, assignment, store).unwrap_err();
    let (cause, _, assignment, store) = error.into_parts();
    assert!(matches!(cause, DurableError::ManifestMismatch));

    let writer = DurableText::open(authority, assignment, store).unwrap();
    assert_eq!(
        writer.receipt(id(1), view, &(0..0), "a").unwrap(),
        Some(receipt)
    );
}

#[cfg(all(feature = "std", unix))]
#[test]
fn file_reopen_preserves_dot_allocation_and_retry_decisions() -> io::Result<()> {
    use rhapsode::durable::FileStore;
    use std::os::unix::fs::DirBuilderExt;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT: AtomicU64 = AtomicU64::new(0);
    struct TempDirectory(PathBuf);
    impl Drop for TempDirectory {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let dir = std::env::temp_dir().join(format!(
        "rhapsode-writer-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::DirBuilder::new().mode(0o700).create(&dir)?;
    let dir = TempDirectory(dir);
    std::fs::File::open(std::env::temp_dir())?.sync_all()?;
    let authority = manifest(3, 3);
    let mut writer = DurableText::create(
        authority.clone(),
        Writer::assume_exclusive(1),
        FileStore::open(&dir.0, 65_536)?,
    )
    .unwrap();
    let view = writer.view_version();
    let receipt = writer.insert(id(1), view, 0, "é🦀").unwrap();
    writer.delete(id(2), writer.view_version(), 0..1).unwrap();
    drop(writer);

    let mut writer = DurableText::open(
        authority.clone(),
        Writer::assume_exclusive(1),
        FileStore::open(&dir.0, 65_536)?,
    )
    .unwrap();
    assert_eq!(writer.text(), "🦀");
    assert_eq!(
        writer.receipt(id(1), view, &(0..0), "é🦀").unwrap(),
        Some(receipt)
    );
    assert_eq!(writer.insert(id(1), view, 0, "é🦀").unwrap(), receipt);
    assert_eq!(
        writer
            .insert(id(3), writer.view_version(), 1, "!")
            .unwrap()
            .first_dot()
            .unwrap()
            .counter(),
        3
    );
    assert_eq!(writer.text(), "🦀!");
    Ok(())
}

proptest! {
    #[test]
    fn replay_across_reopen_preserves_each_accepted_prefix(
        edits in prop::collection::vec((any::<bool>(), any::<char>()), 1..22),
    ) {
        let authority = manifest(22, 22);
        let store = MemoryStore::default();
        let mut writer = DurableText::create(authority.clone(), Writer::assume_exclusive(1), store.clone()).unwrap();
        let mut high_water = 0u64;
        let mut expected = String::new();
        for (index, (add, character)) in edits.into_iter().enumerate() {
            let operation = id(index as u32 + 1);
            let len = expected.chars().count();
            let (range, new_text) = if add {
                expected.push(character);
                high_water += 1;
                (len..len, character.to_string())
            } else {
                expected.pop();
                (len.saturating_sub(1)..len, String::new())
            };
            let view = writer.view_version();
            let receipt = writer.replace(operation, view, range.clone(), &new_text).unwrap();
            prop_assert_eq!(receipt.debit(), u32::from(add));
            prop_assert_eq!(receipt.first_dot().map(|dot| dot.counter()), add.then_some(high_water));
            let snapshot = writer.snapshot().clone();
            drop(writer);
            writer = DurableText::open(authority.clone(), Writer::assume_exclusive(1), store.clone()).unwrap();
            prop_assert_eq!(writer.replace(operation, view, range, &new_text).unwrap(), receipt);
            prop_assert_eq!(writer.snapshot(), &snapshot);
            prop_assert_eq!(writer.text(), expected.as_str());
        }
    }
}

#[test]
fn a_writer_tells_what_it_was_started_with_and_a_failed_start_only_why() {
    type Failure = DurableError<io::Error>;
    let start = |station| -> Result<_, Failure> {
        let writer = Writer::assume_exclusive(station);
        let store = UniqueStore::default();
        Ok(DurableText::create(manifest(4, 2), writer, store)?)
    };
    let mut writer = start(1).unwrap();
    writer
        .insert(id(1), writer.view_version(), 0, "🦉")
        .unwrap();
    assert_eq!((writer.document(), writer.station()), (DocumentId(1), 1));
    assert_eq!(writer.limits().max_retained(), 4);
    assert_eq!((writer.len(), writer.is_empty()), (1, false));

    let refused = start(9).unwrap_err();
    assert!(matches!(refused, DurableError::NotEnrolled(9)));
    assert_eq!(refused.code(), "NotEnrolled");
}

#[test]
fn a_code_is_the_name_of_the_variant_or_of_what_it_holds() {
    fn named<E: std::fmt::Debug>(error: E, code: &str) {
        let shown = format!("{error:?}");
        assert_eq!(shown.split([' ', '(']).next(), Some(code));
    }
    let failure = || io::Error::other("");
    let dot = Dot::from_parts(1, 1).unwrap();
    for error in [
        DurableError::NotEnrolled(1),
        DurableError::AlreadyInitialized,
        DurableError::MissingCheckpoint,
        DurableError::QuotaExhausted { remaining: 1 },
        DurableError::JournalFull,
        DurableError::OperationReused(1),
        DurableError::ViewMismatch,
        DurableError::ViewChanged {
            provided: 1,
            current: 2,
        },
        DurableError::RevisionExhausted,
        DurableError::OutOfOrder {
            expected: 1,
            provided: 2,
        },
        DurableError::InconsistentHistory,
        DurableError::ManifestMismatch,
        DurableError::LoadFailed(failure()),
        DurableError::CheckpointBehind,
        DurableError::Stale,
        DurableError::OutcomeUnknown(failure()),
        DurableError::Inactive,
    ] {
        let code = error.code();
        named(error, code);
    }
    for error in [
        HistoryError::DocumentMismatch {
            expected: DocumentId(1),
            received: DocumentId(2),
        },
        HistoryError::NotEnrolled(1),
        HistoryError::QuotaExceeded {
            station: 1,
            ceiling: 2,
        },
        HistoryError::BaseMismatch(dot),
    ] {
        let code = error.code();
        named(&error, code);
        assert_eq!(DurableError::<io::Error>::History(error).code(), code);
    }
    for error in [
        ManifestError::RosterSize,
        ManifestError::OperationLimit,
        ManifestError::NotEnrolled(1),
        ManifestError::LimitExceeded {
            limit: 1,
            required: 2,
        },
    ] {
        let code = error.code();
        named(error, code);
    }
    let gap = TextError::HistoryGap { station: 1 };
    let held = [
        DurableError::<io::Error>::Edit(gap.clone()).code(),
        DurableError::<io::Error>::Codec(gap.clone().into()).code(),
        ManifestError::Encoding(gap.clone().into()).code(),
    ];
    assert_eq!(held, [gap.code(); 3]);
}
