//! Claim and change exchange, checked against whole-snapshot joins.

use minerva::metis::Dot;
use proptest::prelude::*;
use rhapsode::{
    Change, Claim, DocumentId, Error, FrameError, Limits, Rhapsode, Snapshot, Update, Writer,
};

const DOCUMENT: DocumentId = DocumentId(0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f);
const LIMITS: Limits = Limits::at_most(4096);

fn replica(station: u32) -> Rhapsode {
    Rhapsode::new(DOCUMENT, Writer::assume_exclusive(station), LIMITS)
}

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

// Every state reached through changes must also be importable from scratch,
// which rederives the tombstone runs and last rank kept beside the sequence.
fn assert_sound(text: &Rhapsode) {
    let held = text.snapshot();
    let rebuilt = Snapshot::try_from_parts(
        held.document(),
        held.sequence().clone(),
        held.characters().clone(),
        LIMITS,
    );
    assert_eq!(rebuilt.as_ref(), Ok(held));
}

fn capacity(limit: usize, required: usize) -> Error {
    Error::Capacity { limit, required }
}

fn refused(text: &mut Rhapsode, change: &Change, error: Error) {
    let before = text.snapshot().clone();
    assert_eq!(text.receive_change(change), Err(error));
    assert_eq!(text.snapshot(), &before);
}

#[test]
fn an_edit_and_a_claim_reply_reach_the_same_state() {
    let (mut ada, mut bea) = (replica(1), replica(2));
    let typed = ada.insert(0, "café").unwrap();
    bea.receive_change(&typed).unwrap();
    assert_eq!(bea.text(), "café");

    let ada_edit = ada.replace(3..4, "e!").unwrap();
    let bea_edit = bea.insert(4, " ☕").unwrap();
    let reply = ada.changes_since(&bea.claim()).unwrap();
    assert_eq!(reply, ada_edit);
    bea.receive_change(&reply).unwrap();
    ada.receive_change(&bea_edit).unwrap();
    assert_eq!(ada.snapshot(), bea.snapshot());
    assert_eq!(ada.text(), "cafe! ☕");

    assert!(ada.changes_since(&bea.claim()).unwrap().is_empty());
    let before = ada.snapshot().clone();
    for old in [&typed, &ada_edit, &bea_edit] {
        assert!(!ada.receive_change(old).unwrap().changed());
        assert_eq!(ada.snapshot(), &before);
    }
}

#[test]
fn a_receive_reports_history_without_visible_effect() {
    let (mut ada, mut bea, mut carl) = (replica(1), replica(2), replica(3));
    ada.insert(0, "a").unwrap();
    ada.delete(0..1).unwrap();
    let owed = ada.changes_since(&bea.claim()).unwrap();
    for changed in [true, false] {
        assert_eq!(bea.receive_change(&owed).unwrap().changed(), changed);
        assert_eq!(carl.receive(ada.snapshot()).unwrap().changed(), changed);
    }
    assert!(bea.is_empty() && carl.is_empty());
}

#[test]
fn a_stale_peer_learns_removals_without_resurrecting_them() {
    let (mut ada, mut bea) = (replica(1), replica(2));
    let typed = ada.insert(0, "abcdef").unwrap();
    bea.receive_change(&typed).unwrap();
    let stale = bea.claim();
    ada.delete(1..3).unwrap();
    ada.insert(1, "xyz").unwrap();
    ada.delete(2..3).unwrap();

    let owed = ada.changes_since(&stale).unwrap();
    bea.receive_change(&owed).unwrap();
    assert_eq!(bea.text(), "axzdef");
    assert_eq!(bea.snapshot(), ada.snapshot());
    bea.receive_change(&typed).unwrap();
    assert_eq!(bea.snapshot(), ada.snapshot());
}

#[test]
fn early_changes_are_refused_until_a_claim_fetches_their_history() {
    let mut ada = replica(1);
    let first = ada.insert(0, "ab").unwrap();
    let second = ada.insert(2, "cd").unwrap();
    let third = ada.delete(0..1).unwrap();

    let mut bea = replica(2);
    refused(&mut bea, &second, Error::Premature { dot: dot(1, 3) });
    refused(&mut bea, &third, Error::Premature { dot: dot(1, 1) });

    // A foreign anchor is missing although the station's own prefix is not.
    let mut carl = replica(3);
    carl.receive_change(&first).unwrap();
    let reply = carl.insert(1, "-").unwrap();
    refused(&mut bea, &reply, Error::Premature { dot: dot(3, 1) });

    // Nothing structural is missing here. Only the rank shows the gap, even
    // when unrelated elements make up the numbers.
    let mut dora = replica(4);
    dora.receive_change(&first).unwrap();
    dora.insert(0, "zz").unwrap();
    let mut eli = replica(5);
    eli.receive_change(&dora.changes_since(&eli.claim()).unwrap())
        .unwrap();
    let beyond = eli.insert(4, "!").unwrap();
    let mut fay = replica(6);
    fay.insert(0, "xyz").unwrap();
    fay.receive_change(&first).unwrap();
    refused(&mut fay, &beyond, Error::Premature { dot: dot(5, 1) });

    bea.receive_change(&ada.changes_since(&bea.claim()).unwrap())
        .unwrap();
    bea.receive_change(&reply).unwrap();
    for change in [&first, &second, &third] {
        bea.receive_change(change).unwrap();
    }
    assert_eq!(bea.text(), "-bcd");
    assert_sound(&bea);
}

#[test]
fn any_mention_of_a_lost_local_insertion_is_a_writer_witness() {
    let mut ada = replica(1);
    let lost = ada.insert(0, "ab").unwrap();
    let mut bea = replica(2);
    bea.receive_change(&lost).unwrap();
    // Neither change carries a local insertion, only an anchor or a removal.
    let anchored = bea.insert(0, "-").unwrap();
    let removal = bea.delete(2..3).unwrap();

    let mut restored = replica(1);
    let ahead = |incoming| Error::WriterAhead {
        station: 1,
        held: 0,
        incoming,
    };
    refused(&mut restored, &anchored, ahead(1));
    refused(&mut restored, &removal, ahead(2));
    assert_eq!(restored.changes_since(&bea.claim()), Err(ahead(2)));
    assert!(replica(3).changes_since(&bea.claim()).unwrap().is_empty());
}

#[test]
fn refusals_leave_the_replica_and_its_allocator_unchanged() {
    let mut ada = replica(1);
    let first = ada.insert(0, "ab").unwrap();
    let saved = ada.snapshot().clone();
    let second = ada.insert(2, "c").unwrap();

    let mut restored = Rhapsode::restore(Writer::assume_exclusive(1), saved, LIMITS).unwrap();
    refused(
        &mut restored,
        &second,
        Error::WriterAhead {
            station: 1,
            held: 2,
            incoming: 3,
        },
    );
    let removal = ada.delete(2..3).unwrap();
    refused(
        &mut restored,
        &removal,
        Error::WriterAhead {
            station: 1,
            held: 2,
            incoming: 3,
        },
    );

    let mut forked = replica(1);
    let conflicting = forked.insert(0, "aX").unwrap();
    let mut bea = replica(2);
    bea.receive_change(&first).unwrap();
    refused(
        &mut bea,
        &conflicting,
        Error::BindingConflict { dot: dot(1, 2) },
    );

    let limits = Limits::at_most(2);
    let mut small = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(3), limits);
    small.receive_change(&first).unwrap();
    refused(&mut small, &second, capacity(2, 3));

    let mut other = Rhapsode::new(DocumentId(9), Writer::assume_exclusive(4), LIMITS);
    let foreign = other.insert(0, "a").unwrap();
    let mismatch = Error::DocumentMismatch {
        expected: DOCUMENT,
        received: DocumentId(9),
    };
    refused(&mut bea, &foreign, mismatch.clone());
    assert_eq!(bea.changes_since(&other.claim()), Err(mismatch));
    bea.insert(2, "!").unwrap();
    assert!(bea.snapshot().characters().contains_key(&dot(2, 1)));
}

// Build frames without the encoder, including ones it could never produce.
#[derive(Clone)]
struct Run<'a> {
    first: (u32, u64),
    tick: u64,
    anchor: Option<(u8, u32, u64)>,
    text: Result<&'a [u8], u32>,
}

fn seal(tag: &[u8; 8], body: &[u8]) -> Vec<u8> {
    let mut bytes = tag.to_vec();
    bytes.extend(DOCUMENT.0.to_be_bytes());
    bytes.extend(body);
    let mut crc = u32::MAX;
    for &byte in &bytes {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            crc = (crc >> 1) ^ if crc & 1 != 0 { 0xedb8_8320 } else { 0 };
        }
    }
    bytes.extend((!crc).to_be_bytes());
    bytes
}

fn removals(rows: &[(u32, u64, u32)]) -> Vec<u8> {
    let mut body = (rows.len() as u32).to_be_bytes().to_vec();
    for (station, first, len) in rows {
        body.extend(station.to_be_bytes());
        body.extend(first.to_be_bytes());
        body.extend(len.to_be_bytes());
    }
    body
}

fn change(runs: &[Run<'_>], removed: &[(u32, u64, u32)]) -> Vec<u8> {
    let mut body = (runs.len() as u32).to_be_bytes().to_vec();
    for run in runs {
        body.extend(run.first.0.to_be_bytes());
        body.extend(run.first.1.to_be_bytes());
        body.extend(run.tick.to_be_bytes());
        match run.anchor {
            None => body.push(0),
            Some((side, station, counter)) => {
                body.push(side);
                body.extend(station.to_be_bytes());
                body.extend(counter.to_be_bytes());
            }
        }
        match run.text {
            Err(len) => {
                body.push(0);
                body.extend(len.to_be_bytes());
            }
            Ok(text) => {
                body.push(1);
                body.extend((text.len() as u32).to_be_bytes());
                body.extend(text);
            }
        }
    }
    body.extend(removals(removed));
    seal(b"RHAPCHG\x01", &body)
}

fn claim(held: &[(u32, u64)], removed: &[(u32, u64, u32)]) -> Vec<u8> {
    let mut body = (held.len() as u32).to_be_bytes().to_vec();
    for (station, end) in held {
        body.extend(station.to_be_bytes());
        body.extend(end.to_be_bytes());
    }
    body.extend(removals(removed));
    seal(b"RHAPCLM\x01", &body)
}

fn text_run<'a>(first: (u32, u64), tick: u64, text: &'a str) -> Run<'a> {
    Run {
        first,
        tick,
        anchor: None,
        text: Ok(text.as_bytes()),
    }
}

#[test]
fn impossible_runs_are_not_mistaken_for_missing_history() {
    let insert = |first, tick, anchor| Run {
        anchor,
        ..text_run(first, tick, "x")
    };
    let after = |station, counter| Some((1, station, counter));
    let decode = |runs: &[Run<'_>]| Change::from_bytes(&change(runs, &[]), LIMITS);
    for (first, tick, anchor) in [
        // Anchored to itself, to its own future, or where no tick is lower.
        ((1, 1), 1, after(1, 1)),
        ((1, 1), 3, after(1, 2)),
        ((1, 1), 1, after(3, 1)),
        ((1, 1), 2, after(3, 2)),
        // At the origin of a document that has text, or below its counter.
        ((1, 1), 2, None),
        ((1, 3), 2, after(3, 1)),
    ] {
        let decoded = decode(&[insert(first, tick, anchor)]);
        assert_eq!(decoded, Err(FrameError::InvalidFormat));
    }
    // The same frame gives the anchor no lower tick, directly or because its
    // station has already come that far.
    for (own, tick, anchor) in [
        (2, 2, after(3, 1)),
        (2, 3, after(3, 1)),
        (3, 2, after(3, 2)),
    ] {
        let mut runs = [
            insert((0, 1), 1, None),
            insert((1, 1), own, anchor),
            insert((3, 1), tick, after(0, 1)),
        ];
        runs.sort_by_key(|run| (run.tick, run.first.0));
        assert_eq!(decode(&runs), Err(FrameError::InvalidFormat));
    }
    // Held history can show it too.
    let mut cleo = replica(2);
    cleo.receive_change(
        &decode(&[insert((0, 1), 1, None), insert((3, 1), 2, after(0, 1))]).unwrap(),
    )
    .unwrap();
    for (first, tick, anchor) in [
        ((1, 1), 3, after(3, 2)),
        ((3, 3), 3, after(0, 1)),
        // A missing anchor or predecessor does not hide the conflict.
        ((3, 2), 2, after(1, 1)),
        ((1, 2), 2, after(3, 1)),
    ] {
        let invalid = Error::InvalidRank {
            dot: dot(first.0, first.1),
        };
        refused(
            &mut cleo,
            &decode(&[insert(first, tick, anchor)]).unwrap(),
            invalid,
        );
    }
    // Neither does an earlier run that only lacks history.
    let mixed = [
        insert((1, 1), 2, after(5, 1)),
        insert((3, 2), 2, after(0, 1)),
    ];
    let invalid = Error::InvalidRank { dot: dot(3, 2) };
    refused(&mut cleo, &decode(&mixed).unwrap(), invalid);
    // An anchor may sit in the gap before a run that lacks history.
    let gap = [
        insert((1, 3), 3, after(5, 1)),
        insert((5, 2), 4, after(1, 1)),
    ];
    let missing = Error::Premature { dot: dot(1, 3) };
    refused(&mut cleo, &decode(&gap).unwrap(), missing);
    let mut bea = replica(2);
    for (first, tick, anchor) in [((1, 1), 2, after(3, 1)), ((1, 2), 2, after(1, 1))] {
        let missing = Error::Premature {
            dot: dot(first.0, first.1),
        };
        refused(
            &mut bea,
            &decode(&[insert(first, tick, anchor)]).unwrap(),
            missing,
        );
    }
}

#[test]
fn exact_v1_frames_and_every_truncation() {
    let (mut ada, mut bea) = (replica(7), replica(u32::MAX));
    ada.insert(0, "a🦉b").unwrap();
    bea.receive_change(&ada.changes_since(&bea.claim()).unwrap())
        .unwrap();
    let stale = bea.claim();
    bea.insert(1, "é-").unwrap();
    bea.delete(2..4).unwrap();

    let expected_claim = claim(&[(7, 3)], &[]);
    assert_eq!(stale.to_bytes().unwrap(), expected_claim);
    let expected_change = change(
        &[
            Run {
                anchor: Some((2, 7, 2)),
                ..text_run((u32::MAX, 1), 4, "é")
            },
            Run {
                first: (u32::MAX, 2),
                tick: 5,
                anchor: Some((1, u32::MAX, 1)),
                text: Err(1),
            },
        ],
        &[(7, 2, 1)],
    );
    let owed = bea.changes_since(&stale).unwrap();
    assert_eq!(owed.to_bytes().unwrap(), expected_change);
    assert_eq!(
        bea.claim().to_bytes().unwrap(),
        claim(&[(7, 3), (u32::MAX, 2)], &[(7, 2, 1), (u32::MAX, 2, 1)])
    );

    assert_eq!(Change::from_bytes(&expected_change, LIMITS), Ok(owed));
    assert_eq!(Claim::from_bytes(&expected_claim, LIMITS), Ok(stale));
    for bytes in [expected_change, expected_claim] {
        for cut in 0..bytes.len() {
            assert!(Change::from_bytes(&bytes[..cut], LIMITS).is_err());
            assert!(Claim::from_bytes(&bytes[..cut], LIMITS).is_err());
            let mut corrupt = bytes.clone();
            corrupt[cut] ^= 1;
            assert!(Change::from_bytes(&corrupt, LIMITS).is_err());
            assert!(Claim::from_bytes(&corrupt, LIMITS).is_err());
        }
    }
    assert_eq!(
        (Change::MAX_BYTES, Claim::MAX_BYTES),
        (42_000_036, 28_000_036)
    );
}

#[test]
fn noncanonical_changes_are_refused_with_valid_checksums() {
    let a = text_run((1, 1), 1, "ab");
    let after = |station, counter| Some((1, station, counter));
    // Anchored outside the frame, so nothing but its position can be wrong.
    let reply = |first, tick, text| Run {
        anchor: after(9, 1),
        ..text_run(first, tick, text)
    };
    let accepted = [
        // One station resumes at a later tick, and content splits a chain.
        change(&[a.clone(), reply((1, 3), 4, "c")], &[]),
        change(
            &[
                a.clone(),
                Run {
                    first: (1, 3),
                    tick: 3,
                    anchor: after(1, 2),
                    text: Err(2),
                },
            ],
            &[(1, 9, 1), (2, 1, 3)],
        ),
        change(&[a.clone(), text_run((2, 1), 1, "x")], &[]),
    ];
    for bytes in accepted {
        let decoded = Change::from_bytes(&bytes, LIMITS).unwrap();
        assert_eq!(decoded.to_bytes().unwrap(), bytes);
    }

    let refused = [
        // Order, station gaps, falling ticks, and splits of one run.
        change(&[text_run((2, 1), 1, "x"), a.clone()], &[]),
        change(&[a.clone(), a.clone()], &[]),
        change(&[a.clone(), reply((1, 4), 4, "c")], &[]),
        change(&[reply((1, 1), 3, "ab"), reply((1, 3), 4, "c")], &[]),
        change(
            &[
                a.clone(),
                Run {
                    anchor: after(1, 2),
                    ..text_run((1, 3), 3, "c")
                },
            ],
            &[],
        ),
        // Fields outside their domain.
        change(&[text_run((1, 0), 1, "a")], &[]),
        change(&[text_run((1, 1), 0, "a")], &[]),
        change(&[text_run((1, 1), 1, "")], &[]),
        change(
            &[Run {
                text: Err(0),
                ..a.clone()
            }],
            &[],
        ),
        change(
            &[Run {
                text: Ok(b"\xff"),
                ..a.clone()
            }],
            &[],
        ),
        change(
            &[Run {
                anchor: Some((3, 1, 1)),
                ..a.clone()
            }],
            &[],
        ),
        change(
            &[Run {
                anchor: after(1, 0),
                ..text_run((2, 1), 2, "x")
            }],
            &[],
        ),
        // Removals that are empty, unordered, mergeable, or among the inserts.
        change(&[], &[(1, 1, 0)]),
        change(&[], &[(1, 3, 1), (1, 1, 1)]),
        change(&[], &[(1, 1, 1), (1, 2, 1)]),
        change(std::slice::from_ref(&a), &[(1, 2, 2)]),
    ];
    for (index, bytes) in refused.iter().enumerate() {
        assert_eq!(
            Change::from_bytes(bytes, LIMITS),
            Err(FrameError::InvalidFormat),
            "case {index}"
        );
    }
    for bytes in [
        claim(&[(1, 0)], &[]),
        claim(&[(2, 1), (1, 1)], &[]),
        claim(&[(1, 1), (1, 1)], &[]),
        claim(&[(1, 2)], &[(1, 2, 2)]),
        claim(&[(1, 2)], &[(2, 1, 1)]),
    ] {
        assert_eq!(
            Claim::from_bytes(&bytes, LIMITS),
            Err(FrameError::InvalidFormat)
        );
    }
    let trailing = |tag, frame: Vec<u8>| {
        let body = &frame[24..frame.len() - 4];
        seal(tag, &[body, &[0]].concat())
    };
    assert_eq!(
        Change::from_bytes(&trailing(b"RHAPCHG\x01", change(&[], &[])), LIMITS),
        Err(FrameError::InvalidFormat)
    );
    assert_eq!(
        Claim::from_bytes(&trailing(b"RHAPCLM\x01", claim(&[], &[])), LIMITS),
        Err(FrameError::InvalidFormat)
    );
}

#[test]
fn another_kind_of_frame_is_malformed_under_any_limit() {
    let mut ada = replica(1);
    ada.insert(0, "a").unwrap();
    let change = replica(2).insert(0, "b").unwrap();
    ada.receive_change(&change).unwrap();
    let snapshot = ada.snapshot().to_bytes().unwrap();
    let change = change.to_bytes().unwrap();
    let claim = ada.claim().to_bytes().unwrap();
    for limits in [Limits::at_most(0), LIMITS] {
        let malformed = Some(FrameError::InvalidFormat);
        assert_eq!(Update::from_bytes(&claim, limits).err(), malformed);
        for other in [&change, &claim] {
            assert_eq!(Snapshot::from_bytes(other, limits).err(), malformed);
        }
        for other in [&snapshot, &claim] {
            assert_eq!(Change::from_bytes(other, limits).err(), malformed);
        }
        for other in [&snapshot, &change] {
            assert_eq!(Claim::from_bytes(other, limits).err(), malformed);
        }
    }
}

#[test]
fn declared_sizes_are_bounded_before_they_are_reserved() {
    let limits = Limits::at_most(3);
    let over = |limit, required| FrameError::Invalid(capacity(limit, required));
    let long = Run {
        text: Err(u32::MAX),
        ..text_run((1, 1), 1, "")
    };
    let anchored = Run {
        anchor: Some((1, 2, 4)),
        ..text_run((1, 1), 1, "a")
    };
    for (bytes, required) in [
        (change(&[long], &[]), u32::MAX as usize),
        (change(&[], &[(1, 1, u32::MAX)]), u32::MAX as usize),
        (change(&[], &[(1, u64::MAX, 1)]), usize::MAX),
        (change(&[text_run((1, 1), u64::MAX, "a")], &[]), usize::MAX),
        (change(&[text_run((1, 1), 4, "a")], &[]), 4),
        (change(&[anchored], &[]), 4),
        (change(&[text_run((1, 1), 1, "ab")], &[(2, 1, 2)]), 4),
    ] {
        let refusal = Err(over(3, required));
        assert_eq!(Change::from_bytes(&bytes, limits), refusal);
    }
    assert_eq!(
        Claim::from_bytes(&claim(&[(1, 2), (2, 2)], &[]), limits),
        Err(over(3, 4))
    );
    assert_eq!(
        Claim::from_bytes(&claim(&[(1, u64::MAX)], &[]), LIMITS),
        Err(over(4096, usize::MAX))
    );
    // More rows than elements allowed, with every row present.
    let limits = Limits::at_most(100);
    let capacity = over(100, 101);
    let runs: Vec<_> = (1..=101)
        .map(|station| text_run((station, 1), 1, "a"))
        .collect();
    let rows: Vec<_> = (1..=101).map(|station| (station, 1, 1)).collect();
    let held: Vec<_> = (1..=101).map(|station| (station, 1)).collect();
    for bytes in [change(&runs, &[]), change(&[], &rows)] {
        let usage = allocation_counter::measure(|| {
            assert_eq!(
                Change::from_bytes(&bytes, limits).as_ref().err(),
                Some(&capacity)
            );
        });
        assert_eq!(usage.count_total, 0, "{usage:?}");
    }
    let bytes = claim(&held, &[]);
    let usage = allocation_counter::measure(|| {
        assert_eq!(
            Claim::from_bytes(&bytes, limits).as_ref().err(),
            Some(&capacity)
        );
    });
    assert_eq!(usage.count_total, 0, "{usage:?}");
    for tag in [b"RHAPCHG\x01", b"RHAPCLM\x01"] {
        let usage = allocation_counter::measure(|| {
            let bytes = seal(tag, &[0xff; 8]);
            assert!(Change::from_bytes(&bytes, Limits::default()).is_err());
            assert!(Claim::from_bytes(&bytes, Limits::default()).is_err());
        });
        assert!(usage.bytes_max < 1024, "{usage:?}");
    }
}

#[test]
fn sync_costs_follow_the_change_and_not_the_document() {
    let limits = Limits::default();
    let costs = [2_000, 200_000].map(|len| {
        let mut ada = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(1), limits);
        ada.insert(0, &"x".repeat(len)).unwrap();
        // Minerva expands a station's visible prefix once, at its first hole.
        ada.delete(4..5).unwrap();
        let mut bea =
            Rhapsode::restore(Writer::assume_exclusive(2), ada.snapshot().clone(), limits).unwrap();
        bea.receive_change(&ada.insert(0, "warm").unwrap()).unwrap();

        let before = bea.claim();
        let typed = ada.insert(len / 2, "y").unwrap();
        let removed = ada.delete(8..9).unwrap();
        let edits = [&typed, &removed].map(|edit| edit.to_bytes().unwrap().len());
        assert_eq!(edits, [36 + 39, 36 + 16]);

        let mut owed = None;
        let collect = allocation_counter::measure(|| {
            owed = Some(ada.changes_since(&before).unwrap());
        });
        let owed = owed.unwrap();
        let apply = allocation_counter::measure(|| {
            bea.receive_change(&owed).unwrap();
        });
        assert_eq!(ada.snapshot(), bea.snapshot());
        assert!(apply.bytes_total < 32 * 1024, "{len}: {apply:?}");
        let claim = bea.claim().to_bytes().unwrap().len();
        (claim, owed.to_bytes().unwrap().len(), collect.bytes_total)
    });
    assert_eq!(costs[0], costs[1]);
}

#[test]
fn edits_scattered_over_shared_text_do_not_rebuild_its_context() {
    let limits = Limits::default();
    let cost = |gaps: usize| {
        let writer = |station, base: &Snapshot| {
            Rhapsode::restore(Writer::assume_exclusive(station), base.clone(), limits).unwrap()
        };
        let mut origin = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(9), limits);
        origin.insert(0, &"x".repeat(gaps + 1)).unwrap();
        let base = origin.snapshot();
        let (mut ada, mut bea) = (writer(1, base), writer(2, base));
        let (mut hub, mut late) = (writer(3, base), writer(4, base));
        // Two writers visit the same gaps in opposite directions, so no order
        // suits both the shared gaps and both writers' counters.
        for gap in 1..=gaps {
            hub.receive_change(&ada.insert(2 * gap - 1, "a").unwrap())
                .unwrap();
            hub.receive_change(&bea.insert(gaps + 1 - gap, "b").unwrap())
                .unwrap();
        }
        let owed = hub.changes_since(&late.claim()).unwrap();
        let cost = allocation_counter::measure(|| {
            late.receive_change(&owed).unwrap();
        });
        assert_eq!(late.snapshot(), hub.snapshot());
        cost.bytes_total
    };
    let (small, large) = (cost(250), cost(2_000));
    assert!(large < 12 * small, "{small} then {large}");
}

proptest! {
    // Random runs over few dots, so that gaps, conflicts and overlaps are common.
    #[test]
    fn any_decodable_change_is_admitted_soundly_or_refused_inertly(
        runs in prop::collection::vec(
            ((0u32..4, 1u64..6), 1u64..8, prop::option::of((1u8..3, 0u32..4, 1u64..6)), 1usize..4),
            1..6,
        ),
        base in prop::collection::vec((0usize..4, 0usize..3), 0..5),
    ) {
        let mut runs: Vec<_> = runs
            .iter()
            .map(|&(first, tick, anchor, len)| Run {
                anchor: anchor.filter(|_| tick > 1),
                ..text_run(first, tick, &"abc"[..len])
            })
            .collect();
        runs.sort_by_key(|run| (run.tick, run.first.0));
        let mut peers = [0, 1, 2].map(replica);
        for (writer, at) in base {
            let edit = {
                let writer = &mut peers[writer % 2];
                let at = at.min(writer.len());
                writer.insert(at, "a").unwrap()
            };
            peers[2].receive_change(&edit).unwrap();
        }
        let late = &mut peers[2];
        let before = late.snapshot().clone();
        if let Ok(change) = Change::from_bytes(&change(&runs, &[]), LIMITS) {
            match late.receive_change(&change) {
                Ok(_) => assert_sound(late),
                Err(_) => prop_assert_eq!(late.snapshot(), &before),
            }
        }
    }
}

#[test]
fn an_answer_still_applies_after_its_claimant_has_advanced() {
    let (mut ada, mut bea) = (replica(1), replica(2));
    let first = ada.insert(0, "a🐺").unwrap();
    let stale = bea.claim();
    bea.receive_change(&first).unwrap();
    ada.insert(2, "é☕").unwrap();
    ada.delete(0..1).unwrap();
    // One run, whose first half the claimant received in the meantime.
    bea.receive_change(&ada.changes_since(&stale).unwrap())
        .unwrap();
    assert_eq!(bea.text(), "🐺é☕");
    assert_eq!(bea.snapshot(), ada.snapshot());
}

#[test]
fn a_late_claim_joins_wide_concurrent_siblings() {
    let mut hub = replica(0);
    for station in 1..=4096 {
        // Each writer starts from nothing, so all of them share one slot.
        let edit = replica(station).insert(0, "a").unwrap();
        hub.receive_change(&edit).unwrap();
    }
    let mut late = replica(u32::MAX);
    let owed = hub.changes_since(&late.claim()).unwrap();
    late.receive_change(&owed).unwrap();
    assert_eq!(late.snapshot(), hub.snapshot());
    assert_sound(&late);
}

#[test]
fn a_late_claim_receives_fragmented_history_in_anchor_order() {
    const RUNS: usize = 8_192;
    let limits = Limits::at_most(2 * RUNS + 4);
    let mut root = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(2), limits);
    let mut editor = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(1), limits);
    editor
        .receive_change(&root.insert(0, "root").unwrap())
        .unwrap();
    for _ in 0..RUNS {
        editor.insert(0, "xy").unwrap();
    }
    let mut late = Rhapsode::new(DOCUMENT, Writer::assume_exclusive(3), limits);
    let owed = editor.changes_since(&late.claim()).unwrap();
    late.receive_change(&owed).unwrap();
    assert_eq!(late.snapshot(), editor.snapshot());
    assert_eq!(late.text(), "xy".repeat(RUNS) + "root");
}

#[derive(Clone, Debug)]
enum Step {
    Edit(usize, usize, usize, Vec<char>),
    Deliver(usize, usize),
    Pull(usize, usize),
    Snapshot(usize, usize),
}

fn step() -> impl Strategy<Value = Step> {
    let edit = (
        0..3usize,
        any::<usize>(),
        0..6usize,
        prop::collection::vec(any::<char>(), 0..5),
    )
        .prop_map(|(at, start, width, text)| Step::Edit(at, start, width, text));
    prop_oneof![
        4 => edit,
        4 => (0..3usize, any::<usize>()).prop_map(|(to, pick)| Step::Deliver(to, pick)),
        1 => (0..3usize, 0..3usize).prop_map(|(to, from)| Step::Pull(to, from)),
        1 => (0..3usize, 0..3usize).prop_map(|(to, from)| Step::Snapshot(to, from)),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(192))]

    #[test]
    fn any_mix_of_changes_claims_and_snapshots_converges(
        steps in prop::collection::vec(step(), 0..48),
    ) {
        const STATIONS: [u32; 3] = [0, 1, u32::MAX];
        let mut replicas = STATIONS.map(replica);
        let mut log = Vec::new();
        for step in steps {
            match step {
                Step::Edit(at, start, width, text) => {
                    let text = text.iter().collect::<String>();
                    let start = start % (replicas[at].len() + 1);
                    let end = (start + width).min(replicas[at].len());
                    let held = replicas[at].snapshot().sequence();
                    let left = start.checked_sub(1).and_then(|i| held.order_at(i));
                    let anchor = held.anchor_for_visual_insert(left.map(Into::into));
                    let station = STATIONS[at];
                    let first = dot(station, held.woven().high_water_of(station) + 1);
                    let change = replicas[at].replace(start..end, &text).unwrap();
                    if !text.is_empty() {
                        // However it is found, the anchor is the one Minerva picks.
                        let locus = replicas[at].snapshot().sequence().locus(first).unwrap();
                        prop_assert_eq!(locus.anchor, anchor);
                    }
                    log.push(Change::from_bytes(&change.to_bytes().unwrap(), LIMITS).unwrap());
                }
                Step::Deliver(to, pick) if !log.is_empty() => {
                    let before = replicas[to].snapshot().clone();
                    match replicas[to].receive_change(&log[pick % log.len()]) {
                        Ok(received) => {
                            let changed = replicas[to].snapshot() != &before;
                            prop_assert_eq!(received.changed(), changed);
                        }
                        Err(Error::Premature { .. }) => {
                            prop_assert_eq!(replicas[to].snapshot(), &before);
                        }
                        Err(error) => return Err(TestCaseError::fail(error.to_string())),
                    }
                }
                Step::Deliver(..) => {}
                Step::Pull(to, from) => {
                    let claim = replicas[to].claim();
                    let claim = Claim::from_bytes(&claim.to_bytes().unwrap(), LIMITS).unwrap();
                    let owed = replicas[from].changes_since(&claim).unwrap();
                    let bytes = owed.to_bytes().unwrap();
                    let decoded = Change::from_bytes(&bytes, LIMITS).unwrap();
                    prop_assert_eq!(&decoded, &owed);
                    let mut joined = Rhapsode::restore(
                        Writer::assume_exclusive(9), replicas[to].snapshot().clone(), LIMITS,
                    ).unwrap();
                    joined.receive(replicas[from].snapshot()).unwrap();
                    replicas[to].receive_change(&decoded).unwrap();
                    prop_assert_eq!(replicas[to].snapshot(), joined.snapshot());
                }
                Step::Snapshot(to, from) => {
                    let incoming = replicas[from].snapshot().clone();
                    let before = replicas[to].snapshot().clone();
                    let received = replicas[to].receive(&incoming).unwrap();
                    prop_assert_eq!(received.changed(), replicas[to].snapshot() != &before);
                }
            }
            for replica in &replicas {
                assert_sound(replica);
            }
        }

        // Replaying the whole log in causal order is enough for a newcomer.
        let mut late = replica(8);
        for change in &log {
            late.receive_change(change).unwrap();
        }
        for _ in 0..2 {
            for (to, from) in [(0, 1), (1, 2), (2, 0)] {
                let owed = replicas[from].changes_since(&replicas[to].claim()).unwrap();
                replicas[to].receive_change(&owed).unwrap();
            }
        }
        for replica in &replicas {
            prop_assert_eq!(replica.snapshot(), late.snapshot());
        }
    }

    #[test]
    fn any_accepted_frame_mutation_reencodes_exactly(index in any::<usize>(), delta in 1u8..=255) {
        let (mut ada, mut bea) = (replica(1), replica(2));
        let first = ada.insert(0, "a🦉b").unwrap();
        bea.receive_change(&first).unwrap();
        let stale = bea.claim();
        bea.replace(1..2, "xyz").unwrap();
        bea.delete(2..3).unwrap();
        for (tag, bytes) in [
            (b"RHAPCHG\x01", bea.changes_since(&stale).unwrap().to_bytes().unwrap()),
            (b"RHAPCLM\x01", bea.claim().to_bytes().unwrap()),
        ] {
            let mut body = bytes[24..bytes.len() - 4].to_vec();
            let at = index % body.len();
            body[at] ^= delta;
            let bytes = seal(tag, &body);
            if let Ok(decoded) = Change::from_bytes(&bytes, LIMITS) {
                prop_assert_eq!(decoded.to_bytes().unwrap(), bytes.clone());
                let before = ada.snapshot().clone();
                match ada.receive_change(&decoded) {
                    Ok(_) => assert_sound(&ada),
                    Err(_) => prop_assert_eq!(ada.snapshot(), &before),
                }
            }
            if let Ok(decoded) = Claim::from_bytes(&bytes, LIMITS) {
                prop_assert_eq!(decoded.to_bytes().unwrap(), bytes);
                bea.snapshot().changes_since(&decoded).unwrap();
            }
        }
    }
}
