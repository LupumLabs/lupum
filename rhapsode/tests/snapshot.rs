//! Portable snapshot format, admission and merge contracts.

use minerva::metis::Dot;
use proptest::{prelude::*, sample::Index};
use rhapsode::text::{Change, DocumentId, Snapshot, TextError, TextLimits};
use rhapsode::{FrameError, Text, Writer};

const DOCUMENT: DocumentId = DocumentId(0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f);
const LIMITS: TextLimits = TextLimits::MAX.with_max_retained(128);
const CHANGE: u8 = 1;
const SNAPSHOT: u8 = 3;
// The header and the document come before the body.
const BODY: usize = 7 + 16;

fn writer(station: u32) -> Text {
    Text::new(DOCUMENT, Writer::assume_exclusive(station), LIMITS)
}

fn replica(station: u32, text: &str) -> Text {
    let mut replica = writer(station);
    replica.insert(0, text).unwrap();
    replica
}

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

fn capacity(limit: usize, required: usize) -> FrameError {
    FrameError::Invalid(TextError::LimitExceeded { limit, required })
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

/// A run as a frame spells it: its first dot, its tick, its anchor with the side, and
/// its text, or its length if it was removed.
#[derive(Clone, Copy, Debug)]
struct Run<'a>(
    (u32, u64),
    u64,
    Option<(u8, u32, u64)>,
    Result<&'a str, u32>,
);

/// The body of any edits, including those that no encoder could produce.
fn edits(runs: &[Run<'_>], removed: &[(u32, u64, u32)]) -> Vec<u8> {
    let mut body = (runs.len() as u32).to_be_bytes().to_vec();
    for Run((station, counter), tick, anchor, text) in runs {
        body.extend(station.to_be_bytes());
        body.extend(counter.to_be_bytes());
        body.extend(tick.to_be_bytes());
        body.push(anchor.map_or(0, |(side, ..)| side));
        if let Some((_, station, counter)) = anchor {
            body.extend(station.to_be_bytes());
            body.extend(counter.to_be_bytes());
        }
        body.push(u8::from(text.is_ok()));
        body.extend(
            text.map_or_else(|len| len, |text| text.len() as u32)
                .to_be_bytes(),
        );
        body.extend(text.unwrap_or_default().bytes());
    }
    body.extend((removed.len() as u32).to_be_bytes());
    for (station, counter, len) in removed {
        body.extend(station.to_be_bytes());
        body.extend(counter.to_be_bytes());
        body.extend(len.to_be_bytes());
    }
    body
}

fn framed(kind: u8, body: &[u8]) -> Vec<u8> {
    let start = [&b"RHAP\x01\x04"[..], &[kind], &DOCUMENT.0.to_be_bytes()];
    seal([&start.concat(), body].concat())
}

fn decode(runs: &[Run<'_>], removed: &[(u32, u64, u32)]) -> Result<Snapshot, FrameError> {
    Snapshot::from_bytes(&framed(SNAPSHOT, &edits(runs, removed)), LIMITS)
}

/// The snapshot that an empty replica reaches if it receives this body as a change.
fn received(body: &[u8]) -> Option<Snapshot> {
    let change = Change::from_bytes(&framed(CHANGE, body), LIMITS).ok()?;
    let mut empty = writer(u32::MAX - 1);
    empty.receive(&change).ok()?;
    Some(empty.into_snapshot())
}

#[test]
fn empty_frame_at_zero_capacity() {
    let bytes = b"RHAP\x01\x04\x03\
        \x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\
        \0\0\0\0\0\0\0\0\x08\xb1\x7f\x41";
    let empty = writer(0).into_snapshot();
    assert_eq!(empty.to_bytes().unwrap(), bytes);
    assert_eq!(
        Snapshot::from_bytes(bytes, TextLimits::MAX.with_max_retained(0)),
        Ok(empty)
    );
}

#[test]
fn a_snapshot_spells_every_edit_since_the_empty_text() {
    let mut ada = replica(1, "a🦉b");
    let mut bea = writer(7);
    bea.receive(&ada.snapshot().into()).unwrap();
    bea.insert(0, "x").unwrap();
    bea.insert(4, "y").unwrap();
    ada.delete(1..2).unwrap();
    ada.receive(&bea.snapshot().into()).unwrap();
    assert_eq!(ada.text(), "xaby");
    let runs = [
        Run((1, 1), 1, None, Ok("a")),
        Run((1, 2), 2, Some((1, 1, 1)), Err(1)),
        Run((1, 3), 3, Some((1, 1, 2)), Ok("b")),
        Run((7, 1), 4, Some((2, 1, 1)), Ok("x")),
        Run((7, 2), 5, Some((1, 1, 3)), Ok("y")),
    ];
    let body = edits(&runs, &[]);
    assert_eq!(ada.snapshot().to_bytes(), Ok(framed(SNAPSHOT, &body)));
    let change = ada.changes_since(&writer(9).claim()).unwrap();
    assert_eq!(change.to_bytes(), Ok(framed(CHANGE, &body)));
    assert_eq!(decode(&runs, &[]).as_ref(), Ok(ada.snapshot()));
}

#[test]
fn only_a_history_that_writers_could_leave_is_a_snapshot() {
    let after = |station, counter| Some((1, station, counter));
    let root = Run((1, 1), 1, None, Ok("ab"));
    let reply = |tick, anchor| [root, Run((2, 1), tick, anchor, Ok("c"))];
    // Concurrent ticks may repeat, at the origin and later.
    for (runs, text) in [
        (&reply(3, after(1, 2))[..], "abc"),
        (&reply(3, Some((2, 1, 1))), "cab"),
        (&reply(2, after(1, 1)), "acb"),
        (&reply(1, None), "cab"),
    ] {
        let snapshot = decode(runs, &[]).unwrap();
        let restored = Text::restore(snapshot, Writer::assume_exclusive(3), LIMITS);
        assert_eq!(restored.unwrap().text(), text);
    }

    let unplaced = |station, counter| TextError::Unplaced {
        dot: dot(station, counter),
    };
    let rank = |station, counter| TextError::InvalidRank {
        dot: dot(station, counter),
    };
    let later = |counter, tick, anchor| [root, Run((1, counter), tick, anchor, Ok("c"))];
    for (runs, removed, error) in [
        // Each station counts from one.
        (
            &[root, Run((2, 2), 3, after(1, 2), Ok("c"))][..],
            &[][..],
            TextError::HistoryGap { station: 2 },
        ),
        // An anchor is present: not of an unknown station, nor past a run.
        (&reply(3, after(9, 1)), &[], unplaced(2, 1)),
        (&reply(3, after(0, 1)), &[], unplaced(2, 1)),
        (&reply(3, after(1, 3)), &[], unplaced(2, 1)),
        // A removal names what is present, and that travels with its run.
        (&[root], &[(1, 3, 1)], unplaced(1, 3)),
        (&[], &[(2, 1, 1)], unplaced(2, 1)),
        // Only an empty document takes an insertion at the origin.
        (&reply(2, None), &[], rank(2, 1)),
        // An anchor ranks below its dependent, so none leads back to itself.
        (&reply(1, after(1, 1)), &[], rank(2, 1)),
        (&reply(2, after(1, 2)), &[], rank(2, 1)),
        (&reply(3, after(2, 1)), &[], rank(2, 1)),
        // Ticks leave no gap.
        (&reply(4, after(1, 2)), &[], rank(2, 1)),
        (&later(3, 4, after(1, 1)), &[], rank(1, 3)),
    ] {
        let refused = decode(runs, removed);
        assert_eq!(refused, Err(error.into()), "{runs:?} {removed:?}");
        assert_eq!(received(&edits(runs, removed)), None);
    }

    let tail = |tick, anchor, text| [root, Run((1, 3), tick, anchor, text)];
    for (runs, removed) in [
        // Runs in order, each once.
        (&[Run((2, 1), 1, None, Ok("c")), root][..], &[][..]),
        (&[root, root], &[]),
        // A station's counters have no gap, and its ticks rise.
        (&later(4, 3, after(1, 1)), &[]),
        (&tail(2, after(1, 1), Ok("c")), &[]),
        // Runs are maximal.
        (&tail(3, after(1, 2), Ok("c")), &[]),
        // What is present is removed in its run and nowhere else.
        (&[root], &[(1, 2, 1)]),
        (&[root], &[(1, 1, 3)]),
        (&[root], &[(1, 1, 0)]),
    ] {
        let refused = decode(runs, removed);
        assert_eq!(refused, Err(FrameError::InvalidFormat), "{runs:?}");
        assert_eq!(received(&edits(runs, removed)), None);
    }
    assert!(decode(&tail(3, after(1, 2), Err(1)), &[]).is_ok());
    assert!(decode(&tail(3, after(1, 1), Ok("c")), &[]).is_ok());
}

#[test]
fn an_incomplete_snapshot_is_received_as_any_change_is() {
    let mut ada = replica(1, "ab");
    let mut bea = writer(2);
    bea.receive(&ada.snapshot().into()).unwrap();
    let removal = ada.delete(0..1).unwrap();

    let mut frame = removal.to_bytes().unwrap();
    frame.truncate(frame.len() - 4);
    frame[6] = SNAPSHOT;
    let frame = seal(frame);
    assert!(Snapshot::from_bytes(&frame, LIMITS).is_err());
    let change = Change::from_bytes(&frame, LIMITS).unwrap();
    assert_eq!(change, removal);

    assert_eq!(bea.receive(&change), Ok(true));
    assert_eq!(bea.snapshot(), ada.snapshot());
    let lacking = writer(3).receive(&change);
    assert_eq!(lacking, Err(TextError::Premature { dot: dot(1, 1) }));
}

#[test]
fn restored_tombstones_prevent_resurrection_and_counter_reuse() {
    let mut writer = replica(u32::MAX, "A🦉e\u{301}");
    let stale = writer.snapshot().to_bytes().unwrap();
    writer.delete(0..4).unwrap();
    let saved = writer.into_snapshot().to_bytes().unwrap();
    assert_eq!(
        Snapshot::from_bytes(&saved, TextLimits::MAX.with_max_retained(3)),
        Err(capacity(3, 4))
    );
    let decoded = Snapshot::from_bytes(&saved, TextLimits::MAX.with_max_retained(4)).unwrap();
    let mut writer = Text::restore(decoded, Writer::assume_exclusive(u32::MAX), LIMITS).unwrap();
    writer
        .receive(&Change::from_bytes(&stale, LIMITS).unwrap())
        .unwrap();
    assert!(writer.is_empty());
    writer.insert(0, "\0\u{10ffff}").unwrap();
    assert_eq!(writer.text(), "\0\u{10ffff}");
    assert_eq!(
        writer.snapshot().characters().get(&dot(u32::MAX, 5)),
        Some(&'\0')
    );
}

#[test]
fn declared_sizes_are_bounded_before_they_are_reserved() {
    let limits = TextLimits::MAX.with_max_retained(3);
    let after = |station, counter| Some((1, station, counter));
    let ab = Run((1, 1), 1, None, Ok("ab"));
    let all = u32::MAX as usize;
    for (runs, removed, required) in [
        (&[Run((1, 1), 1, None, Err(u32::MAX))][..], &[][..], all),
        (&[ab, Run((2, 1), 3, after(1, 2), Err(2))], &[], 4),
        (&[ab], &[(2, 1, 2)], 4),
        (&[], &[(1, 1, u32::MAX)], all),
        // No element of so small a history has such a counter, tick or anchor.
        (&[Run((1, 4), 1, None, Ok("a"))], &[], 4),
        (&[Run((1, 1), u64::MAX, None, Ok("a"))], &[], usize::MAX),
        (&[Run((1, 1), 2, after(1, 4), Ok("a"))], &[], 4),
    ] {
        let frame = framed(SNAPSHOT, &edits(runs, removed));
        let refused = Snapshot::from_bytes(&frame, limits);
        assert_eq!(refused, Err(capacity(3, required)), "{runs:?} {removed:?}");
    }

    // More rows than elements allowed, with every row present, and more than
    // the frame has room for.
    let roots: Vec<_> = (1..=129)
        .map(|station| Run((station, 1), 1, None, Ok("a")))
        .collect();
    let gone: Vec<_> = (1..=129).map(|station| (station, 1, 1)).collect();
    let over = capacity(128, 129);
    for (body, refusal) in [
        (edits(&roots, &[]), over.clone()),
        (edits(&[], &gone), over),
        ([0xff; 8].to_vec(), FrameError::InvalidFormat),
        ([[0; 4], [0xff; 4]].concat(), FrameError::InvalidFormat),
    ] {
        let frame = framed(SNAPSHOT, &body);
        let usage = allocation_counter::measure(|| {
            assert_eq!(Snapshot::from_bytes(&frame, LIMITS).err(), Some(refusal));
        });
        assert_eq!(usage.count_total, 0, "{usage:?}");
    }
}

#[test]
fn fields_outside_their_domain_are_refused() {
    let original = payload(replica(7, "ab").snapshot());
    // The only run follows its count, and its text the count of removed runs.
    let run = BODY + 4;
    for (start, bytes) in [
        (0, &b"r"[..]),
        (BODY, &2u32.to_be_bytes()),
        (run + 4, &0u64.to_be_bytes()),
        (run + 12, &0u64.to_be_bytes()),
        (run + 20, &[3]),
        (run + 21, &[2]),
        (run + 22, &0u32.to_be_bytes()),
        (run + 22, &3u32.to_be_bytes()),
        (run + 26, b"\xff"),
        (run + 28, &1u32.to_be_bytes()),
    ] {
        let mut malformed = original.clone();
        malformed[start..start + bytes.len()].copy_from_slice(bytes);
        assert_eq!(
            Snapshot::from_bytes(&seal(malformed), LIMITS),
            Err(FrameError::InvalidFormat),
            "{start}"
        );
    }
    let trailing = [&original[..], &[0]].concat();
    assert_eq!(
        Snapshot::from_bytes(&seal(trailing), LIMITS),
        Err(FrameError::InvalidFormat)
    );
}

#[derive(Clone, Debug)]
enum Step {
    Edit(usize, Index, usize, String),
    /// Twice at one place, so that text grows backwards there.
    Back(usize, String),
    Pull(usize, usize),
    Join(usize, usize),
    /// The writer leaves and comes back from its frame, as itself or another.
    Restart(usize, bool),
}

fn step() -> impl Strategy<Value = Step> {
    let at = || 0..4usize;
    prop_oneof![
        5 => (at(), any::<Index>(), 0..6usize, "\\PC{0,4}")
            .prop_map(|(at, start, width, text)| Step::Edit(at, start, width, text)),
        3 => (at(), "[a-z]{1,2}").prop_map(|(at, text)| Step::Back(at, text)),
        3 => (at(), at()).prop_map(|(to, from)| Step::Pull(to, from)),
        1 => (at(), at()).prop_map(|(to, from)| Step::Join(to, from)),
        1 => (at(), any::<bool>()).prop_map(|(at, same)| Step::Restart(at, same)),
    ]
}

proptest! {
    #[test]
    fn a_snapshot_read_back_is_the_same_in_every_way(
        steps in prop::collection::vec(step(), 0..40),
        later in prop::collection::vec((any::<Index>(), 0..5usize, "[a-z]{0,3}"), 0..5),
    ) {
        let limits = TextLimits::MAX.with_max_retained(4096);
        let new = |station| Text::new(DOCUMENT, Writer::assume_exclusive(station), limits);
        let resume = |station, snapshot: &Snapshot| {
            Text::restore(snapshot.clone(), Writer::assume_exclusive(station), limits).unwrap()
        };
        let read_back = |snapshot: &Snapshot| {
            Snapshot::from_bytes(&snapshot.to_bytes().unwrap(), limits).unwrap()
        };
        let edit = |text: &mut Text, start: &Index, width: usize, new: &str| {
            let start = start.index(text.len() + 1);
            text.replace(start..(start + width).min(text.len()), new).unwrap()
        };
        let mut stations = [0, 1, 7, u32::MAX];
        let mut replicas = stations.map(new);
        for (fresh, step) in (100..).zip(steps) {
            match step {
                Step::Edit(at, start, width, text) => {
                    edit(&mut replicas[at], &start, width, &text);
                }
                Step::Back(at, text) => {
                    let place = replicas[at].len() / 2;
                    replicas[at].insert(place, &text).unwrap();
                    replicas[at].insert(place, &text).unwrap();
                }
                Step::Pull(to, from) => {
                    let owed = replicas[from].changes_since(&replicas[to].claim()).unwrap();
                    replicas[to].receive(&owed).unwrap();
                }
                Step::Join(to, from) => {
                    let whole = replicas[from].snapshot().into();
                    replicas[to].receive(&whole).unwrap();
                }
                Step::Restart(at, same) => {
                    if !same {
                        stations[at] = fresh;
                    }
                    replicas[at] = resume(stations[at], &read_back(replicas[at].snapshot()));
                }
            }
        }
        for (station, replica) in stations.into_iter().zip(&replicas) {
            let held = replica.snapshot();
            let again = read_back(held);
            prop_assert_eq!(&again, held);
            prop_assert_eq!(again.sequence(), held.sequence());
            prop_assert_eq!(again.characters(), held.characters());
            prop_assert_eq!(again.claim(), held.claim());
            for peer in &replicas {
                let [one, two] = [held, &again].map(|text| text.changes_since(&peer.claim()));
                prop_assert_eq!(one.unwrap().to_bytes(), two.unwrap().to_bytes());
            }
            let mut texts = [held, &again].map(|text| resume(station, text));
            prop_assert_eq!(replica.text(), texts[1].text());
            for (start, width, new) in &later {
                let [one, two] = texts.each_mut().map(|text| edit(text, start, *width, new));
                prop_assert_eq!(one.to_bytes(), two.to_bytes());
            }
            for peer in &replicas {
                let [one, two] = texts.each_mut().map(|text| text.receive(&peer.snapshot().into()));
                prop_assert_eq!(one, two);
            }
            prop_assert_eq!(texts[0].snapshot(), texts[1].snapshot());
            prop_assert_eq!(texts[0].text(), texts[1].text());
        }
    }

    /// Mostly plausible histories, so that both answers are common.
    #[test]
    fn a_snapshot_is_what_an_empty_replica_receives_as_a_change(
        picks in prop::collection::vec(
            (0..3u32, any::<Index>(), 0..12u64, 0..12u64, 1..4usize, any::<bool>()), 0..6,
        ),
        removed in prop::option::weighted(0.05, (0..3u32, 1..4u64, 1..3u32)),
    ) {
        let (mut ends, mut last) = ([0; 3], 0);
        let mut held = Vec::<(u32, u64)>::new();
        let mut runs = Vec::new();
        for (station, at, slip, back, len, gone) in picks {
            // Now and then a counter, a tick or an anchor is off.
            let counter = ends[station as usize] + 1 + u64::from(slip == 0);
            let tick = (last + 1 + u64::from(slip == 1)).saturating_sub(back / 6).max(1);
            let anchor = ((tick > 1) != (slip == 2)).then(|| {
                let (station, counter) = match held.len() {
                    0 => (station, 1),
                    held_len => held[at.index(held_len)],
                };
                (1 + (back % 2) as u8, station, counter + u64::from(slip == 3))
            });
            let text = if gone { Err(len as u32) } else { Ok(&"abc"[..len]) };
            runs.push(Run((station, counter), tick, anchor, text));
            ends[station as usize] = counter + len as u64 - 1;
            last = last.max(tick + len as u64 - 1);
            held.extend((counter..counter + len as u64).map(|counter| (station, counter)));
        }
        runs.sort_by_key(|&Run((station, _), tick, ..)| (tick, station));
        let body = edits(&runs, removed.as_slice());
        let decoded = Snapshot::from_bytes(&framed(SNAPSHOT, &body), LIMITS);
        if let Ok(decoded) = &decoded {
            prop_assert_eq!(decoded.to_bytes(), Ok(framed(SNAPSHOT, &body)));
        }
        prop_assert_eq!(decoded.ok(), received(&body));
    }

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
        let old = a.snapshot().into();
        a.receive(&b.snapshot().into()).unwrap();
        b.receive(&old).unwrap();
        let bytes = a.snapshot().to_bytes().unwrap();
        prop_assert_eq!(&bytes, &b.snapshot().to_bytes().unwrap());
        let cap = TextLimits::MAX.with_max_retained(left.len() + right.len());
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
fn snapshot_to_bytes_streams_bit_identical_without_text_clone() {
    let limits = TextLimits::default();
    let mut a = Text::new(DOCUMENT, Writer::assume_exclusive(1), limits);
    let mut b = Text::new(DOCUMENT, Writer::assume_exclusive(2), limits);
    let chunk = "café🦉".repeat(2_000); // 10,000 scalars, 18,000 UTF-8 bytes
    let c1 = a.insert(0, &chunk).unwrap();
    b.receive(&c1).unwrap();
    let c2 = b.delete(100..200).unwrap();
    let c3 = b.insert(100, "middle-🚀").unwrap();
    a.receive(&c2).unwrap();
    a.receive(&c3).unwrap();

    let snap = a.snapshot();
    let change_bytes = Change::from(snap).to_bytes().unwrap();

    let mut snap_bytes = Vec::new();
    let usage = allocation_counter::measure(|| {
        snap_bytes = snap.to_bytes().unwrap();
    });

    // Body bytes (past the 7-byte header and before the 4-byte checksum) must be bit-identical
    // to `Change::from(snap).to_bytes()`.
    assert_eq!(snap_bytes.len(), change_bytes.len());
    assert_eq!(
        &snap_bytes[BODY..snap_bytes.len() - 4],
        &change_bytes[BODY..change_bytes.len() - 4]
    );
    assert_eq!(Snapshot::from_bytes(&snap_bytes, limits).unwrap(), *snap);

    // Streaming directly from `snapshot.characters()` avoids cloning the 18 KB visible text
    // into a throwaway `Change::text` String (only `Vec<HistoryRun>` + exact output frame).
    assert!(
        usage.count_total <= 4,
        "expected <= 4 allocs in Snapshot::to_bytes, got {usage:?}"
    );
    assert!(
        usage.bytes_total <= (snap_bytes.len() as u64) + 2_048,
        "expected streamed Snapshot::to_bytes to avoid full text clone: frame={}B, usage={usage:?}",
        snap_bytes.len()
    );
}
