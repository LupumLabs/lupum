//! Wire format 1, frozen. `golden/v1.txt` holds a sample of everything the format can say and of
//! everything a decoder refuses, for this crate and any other implementation.
//!
//! A line may be added. A line that has to change means a new version byte. The exceptions came
//! before the first release, and `docs/design.adoc` records them.
//!
//! To add one, extend `spoken` or `forged` and copy the line the failure prints.

mod support;

use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use fora::{
    Board, DecodeError, Delta, Frame, Limits, MessageId, Query, Reply, RestoreError, Station,
    Subject,
};
use support::*;

const FROZEN: &str = include_str!("golden/v1.txt");

/// One line: what the sample shows, what a decoder says, and the bytes.
type Sample = (String, String, Vec<u8>);

fn frozen() -> Vec<Sample> {
    let lines = FROZEN.lines().filter(|line| !line.starts_with('#'));
    lines
        .map(|line| {
            let mut fields = line.split(" | ");
            let mut next = || fields.next().expect(line).to_owned();
            let (name, verdict, hex) = (next(), next(), next());
            let byte = |at| u8::from_str_radix(&hex[at..at + 2], 16).unwrap();
            (name, verdict, (0..hex.len()).step_by(2).map(byte).collect())
        })
        .collect()
}

/// The ceilings the samples are read under, whatever the defaults become.
fn ceilings() -> Limits {
    Limits {
        max_payload_bytes: 4_096,
        max_context_exceptions: 4_096,
        max_frame_bytes: 8_192,
        ..Limits::default()
    }
}

/// Accepted bytes must also encode back to themselves.
fn verdict(name: &str, bytes: &[u8]) -> String {
    let limits = ceilings();
    let again = if name.starts_with("snapshot") {
        Board::restore(limits, bytes)
            .map(|board| board.snapshot())
            .map_err(|error| match error {
                RestoreError::Decode(error) => error,
                other => panic!("{name}: {other}"),
            })
    } else {
        Frame::decode(bytes, &limits).map(|frame| match frame {
            Frame::Delta(delta) => delta.frames(&limits).concat(),
            Frame::Beacon(beacon) => beacon.encode(),
            other => panic!("{name}: {other:?}"),
        })
    };
    match again {
        Ok(again) => {
            assert_eq!(again, bytes, "{name} has another spelling");
            "ok".to_owned()
        }
        // Frozen while Minerva worded these two.
        Err(DecodeError::Stamp) => "refused: stamp".to_owned(),
        Err(DecodeError::Context) => "refused: context".to_owned(),
        Err(error) => format!("refused: {error}"),
    }
}

/// Two stations at work, touching everything a frame can carry.
fn spoken() -> Vec<(String, Vec<u8>)> {
    let limits = ceilings();
    let mut samples = Vec::new();
    let mut say = |name: &str, frames: Vec<Vec<u8>>| {
        let many = frames.len() > 1;
        for (n, frame) in (1..).zip(frames) {
            let part = if many {
                format!(", part {n}")
            } else {
                String::new()
            };
            samples.push((format!("{name}{part}"), frame));
        }
    };
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let (astra, owner) = (address("astra"), address("owner"));
    let tell = |to: &mut Station, delta: &Delta| drop(to.absorb(NOW, delta).unwrap());

    say(
        "beacon of an empty board",
        vec![a.board().beacon().encode()],
    );
    say("snapshot of an empty board", vec![a.board().snapshot()]);

    let root = a.send(NOW, draft("owner", b"hello")).unwrap();
    say("delta sending", root.delta.frames(&limits));
    let silent = a.send(NOW + 1, draft("owner", b"")).unwrap();
    say("delta sending an empty body", silent.delta.frames(&limits));
    tell(&mut b, &root.delta);
    let answer = fora::Draft {
        reply: Some(b.board().query(&Query::all()).entries[0].reply()),
        ..draft("astra", b"\x00\xff")
    };
    let answer = b.send(NOW, answer).unwrap();
    say(
        "delta replying to another station",
        answer.delta.frames(&limits),
    );
    say("beacon with a floor", vec![b.board().beacon().encode()]);
    tell(&mut a, &answer.delta);
    // Root and parent differ here, as reader and mailbox do below: a swap must show.
    let nested = fora::Draft {
        reply: Some(Reply {
            thread: b.board().query(&Query::all()).entries[1].thread(),
            parent: answer.id,
        }),
        ..draft("owner", b"nested")
    };
    let nested = a.send(NOW + 1, nested).unwrap();
    say("delta replying to a reply", nested.delta.frames(&limits));

    let thread = b.board().query(&Query::all()).entries[0].thread();
    let subjects = [
        ("a message", Subject::Message(root.id)),
        ("a thread", Subject::Thread(thread)),
        ("a topic", Subject::Topic(topic("t"))),
    ];
    for (name, subject) in &subjects {
        let labelled = a.label(&astra, subject, &label("urgent")).unwrap();
        say(&format!("delta labelling {name}"), labelled.frames(&limits));
    }
    let unlabelled = a.unlabel(&astra, &subjects[2].1, &label("urgent")).unwrap();
    say("delta removing a label", unlabelled.frames(&limits));

    let later = a.send(NOW + 2, draft("owner", b"later")).unwrap();
    say("delta sending past a gap", later.delta.frames(&limits));
    let read = a.mark_read(&owner, &owner, [root.id, later.id]).unwrap();
    say("delta reading around a gap", read.frames(&limits));
    let reread = a.mark_all_read(&owner, &owner).unwrap();
    say("delta replacing a read mark", reread.frames(&limits));
    let elsewhere = a.mark_read(&astra, &owner, [nested.id]).unwrap();
    say("delta reading another's mailbox", elsewhere.frames(&limits));

    // `b` missed all of it, and then hears the end first.
    tell(&mut b, &later.delta);
    let gappy = b.board().beacon();
    say("beacon with a gap", vec![gappy.encode()]);
    let owed = a.board().owed(&gappy);
    say("delta repairing a gap", owed.frames(&limits));

    let retired = a.retire([root.id]).unwrap();
    say("delta retiring a labelled message", retired.frames(&limits));
    for body in 0..3u8 {
        let _ = a.send(NOW + 3, draft("owner", &[body; 40])).unwrap();
    }
    let tight = Limits {
        max_frame_bytes: 220,
        ..limits
    };
    say("delta split", a.board().owed(&gappy).frames(&tight));

    // Same dots, less alive: the survivors are named by print alone.
    let rest = a.board().owed(&b.board().beacon());
    tell(&mut b, &rest);
    let _ = a.retire([silent.id]).unwrap();
    let withheld = a.board().owed(&b.board().beacon());
    say(
        "delta withholding what the peer holds",
        withheld.frames(&limits),
    );
    tell(&mut b, &withheld);
    say("snapshot of a busy board", vec![b.board().snapshot()]);
    samples
}

/// A beacon with more gaps than a frame can list.
fn crowded() -> Vec<u8> {
    let limits = Limits {
        max_stations: 4,
        max_payload_bytes: 16,
        max_frame_bytes: 512,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    for n in 0..80 {
        let sent = a.send(NOW, draft("owner", b"")).unwrap();
        if n % 2 == 0 {
            let _ = b.absorb(NOW, &sent.delta).unwrap();
        }
    }
    b.board().beacon().encode()
}

/// A frame of the given kind around a raw body.
fn raw(kind: u8, body: &[&[u8]]) -> Vec<u8> {
    [b"fora\x01".as_slice(), &[kind], &body.concat()].concat()
}

/// A delta frame around raw spans, under a horizon past any stamp here.
fn told(spans: &[&[u8]]) -> Vec<u8> {
    let mut horizon = [0; 17];
    (horizon[0], horizon[8]) = (1, 1);
    raw(1, &[&horizon, &spans.concat()])
}

fn stamp(station: u8) -> [u8; 17] {
    let mut bytes = [0; 17];
    (bytes[0], bytes[16]) = (1, station);
    bytes
}

/// Written by hand: values no small board reaches, and each way to misspell a frame.
fn forged() -> Vec<(&'static str, Vec<u8>)> {
    const NAMES: &[u8] = b"\x01a\x01b\x01t";
    // One message at 1:3.
    let message = |stamp: &[u8], rest: &[u8]| told(&[&[1, 3, 0, 1, 0, 1], stamp, NAMES, rest]);
    // One claim at 1:1.
    let claim = |record: &[u8]| told(&[&[1, 1, 0, 1, 0], record]);
    let floor = |context: &[u8]| raw(2, &[&[0, context.len() as u8], context]);
    // Station 1 with one run from 3, and no floor.
    let run = |len: u16| {
        let mut row = [0; 5 + 16 + 16];
        (row[0], row[4], row[8], row[20], row[28]) = (1, 1, 1, 1, 3);
        row[35..].copy_from_slice(&len.to_be_bytes());
        row
    };
    let mut crowded_gap = floor(&run(1));
    let _ = crowded_gap.splice(6..7, [1, 0, 0, 0, 0, 0, 0, 0, 0]);
    vec![
        (
            "delta at both ceilings",
            told(&[
                &[0xff, 0xff, 0xff, 0xff, 0x0f, 1, 0xfe],
                &[0xff; 8],
                &[1, 0],
            ]),
        ),
        ("cut in the header", b"fora\x01".to_vec()),
        ("cut in a span", told(&[&[1, 1]])),
        ("cut in a body", message(&stamp(1), &[0, 2, b'x'])),
        ("another magic", b"pora\x01\x01".to_vec()),
        ("another version", b"fora\x02\x01".to_vec()),
        ("an unknown kind", raw(4, &[])),
        ("a snapshot sent as a frame", raw(3, &[&stamp(0)])),
        (
            "a body past the ceiling",
            message(&stamp(1), &[0, 0x81, 0x20]),
        ),
        (
            "a name in capitals",
            claim(&[&[1], &stamp(1)[..], b"\x01A"].concat()),
        ),
        ("a name that is not text", claim(b"\x02\x01\xff")),
        ("an empty name", claim(&[2, 0])),
        (
            "a name of 65 bytes",
            claim(&[&[2, 65], &[b'a'; 65][..]].concat()),
        ),
        ("a stamp of another version", raw(1, &[&[9; 17]])),
        ("a delta that says nothing", told(&[])),
        (
            "a horizon its message passes",
            raw(
                1,
                &[&stamp(0), &[1, 1, 0, 1, 0, 1], &stamp(1), NAMES, &[0, 0]],
            ),
        ),
        ("spans that touch", told(&[&[1, 1, 0, 0], &[1, 2, 0, 0]])),
        ("spans that descend", told(&[&[2, 1, 0, 0], &[1, 1, 0, 0]])),
        ("spans that overlap", told(&[&[1, 1, 3, 0], &[1, 2, 5, 0]])),
        (
            "spans of two that touch",
            told(&[&[1, 1, 1, 0], &[1, 3, 1, 0]]),
        ),
        (
            "spans that share one dot",
            told(&[&[1, 1, 1, 0], &[1, 2, 1, 0]]),
        ),
        ("a padded integer", told(&[&[0x81, 0x00, 1, 0, 0]])),
        (
            "an integer past 64 bits",
            told(&[&[1], &[0xff; 9], &[0x02, 0, 0]]),
        ),
        (
            "an integer that goes on",
            told(&[&[1], &[0xff; 9], &[0x81, 0, 0, 0]]),
        ),
        ("station zero", told(&[&[0, 1, 0, 0]])),
        (
            "a station past 32 bits",
            told(&[&[0x80, 0x80, 0x80, 0x80, 0x10, 1, 0, 0]]),
        ),
        ("counter zero", told(&[&[1, 0, 0, 0]])),
        (
            "a run past the last counter",
            told(&[&[1, 1], &[0xff; 9], &[0x01, 0]]),
        ),
        (
            "a claim past its span",
            told(&[&[1, 1, 0, 1, 1, 0], &[0; 8]]),
        ),
        (
            "two claims in a span of one",
            told(&[&[1, 1, 0, 2, 0, 0], &[0; 8], &[0, 0], &[0; 8]]),
        ),
        ("an unknown record", claim(&[9])),
        ("a stamp from another station", message(&stamp(2), &[0, 0])),
        (
            "a reply in a later thread",
            message(&stamp(1), &[1, 1, 4, 1, 1, 0]),
        ),
        (
            "a reply to a later message",
            message(&stamp(1), &[1, 1, 1, 1, 4, 0]),
        ),
        ("a reply to itself", message(&stamp(1), &[1, 1, 1, 1, 3, 0])),
        ("an unknown reply flag", message(&stamp(1), &[2, 0])),
        ("an unknown subject", claim(b"\x02\x01o\x01l\x03")),
        (
            "read runs that touch",
            claim(b"\x03\x01r\x01m\x02\x01\x01\x00\x01\x02\x00"),
        ),
        ("an unknown beacon flag", raw(2, &[&[2, 5, 1, 0, 0, 0, 0]])),
        ("a crowded beacon with a gap", crowded_gap),
        (
            "beacon rows that repeat",
            [floor(&[1, 0, 0, 0, 0]), vec![2; 9], vec![2; 9]].concat(),
        ),
        (
            "beacon rows that descend",
            [floor(&[1, 0, 0, 0, 0]), vec![2; 9], vec![1; 9]].concat(),
        ),
        (
            "a beacon row for station zero",
            [floor(&[1, 0, 0, 0, 0]), vec![0; 9]].concat(),
        ),
        ("a context of another version", floor(&[2, 0, 0, 0, 0])),
        ("a context with an empty run", floor(&run(0))),
        ("a context with bytes to spare", floor(&[1, 0, 0, 0, 0, 0])),
        ("a context past its ceiling", floor(&run(4_097))),
        ("snapshot that is a delta", told(&[&[1, 1, 0, 0]])),
        (
            "snapshot withholding a record",
            sealed(&raw(3, &[&stamp(0), &[1, 1, 0, 1, 0, 0], &[0; 8]])),
        ),
        (
            "snapshot labelling a retired message",
            sealed(&raw(
                3,
                &[&stamp(0), &[1, 1, 1, 1, 1, 2], b"\x01o\x01l", &[0, 1, 1]],
            )),
        ),
        (
            "snapshot with a horizon its message passes",
            sealed(&raw(
                3,
                &[&stamp(0), &[1, 1, 0, 1, 0, 1], &stamp(1), NAMES, &[0, 0]],
            )),
        ),
        ("snapshot shorter than a print", raw(3, &[&[0; 7]])),
        ("snapshot cut in its print", raw(3, &[&stamp(0), &[0; 7]])),
        ("snapshot without its print", raw(3, &[&stamp(0), &[0]])),
        ("snapshot without its end", printed(&raw(3, &[&stamp(1)]))),
        (
            // The span of station 93 has the bytes of the print of all before it. This is cut from
            // a longer snapshot, and says nothing of what 93 has minted.
            "snapshot cut where a span passes for a print",
            raw(
                3,
                &[
                    &stamp(0),
                    &[1, 1, 0xfc, 0xe5, 0x2c, 0],
                    &[93, 1, 0x91, 0xd2, 0xa3, 0xa2, 0x77, 0],
                ],
            ),
        ),
    ]
}

#[test]
fn frozen_bytes_read_as_they_did() {
    for (name, was, bytes) in frozen() {
        assert_eq!(verdict(&name, &bytes), was, "{name}");
    }
}

/// How a delta splits is the encoder's choice, so a better packer adds lines and keeps the old.
#[test]
fn everything_written_today_is_frozen() {
    let forged = forged()
        .into_iter()
        .map(|(name, bytes)| (name.to_owned(), bytes));
    let crowded = [("beacon too crowded for its gaps".to_owned(), crowded())];
    let frozen = frozen();
    let missing: String = spoken()
        .into_iter()
        .chain(crowded)
        .chain(forged)
        .map(|(name, bytes)| (name.clone(), verdict(&name, &bytes), bytes))
        .filter(|sample| !frozen.contains(sample))
        .map(|(name, verdict, bytes)| {
            let hex: String = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
            format!("\n{name} | {verdict} | {hex}")
        })
        .collect();
    assert!(missing.is_empty(), "not frozen:{missing}");
}

/// The bytes still mean what they meant, whatever today's encoder would write.
#[test]
fn frozen_frames_rebuild_the_frozen_board() {
    let limits = ceilings();
    let samples = frozen();
    let named = |prefix: &str| {
        let of = samples
            .iter()
            .filter(move |(name, ..)| name.starts_with(prefix));
        of.map(|(_, _, bytes)| bytes.clone()).collect::<Vec<_>>()
    };
    let busy = Board::restore(limits, &named("snapshot of a busy board")[0]).unwrap();
    let mut deltas = named("delta ");
    deltas.retain(|bytes| *bytes != named("delta at both ceilings")[0]);
    for _ in 0..2 {
        let mut board = station(9, limits);
        // A withheld claim names a record that must already be here, so repeat what was early.
        for bytes in deltas.iter().chain(&deltas) {
            let _ = board.absorb(NOW, &decode(bytes, &limits)).unwrap();
        }
        assert_eq!(shared(board.board()), shared(&busy));
        deltas.reverse();
    }

    let id = |text: &str| text.parse::<MessageId>().unwrap();
    let (astra, owner) = (address("astra"), address("owner"));
    let all = Query::all().limit(NonZeroUsize::MAX);
    let ids = ["2:1", "1:3", "1:7", "1:11", "1:12", "1:13"].map(id);
    assert_eq!(support::ids(&busy, &all), ids);
    let nested = busy.message(ids[1]).unwrap();
    let names = (
        nested.to.as_str(),
        nested.from.as_str(),
        nested.topic.as_str(),
    );
    assert_eq!(
        (names, &*nested.body),
        (("owner", "tester", "t"), &b"nested"[..])
    );
    let reply = nested.reply.unwrap();
    assert_eq!((reply.thread.root(), reply.parent), (id("1:1"), ids[0]));
    let thread = Subject::Thread(reply.thread);
    assert_eq!(
        busy.labels(&astra, &thread).collect::<Vec<_>>(),
        [&label("urgent")]
    );
    // Of five, the owner read two and astra one. Nobody read what waits for astra.
    let unread = [(&owner, &owner), (&astra, &owner), (&owner, &astra)];
    assert_eq!(
        unread.map(|(reader, mailbox)| busy.unread(reader, mailbox)),
        [3, 4, 1]
    );
}

/// A new refusal needs a sample here before it ships.
#[test]
fn every_refusal_has_a_sample() {
    let sources = [
        include_str!("../src/wire.rs"),
        include_str!("../src/board.rs"),
    ]
    .concat();
    // Not every use names a reason: the variant itself takes a type.
    let reasons: BTreeSet<_> = sources
        .split("NotCanonical(")
        .filter_map(|rest| rest.trim_start().strip_prefix('"')?.split('"').next())
        .collect();
    assert!(reasons.len() >= 20);
    let verdicts: BTreeSet<_> = frozen()
        .into_iter()
        .map(|(_, verdict, _)| verdict)
        .collect();
    for reason in reasons {
        let verdict = format!("refused: frame is not canonical: {reason}");
        assert!(
            verdicts.contains(&verdict),
            "no sample is refused for: {reason}"
        );
    }
    let limits = ceilings();
    let max = limits.max_frame_bytes;
    let long = Frame::decode(&vec![0; max + 1], &limits);
    let actual = max + 1;
    assert_eq!(long, Err(DecodeError::TooLarge { actual, max }));
    for other in [
        "frame is truncated",
        "not a fora frame",
        "unknown frame version 2",
        "unexpected frame kind 4",
        "name is empty",
        "name byte 0x41 at offset 0 is outside [a-z0-9._:-]",
        "name is 65 bytes, past 64",
        "stamp",
        "context",
        "causal context holds more than 4096 writes past its gaps",
    ] {
        assert!(verdicts.contains(&format!("refused: {other}")), "{other}");
    }
}
