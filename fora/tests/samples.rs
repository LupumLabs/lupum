//! The format as it is today: a sample of everything it can say and of everything a decoder refuses.
//!
//! `samples.txt` shows them to readers and to other implementations. It promises nothing about
//! tomorrow. A change to the format shows there as a diff, and if it was meant, say so in the changelog
//! and let `BLESS=1 cargo test --test samples` write the file again.

mod support;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::{env, fs};

use fora::{
    Board, BoardId, DecodeError, Delta, Frame, Glance, Journal, Limits, Query, Refusal, Reply,
    RestoreError, Station, Subject,
};
use support::*;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/samples.txt");

const HEAD: &str = "\
# The fora wire format. Written by tests/samples.rs, which says when and how to write it again.
# what it shows | what a decoder says | the bytes
# Read with at most 4096 bytes to a body and 8192 to a frame. Names that start with \"snapshot\" are
# read as snapshots, those with \"journal\" as journals over the snapshot of a busy board, the rest as
# peer frames. Accepted bytes must encode back to themselves, but for the cut last entry of a journal.
# One refusal has no sample here: a frame of 8193 bytes, whatever they are.
# No frame is refused for a long body: that ceiling holds when the frame is absorbed.
";

/// What the sample shows, what a decoder says, and the bytes.
type Sample = (String, String, Vec<u8>);

fn samples() -> Vec<Sample> {
    let crowded = ("beacon of more runs than it can list".to_owned(), crowded());
    let forged = forged()
        .into_iter()
        .map(|(name, bytes)| (name.to_owned(), bytes));
    spoken()
        .into_iter()
        .chain([crowded])
        .chain(forged)
        .map(|(name, bytes)| (name.clone(), verdict(&name, &bytes), bytes))
        .collect()
}

/// The ceilings the samples are read under, whatever the defaults become.
fn ceilings() -> Limits {
    Limits {
        max_payload_bytes: 4_096,
        max_frame_bytes: 8_192,
        ..Limits::default()
    }
}

/// Accepted bytes must also encode back to themselves, but for the torn end of a journal.
fn verdict(name: &str, bytes: &[u8]) -> String {
    let limits = ceilings();
    let again = if name.starts_with("snapshot") {
        Board::restore(BoardId::ZERO, bytes, &limits)
            .map(|board| board.snapshot())
            .map_err(|error| match error {
                RestoreError::Decode(error) => error,
                other => panic!("{name}: {other}"),
            })
    } else if name.starts_with("journal") {
        Journal::read(bytes).map(|journal| {
            let entry = |frame| entry(&decode(frame, &limits));
            journal.into_iter().flat_map(entry).collect()
        })
    } else {
        Frame::decode(BoardId::ZERO, bytes, &limits).map(|frame| match frame {
            Frame::Delta(delta) => delta.frames(&limits).concat(),
            Frame::Beacon(beacon) => beacon.encode(),
            other => panic!("{name}: {other:?}"),
        })
    };
    match again {
        Ok(again) if name.starts_with("journal") && again.len() < bytes.len() => {
            assert!(bytes.starts_with(&again), "{name} has another spelling");
            format!("ok up to byte {}", again.len())
        }
        Ok(again) => {
            assert_eq!(again, bytes, "{name} has another spelling");
            "ok".to_owned()
        }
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
        vec![saved(&mut a).beacon().encode()],
    );
    say("snapshot of an empty board", vec![a.board().snapshot()]);

    let root = post(&mut a, NOW, draft("owner", b"hello"));
    say("delta sending", root.delta.frames(&limits));
    let silent = post(&mut a, NOW + 1, draft("owner", b""));
    say("delta sending an empty body", silent.delta.frames(&limits));
    tell(&mut b, &root.delta);
    let answer = fora::Draft {
        reply: Some(b.board().query(Query::all()).next().unwrap().reply()),
        ..draft("astra", b"\x00\xff")
    };
    let answer = post(&mut b, NOW, answer);
    say(
        "delta replying to another station",
        answer.delta.frames(&limits),
    );
    say(
        "beacon of a small board",
        vec![saved(&mut b).beacon().encode()],
    );
    tell(&mut a, &answer.delta);
    // Root and parent differ here, as reader and mailbox do below: a swap must show.
    let nested = fora::Draft {
        reply: Some(Reply {
            thread: b.board().query(Query::all()).nth(1).unwrap().thread(),
            parent: answer.id,
        }),
        ..draft("owner", b"nested")
    };
    let nested = post(&mut a, NOW + 1, nested);
    say("delta replying to a reply", nested.delta.frames(&limits));

    let thread = b.board().query(Query::all()).next().unwrap().thread();
    let subjects = [
        ("a message", Subject::Message(root.id)),
        ("a thread", Subject::Thread(thread)),
        ("a topic", Subject::Topic(topic("t"))),
    ];
    for (name, subject) in &subjects {
        let labelled = news_of(&mut a, |a| a.label(&astra, subject, &label("urgent")));
        say(&format!("delta labelling {name}"), labelled.frames(&limits));
    }
    let unlabelled = news_of(&mut a, |a| {
        a.unlabel(&astra, &subjects[2].1, &label("urgent"))
    });
    say("delta removing a label", unlabelled.frames(&limits));

    let later = post(&mut a, NOW + 2, draft("owner", b"later"));
    say("delta sending past a gap", later.delta.frames(&limits));
    let read = news_of(&mut a, |a| a.mark_read(&owner, &owner, [root.id, later.id]));
    say("delta reading around a gap", read.frames(&limits));
    let reread = news_of(&mut a, |a| a.mark_all_read(&owner, &owner));
    say("delta replacing a read mark", reread.frames(&limits));
    let elsewhere = news_of(&mut a, |a| a.mark_read(&astra, &owner, [nested.id]));
    say("delta reading another's mailbox", elsewhere.frames(&limits));

    // `b` missed all of it, and then hears the end first.
    tell(&mut b, &later.delta);
    let gappy = saved(&mut b).beacon();
    say("beacon with a gap", vec![gappy.encode()]);
    let owed = saved(&mut a).owed(&gappy).unwrap();
    say("delta repairing a gap", owed.frames(&limits));

    let retired = news_of(&mut a, |a| a.retire([root.id]));
    say("delta retiring a labelled message", retired.frames(&limits));
    for body in 0..3u8 {
        let _ = a.send(NOW + 3, draft("owner", &[body; 40])).unwrap();
    }
    let tight = Limits {
        max_frame_bytes: 220,
        ..limits
    };
    say(
        "delta split",
        saved(&mut a).owed(&gappy).unwrap().frames(&tight),
    );

    // Each retires another message of one row, so what else lives there is named by print alone.
    let spare = [(); 2].map(|()| a.send(NOW + 3, draft("owner", b"spare")).unwrap());
    let rest = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    tell(&mut b, &rest);
    b.retire([spare[0].id]).unwrap();
    a.retire([silent.id, spare[1].id]).unwrap();
    let withheld = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    say(
        "delta withholding what the peer holds",
        withheld.frames(&limits),
    );
    tell(&mut b, &withheld);
    say("snapshot of a busy board", vec![b.board().snapshot()]);

    // Then `b` writes no snapshot, and journals all it does and hears.
    let mut journal = Vec::new();
    let mut note = |b: &mut Station| {
        let entry = due(b);
        journal.extend(entry.bytes());
        let _ = entry.done();
    };
    let _ = save(&mut b);
    let after = draft("owner", b"after the snapshot");
    let _ = b.send(NOW + 4, after).unwrap();
    note(&mut b);
    let brief = b.send(NOW + 5, draft("owner", b"brief")).unwrap();
    note(&mut b);
    b.mark_read(&astra, &owner, [brief.id, later.id]).unwrap();
    note(&mut b);
    b.retire([nested.id, brief.id]).unwrap();
    note(&mut b);
    b.unlabel(&astra, &subjects[1].1, &label("urgent")).unwrap();
    note(&mut b);
    b.label(&owner, &subjects[2].1, &label("later")).unwrap();
    note(&mut b);
    let heard = post(&mut a, NOW + 6, draft("owner", b"heard"));
    tell(&mut b, &heard.delta);
    note(&mut b);
    let torn = journal[..journal.len() - 1].to_vec();
    let mut damaged = journal.clone();
    damaged[24] ^= 1;
    say("journal over the busy board", vec![journal]);
    say("journal cut in its last entry", vec![torn]);
    say("journal damaged in its first entry", vec![damaged]);
    samples
}

/// A beacon that lists the runs of some rows and has only room to print those of others.
fn crowded() -> Vec<u8> {
    let limits = Limits {
        max_stations: 4,
        max_payload_bytes: 16,
        max_frame_bytes: 512,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    for n in 0..400 {
        let sent = post(&mut a, NOW, draft("owner", b""));
        if n % 2 == 0 {
            let _ = b.absorb(NOW, &sent.delta).unwrap();
        }
    }
    saved(&mut b).beacon().encode()
}

/// A delta frame around raw spans, under a horizon past any stamp here.
fn told(spans: &[&[u8]]) -> Vec<u8> {
    let mut horizon = [0; 17];
    (horizon[0], horizon[8]) = (1, 1);
    raw(5, &[&horizon, &spans.concat()])
}

fn stamp(station: u8) -> [u8; 17] {
    let mut bytes = [0; 17];
    (bytes[0], bytes[16]) = (1, station);
    bytes
}

/// The start of a longer snapshot, cut after spans whose bytes are also the print of all before them.
fn mistakable() -> Vec<u8> {
    let cut = |extent| printed(&raw(6, &[&stamp(0), &[1, 1], &var(extent), &[0]]));
    let reads_on = |bytes: &Vec<u8>| {
        Frame::decode(BoardId::ZERO, &told(&[&bytes[22 + 17..]]), &ceilings()).is_ok()
    };
    // A decoder that takes none must fail here, not hang.
    let found = (0..10_000).map(cut).find(reads_on);
    found.expect("a print with the bytes of a span")
}

/// Written by hand: values no small board reaches, and each way to misspell a frame.
fn forged() -> Vec<(&'static str, Vec<u8>)> {
    const NAMES: &[u8] = b"\x01a\x01b\x01t";
    // One message at 1:3 with kind 0.
    let message =
        |stamp: &[u8], rest: &[u8]| told(&[&[1, 3, 0, 1, 0, 1], stamp, NAMES, &[0], rest]);
    // One claim at 1:1.
    let claim = |record: &[u8]| told(&[&[1, 1, 0, 1, 0], record]);
    // A beacon of these runs, each a station, a counter and how far it reaches, and these rows.
    let beacon = |runs: &[[u8; 3]], rows: &[[u8; 11]]| {
        let total_runs = if rows.is_empty() {
            0
        } else {
            runs.len().max(1) as u64
        };
        let total_live: u64 = rows.iter().map(|r| u64::from(r[2] >> 1)).sum();
        let count = [runs.len() as u8];
        raw(
            7,
            &[
                &var(total_runs),
                &var(total_live),
                &[0; 16],
                &count,
                runs.as_flattened(),
                rows.as_flattened(),
            ],
        )
    };
    // At this dot: 3 for one live record and runs that are listed, 0 for none and runs that are not.
    let row = |station, counter, held| [station, counter, held, 0, 0, 0, 0, 0, 0, 0, 7];
    let mut later = stamp(1);
    later[8] = 1;
    vec![
        (
            "delta at both ceilings",
            told(&[
                &[0xff, 0xff, 0xff, 0xff, 0x0f, 1, 0xfe],
                &[0xff; 8],
                &[1, 0],
            ]),
        ),
        ("cut in the header", raw(5, &[])[..5].to_vec()),
        ("cut in a span", told(&[&[1, 1]])),
        ("cut in a body", message(&stamp(1), &[0, 2, b'x'])),
        ("another magic", [b"p", &raw(5, &[])[1..]].concat()),
        ("another version", b"fora\x63\x05".to_vec()),
        ("an unknown kind", raw(9, &[])),
        // With the kind of a beacon of today, it would be one of two rows.
        (
            "a beacon of 0.1.0",
            raw(
                2,
                &[&[0, 21, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0], &[22, 1, 0], &[0; 8]],
            ),
        ),
        ("a snapshot sent as a frame", raw(6, &[&stamp(0)])),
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
        ("a stamp of another version", raw(5, &[&[9; 17]])),
        ("a delta that says nothing", told(&[])),
        (
            "a horizon its message passes",
            raw(
                5,
                &[&stamp(0), &[1, 1, 0, 1, 0, 1], &stamp(1), NAMES, &[0, 0, 0]],
            ),
        ),
        (
            "a horizon the first of its messages passes",
            raw(
                5,
                &[
                    &[&stamp(1)[..], &[1, 1, 1, 2]].concat(),
                    &[&[0, 1], &later[..], NAMES, &[0, 0, 0]].concat(),
                    &[&[0, 1], &stamp(1)[..], NAMES, &[0, 0, 0]].concat(),
                ],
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
        (
            "a claim in the next span",
            told(&[&[1, 1, 0, 1, 2, 0], &[0; 8], &[1, 3, 0, 0]]),
        ),
        (
            "two claims at the last counter",
            told(&[&[1], &[0xff; 9], &[1, 0, 2], &[0; 20]]),
        ),
        ("an unknown record", claim(&[9])),
        (
            "a read mark of 0.1.0",
            claim(b"\x03\x01r\x01m\x01\x01\x01\x00"),
        ),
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
        (
            "a message kind past 16 bits",
            told(&[
                &[1, 3, 0, 1, 0, 1],
                &stamp(1),
                NAMES,
                &[0x80, 0x80, 0x04, 0, 0],
            ]),
        ),
        ("an unknown subject", claim(b"\x02\x01o\x01l\x03")),
        (
            "read runs that touch",
            claim(b"\x04\x01r\x01m\x02\x01\x01\x00\x01\x02\x00"),
        ),
        (
            "a read mark that names nothing",
            claim(b"\x04\x01r\x01m\x00"),
        ),
        (
            "a beacon at the ceilings",
            raw(
                7,
                &[
                    &[1],
                    &var(u64::MAX >> 1),
                    &[0; 16],
                    &[1, 0xff, 0xff, 0xff, 0xff, 0x0f, 1, 0xfe],
                    &[&[0xff; 8][..], &[1], &row(1, 1, 0)].concat(),
                    &[&[0xff, 0xff, 0xff, 0xff, 0x0f, 1], &[0xff; 9][..], &[1; 9]].concat(),
                ],
            ),
        ),
        (
            "a beacon run across two rows that list it",
            beacon(&[[1, 1, 5]], &[row(1, 1, 3), row(1, 4, 3)]),
        ),
        (
            "beacon runs that touch",
            beacon(&[[1, 1, 0], [1, 2, 0]], &[row(1, 1, 3)]),
        ),
        (
            "beacon runs that descend",
            beacon(&[[2, 1, 0], [1, 1, 0]], &[row(1, 1, 3)]),
        ),
        (
            "beacon rows that repeat",
            beacon(&[], &[row(2, 1, 0), row(2, 1, 0)]),
        ),
        (
            "beacon rows that descend",
            beacon(&[], &[row(1, 2, 0), row(1, 1, 0)]),
        ),
        (
            "beacon rows of stations that descend",
            beacon(&[], &[row(2, 1, 0), row(1, 1, 0)]),
        ),
        (
            "a beacon row for station zero",
            beacon(&[], &[row(0, 1, 0)]),
        ),
        ("a beacon row at counter zero", beacon(&[], &[row(1, 0, 0)])),
        (
            "cut in a beacon row",
            raw(7, &[&[1, 0], &[0; 16], &[0], &row(1, 1, 0)[..10]]),
        ),
        (
            "a beacon summary that disagrees with its rows",
            raw(7, &[&[1, 0], &[0; 16], &[0]]),
        ),
        ("a beacon run without a row", beacon(&[[1, 1, 0]], &[])),
        (
            "a beacon run before the first row",
            beacon(&[[1, 1, 0]], &[row(1, 2, 3)]),
        ),
        (
            "a beacon run in a row that prints it",
            beacon(&[[1, 1, 0]], &[row(1, 1, 0)]),
        ),
        (
            "a beacon run that reaches into a row that prints it",
            beacon(&[[1, 1, 5]], &[row(1, 1, 3), row(1, 6, 0)]),
        ),
        (
            "a beacon run that starts in a row that prints it",
            beacon(&[[1, 1, 5]], &[row(1, 1, 0), row(1, 4, 3)]),
        ),
        (
            "a beacon run across a row that prints it",
            beacon(&[[1, 1, 5]], &[row(1, 1, 3), row(1, 3, 0), row(1, 5, 3)]),
        ),
        ("snapshot that is a delta", told(&[&[1, 1, 0, 0]])),
        (
            "snapshot withholding a record",
            sealed(&raw(6, &[&stamp(0), &[1, 1, 0, 1, 0, 0], &[0; 8]])),
        ),
        (
            "snapshot labelling a retired message",
            sealed(&raw(
                6,
                &[&stamp(0), &[1, 1, 1, 1, 1, 2], b"\x01o\x01l", &[0, 1, 1]],
            )),
        ),
        (
            "snapshot with a horizon its message passes",
            sealed(&raw(
                6,
                &[&stamp(0), &[1, 1, 0, 1, 0, 1], &stamp(1), NAMES, &[0, 0, 0]],
            )),
        ),
        (
            "snapshot shorter than a print",
            b"fora\x01\x06\x00\x00\x00\x00\x00\x00\x00".to_vec(),
        ),
        ("snapshot cut in its print", raw(6, &[&stamp(0), &[0; 7]])),
        ("snapshot without its print", raw(6, &[&stamp(0), &[0]])),
        ("snapshot without its end", printed(&raw(6, &[&stamp(1)]))),
        (
            "snapshot that ends in a one",
            printed(&raw(6, &[&stamp(0), &[1]])),
        ),
        ("snapshot cut where a span passes for a print", mistakable()),
        (
            "frame for another board",
            [b"fora\x01\x05", &[1; 16][..], &stamp(0), &[1, 1, 0, 0]].concat(),
        ),
    ]
}

#[test]
fn the_samples_show_the_format_of_today() {
    let mut today = HEAD.to_owned();
    for (name, verdict, bytes) in samples() {
        let _ = write!(today, "{name} | {verdict} | ");
        for byte in bytes {
            let _ = write!(today, "{byte:02x}");
        }
        today.push('\n');
    }
    if env::var_os("BLESS").is_some_and(|bless| bless == "1") {
        fs::write(FILE, &today).unwrap();
    }
    let shown = fs::read_to_string(FILE).unwrap();
    let stale = |(line, today): &(&str, &str)| line != today;
    let changed = shown.lines().zip(today.lines()).find(stale);
    assert!(changed.is_none(), "not what is shown: {changed:#?}");
    assert_eq!(shown.lines().count(), today.lines().count());
}

/// A glance refuses the same bytes for the same reason, in a snapshot and in a journal. Only a label
/// on a retired message passes, which takes a board to notice.
#[test]
fn a_glance_reads_exactly_what_a_station_can() {
    let limits = ceilings();
    let empty = station(9, limits).board().snapshot();
    let undecoded = |error| match error {
        RestoreError::Decode(DecodeError::NotCanonical("snapshot labels a retired message")) => {
            None
        }
        RestoreError::Decode(error) => Some(error),
        _ => None,
    };
    for (name, _, bytes) in samples() {
        // What a frame says, a snapshot can say too.
        let spans = bytes.get(22..).unwrap_or_default();
        for snapshot in [&bytes, &sealed(&raw(6, &[spans]))] {
            let error = Board::restore(BoardId::ZERO, snapshot, &limits)
                .err()
                .and_then(undecoded);
            let glance = Glance::new(BoardId::ZERO, snapshot, &Journal::default());
            assert_eq!(glance.err(), error, "{name}");
        }
        let journal = framed(&bytes);
        let journal = Journal::read(&journal).unwrap();
        let station = Station::recover(
            BoardId::ZERO,
            9.try_into().unwrap(),
            &empty,
            &journal,
            &limits,
        );
        let glance = Glance::new(BoardId::ZERO, &empty, &journal);
        assert_eq!(glance.err(), station.err().and_then(undecoded), "{name}");
    }
}

/// What the busy board and its journals hold, for a station and for a passer-by.
#[test]
fn the_journals_replay_over_the_busy_board() {
    let samples = samples();
    let bytes = |name: &str| &samples.iter().find(|sample| sample.0 == name).unwrap().2[..];
    let snapshot = bytes("snapshot of a busy board");
    let (astra, owner) = (address("astra"), address("owner"));
    // Both journals retire 1:3 and label a topic.
    for (journal, held, newest) in [
        (&[][..], "1:3 1:7 1:11 1:12 1:13", &[2; 5][..]),
        (
            bytes("journal cut in its last entry"),
            "1:7 1:11 1:12 1:13 2:2",
            b"after",
        ),
        (
            bytes("journal over the busy board"),
            "1:7 1:11 1:12 1:13 2:2 1:16",
            b"heard",
        ),
    ] {
        let back = replay(2.try_into().unwrap(), ceilings(), snapshot, &[journal]).unwrap();
        let glance =
            Glance::new(BoardId::ZERO, snapshot, &Journal::read(journal).unwrap()).unwrap();
        let held: Vec<_> = held.split(' ').map(|id| id.parse().unwrap()).collect();
        assert_eq!(ids(back.board(), Query::mailbox(&owner)), held);
        for reader in [&astra, &owner] {
            let unread = back.board().unread_count(reader, &owner);
            assert_eq!(glance.unread(reader, &owner).len(), unread);
        }
        // Astra has read one of them.
        assert_eq!(back.board().unread_count(&astra, &owner), held.len() - 1);
        let on = Subject::Topic(topic("t"));
        let mut labels = back.board().labels(&owner, &on);
        assert_eq!(
            labels.any(|name| *name == label("later")),
            !journal.is_empty()
        );
        let unread = glance.unread(&astra, &owner);
        assert!(unread[0].body.starts_with(newest));
    }
}

/// Whoever lacks what it names learns nothing of it, and whoever holds a twin finds out.
#[test]
fn a_sample_withholds_what_it_names() {
    let (_, _, bytes) = samples()
        .into_iter()
        .find(|sample| sample.0 == "delta withholding what the peer holds")
        .unwrap();
    let (limits, withheld) = (ceilings(), decode(&bytes, &ceilings()));
    let mut twin = station(1, limits);
    let sent = [(); 12].map(|()| post(&mut twin, NOW, draft("owner", b"twin")));
    let (named, mut stranger) = (sent[11].id.dot(), station(9, limits));
    let _ = stranger.absorb(NOW, &withheld).unwrap();
    assert!(!stranger.board().seen().contains(named));
    let _ = stranger.absorb(NOW, &sent[11].delta).unwrap();
    let clash = Err(Refusal::Conflict(named));
    assert_eq!(stranger.absorb(NOW, &withheld), clash);
}

/// A new refusal needs a sample here before it ships.
#[test]
fn every_refusal_has_a_sample() {
    let sources = [
        include_str!("../src/beacon.rs"),
        include_str!("../src/wire.rs"),
        include_str!("../src/board.rs"),
    ]
    .concat();
    // Not every use names a reason: the variant itself takes a type.
    let reasons: BTreeSet<_> = sources
        .split("NotCanonical(")
        .filter_map(|rest| rest.trim_start().strip_prefix('"')?.split('"').next())
        .collect();
    assert!(reasons.len() >= 19);
    let verdicts: BTreeSet<_> = samples()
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
    let long = Frame::decode(BoardId::ZERO, &vec![0; max + 1], &limits);
    let actual = max + 1;
    assert_eq!(long, Err(DecodeError::TooLarge { actual, max }));
    for other in [
        "frame is truncated",
        "not a fora frame",
        "unknown frame version 99",
        "unexpected frame kind 9",
        "name is empty",
        "name byte 0x41 at offset 0 is outside [a-z0-9._:-]",
        "name is 65 bytes, past 64",
        "stamp is malformed",
        "snapshot is damaged",
        "journal is damaged at byte 0",
        "frame belongs to board 01010101010101010101010101010101, expected 00000000000000000000000000000000",
    ] {
        assert!(verdicts.contains(&format!("refused: {other}")), "{other}");
    }
}
