//! Whole refusal: what was refused might as well never have been tried.

mod support;

use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use fora::{
    Delta, Kairos, Label, Limit, Limits, MessageId, Query, Refusal, Reply, Sent, Station, Subject,
    ThreadId, Unread,
};
use proptest::prelude::*;
use support::*;

const TIGHT: Limits = Limits {
    max_stations: 3,
    max_context_exceptions: 2,
    max_boxes: 2,
    max_messages_per_box: 2,
    max_total_messages: 3,
    max_payload_bytes: 4,
    max_labels_per_message: 1,
    max_total_labels: 2,
    max_read_marks: 1,
    max_read_runs: 3,
    // The least that these allow.
    max_frame_bytes: 326,
    max_lead: 10,
};

/// Lets a read mark outgrow the frame.
const SPARSE: Limits = Limits {
    max_context_exceptions: 9,
    max_read_runs: 99,
    ..TIGHT
};

/// A frame no station would send so early: these runs were seen and removed.
fn over(horizon: Kairos, spans: &[(u32, u64, u64)]) -> Delta {
    let mut body = horizon.to_bytes().to_vec();
    for &(station, first, last) in spans {
        body.extend(
            [station.into(), first, last - first, 0]
                .into_iter()
                .flat_map(var),
        );
    }
    decode(&raw(1, &[&body]), &Limits::default())
}

fn dawn() -> Kairos {
    Kairos::new(0, 0, 0, 0u16)
}

fn gone(spans: &[(u32, u64, u64)]) -> Delta {
    over(dawn(), spans)
}

/// The first writes of station `from`.
fn letters(from: u32, to: &[&str]) -> Vec<Delta> {
    let mut from = station(from, Limits::default());
    let sent = to.iter().map(|to| from.send(NOW, draft(to, b"hi")));
    sent.map(|sent| sent.unwrap().delta).collect()
}

fn letter(from: u32, to: &str) -> Delta {
    letters(from, &[to]).remove(0)
}

fn join(parts: impl IntoIterator<Item = Delta>) -> Delta {
    Delta::join(parts).unwrap()
}

/// Station `id`, holding its own writes and those of others.
fn holding(id: u32, limits: Limits, deltas: &[Delta]) -> Station {
    let empty = station(id, limits);
    let frames = deltas.iter().flat_map(|d| d.frames(&Limits::default()));
    Station::recover(empty.id(), limits, &empty.board().snapshot(), frames).unwrap()
}

fn one(deltas: &[Delta]) -> Station {
    holding(1, TIGHT, deltas)
}

fn own(to: &[&str]) -> Station {
    one(&letters(1, to))
}

/// What a peer with room writes, once it holds `news`.
fn wrote(news: &[Delta], write: impl Fn(&mut Station) -> Vec<Result<Delta, Refusal>>) -> Delta {
    let written = write(&mut holding(2, Limits::default(), news));
    join(written.into_iter().map(Result::unwrap))
}

/// More runs than a frame has room for, each as long as one can be.
fn scattered() -> [Delta; 2] {
    let far = |n: u64| (u32::MAX, u64::MAX - 2 * n, u64::MAX - 2 * n);
    let runs: Vec<_> = (0..9).rev().map(far).collect();
    [letter(1, &"m".repeat(64)), gone(&runs)]
}

/// It has written nothing, and has no room for a station more.
fn crowded() -> Station {
    one(&[letter(2, "inbox"), letter(3, "inbox"), letter(4, "owner")])
}

/// Its journal lost writes 1 and 3.
fn gapped() -> Station {
    one(&[gone(&[(1, 2, 2), (1, 4, 4)]), letter(2, "inbox")])
}

/// It has made every write it can.
fn spent() -> Station {
    one(&[gone(&[(1, 1, u64::MAX)]), letter(2, "inbox")])
}

fn copy(station: &Station) -> Station {
    let board = station.board();
    Station::restore(station.id(), *board.limits(), &board.snapshot()).unwrap()
}

fn id(station: u32, counter: u64) -> MessageId {
    format!("{station}:{counter}").parse().unwrap()
}

/// Makes all the room there is, then sends.
fn write_next(station: &mut Station) -> Result<Sent, Refusal> {
    // Fills the gap in its own writes, where it has one.
    let _ = station.absorb(NOW, &gone(&[(station.id().get(), 1, 1)]));
    let live = ids(station.board(), &Query::all().limit(NonZeroUsize::MAX));
    let _ = station.retire(live).unwrap();
    station.send(NOW, draft("inbox", b"next"))
}

/// Holds one refusal to be whole. Its twin is never asked, and both must then go on alike.
/// `for_good`: nothing under these limits lets the station send again.
#[track_caller]
fn refuses<T: std::fmt::Debug + PartialEq>(
    refusal: Refusal,
    mut station: Station,
    for_good: bool,
    act: impl Fn(&mut Station) -> Result<T, Refusal>,
) {
    let mut twin = copy(&station);
    assert_eq!(act(&mut station), Err(refusal));
    assert_eq!(station, twin, "{refusal}");
    let next = write_next(&mut station);
    assert_eq!(next, write_next(&mut twin), "{refusal}");
    assert_eq!(station.board().snapshot(), twin.board().snapshot());
    assert_eq!(next.err(), for_good.then_some(refusal));
}

/// Every ceiling and every fault of a peer. One part of each delta is at fault, and the others are
/// good.
#[test]
fn news_is_refused_whole_and_only_the_atom_at_fault_is_refused_alone() {
    let first = letter(1, "inbox");
    let (owner, inbox) = (address("owner"), address("inbox"));
    let say = |two: &mut Station, now, body| two.send(now, draft("inbox", body)).map(|s| s.delta);
    let labels = |on: &[(Subject, &str)]| {
        wrote(std::slice::from_ref(&first), |two| {
            let put = |(on, name): &(Subject, &str)| two.label(&owner, on, &label(name));
            on.iter().map(put).collect()
        })
    };
    let read = |news: &[Delta], to: &str, readers: &[&str]| {
        wrote(news, |two| {
            let mut written = vec![say(two, NOW, b"hi")];
            let marks = readers
                .iter()
                .map(|by| two.mark_all_read(&address(by), &address(to)));
            written.extend(marks);
            written
        })
    };
    let (message, on) = (Subject::Message(id(1, 1)), |raw| Subject::Topic(topic(raw)));
    let (long, scattered) = ("m".repeat(64), scattered());
    let striped = [first.clone(), gone(&[(3, 1, 1), (3, 3, 3), (3, 5, 5)])];
    let ahead = Refusal::Ahead {
        physical: NOW + 11,
        now: NOW,
        max_lead: 10,
    };
    let mine = || own(&["inbox"]);
    for (refusal, station, delta) in [
        (
            full(Limit::Stations, 3),
            one(&[first.clone(), gone(&[(2, 1, 1), (3, 1, 1)])]),
            join([
                letters(3, &["owner", "owner"]).remove(1),
                letter(4, "owner"),
            ]),
        ),
        (
            full(Limit::ContextExceptions, 2),
            mine(),
            join([letter(2, "inbox"), gone(&[(2, 3, 3), (2, 5, 5), (2, 7, 7)])]),
        ),
        (
            full(Limit::Boxes, 2),
            mine(),
            join(letters(2, &["owner", "third"])),
        ),
        // What it retires must come back.
        (
            full(Limit::MessagesPerBox, 2),
            own(&["inbox", "owner"]),
            join([gone(&[(1, 2, 2)]), join(letters(2, &["inbox", "inbox"]))]),
        ),
        (
            full(Limit::TotalMessages, 3),
            own(&["inbox", "owner"]),
            join(letters(2, &["inbox", "owner"])),
        ),
        (
            full(Limit::PayloadBytes, 4),
            mine(),
            wrote(&[], |two| {
                vec![say(two, NOW, b"hi"), say(two, NOW, b"plump")]
            }),
        ),
        (
            full(Limit::LabelsPerMessage, 1),
            mine(),
            labels(&[(message.clone(), Label::PIN), (message, Label::MUTE)]),
        ),
        (
            full(Limit::TotalLabels, 2),
            mine(),
            labels(&[
                (on("a"), Label::PIN),
                (on("b"), Label::PIN),
                (on("c"), Label::PIN),
            ]),
        ),
        (
            full(Limit::ReadMarks, 1),
            mine(),
            read(&striped[..1], "inbox", &["astra", "owner"]),
        ),
        (
            full(Limit::ReadRuns, 3),
            mine(),
            read(&striped, "inbox", &["owner"]),
        ),
        (
            full(Limit::FrameBytes, 326),
            holding(1, SPARSE, &scattered[..1]),
            read(&scattered, &long, &["r".repeat(64).as_str()]),
        ),
        (
            Refusal::Conflict(id(3, 1).dot()),
            one(&[letter(3, "inbox")]),
            join([letter(2, "inbox"), letter(3, "owner")]),
        ),
        (
            Refusal::Unminted(id(1, 9).dot()),
            mine(),
            join([letter(2, "inbox"), gone(&[(1, 1, 9)])]),
        ),
        (
            ahead,
            mine(),
            wrote(&[], |two| {
                vec![say(two, NOW, b"hi"), say(two, NOW + 11, b"soon")]
            }),
        ),
    ] {
        let mut parted = copy(&station);
        let alone = delta
            .atoms()
            .filter_map(|atom| parted.absorb(NOW, &atom).err());
        assert_eq!(alone.collect::<Vec<_>>(), [refusal]);
        refuses(refusal, station, false, |it| it.absorb(NOW, &delta));
    }
    // Marking what is not in the mailbox, whether here or nowhere.
    for stray in [id(2, 9), id(1, 2)] {
        refuses(
            Refusal::Unknown(stray),
            own(&["inbox", "owner"]),
            false,
            |it| it.mark_read(&owner, &inbox, [id(1, 1), stray]),
        );
    }
}

/// What a station's own writes can meet besides: news takes the same way in, and was tried above.
#[test]
fn a_station_goes_on_as_if_never_asked() {
    let (owner, mute) = (address("owner"), label(Label::MUTE));
    let mail = || draft("inbox", b"hi");
    let answer = |parent, root| {
        reply(
            Reply {
                thread: ThreadId::new(root),
                parent,
            },
            b"re",
        )
    };
    let mine = || own(&["inbox"]);
    let late = one(&[over(
        Kairos::new(u64::MAX - 1, u16::MAX, 2, 0u16),
        &[(2, 1, 1)],
    )]);
    let (stations, gaps) = (full(Limit::Stations, 3), full(Limit::ContextExceptions, 2));
    for (refusal, station, for_good, now, draft) in [
        (
            full(Limit::PayloadBytes, 4),
            mine(),
            false,
            NOW,
            draft("inbox", b"plump"),
        ),
        (full(Limit::Boxes, 2), own(&["a", "b"]), false, NOW, mail()),
        (
            full(Limit::MessagesPerBox, 2),
            own(&["inbox", "inbox"]),
            false,
            NOW,
            mail(),
        ),
        (
            full(Limit::TotalMessages, 3),
            own(&["owner", "owner", "inbox"]),
            false,
            NOW,
            mail(),
        ),
        (stations, crowded(), true, NOW, mail()),
        (gaps, gapped(), false, NOW, mail()),
        (
            Refusal::Unknown(id(2, 9)),
            mine(),
            false,
            NOW,
            answer(id(2, 9), id(1, 1)),
        ),
        // The parent is retired, and the thread is one this station has yet to open.
        (
            Refusal::Unknown(id(1, 9)),
            one(&[gone(&[(2, 1, 1)])]),
            false,
            NOW,
            answer(id(2, 1), id(1, 9)),
        ),
        (
            Refusal::ThreadMismatch(id(1, 2)),
            own(&["inbox", "owner"]),
            false,
            NOW,
            answer(id(1, 2), id(1, 1)),
        ),
        (Refusal::Exhausted, mine(), false, u64::MAX, mail()),
        (Refusal::Exhausted, late, true, 0, mail()),
        (Refusal::Exhausted, spent(), true, NOW, mail()),
    ] {
        refuses(refusal, station, for_good, |it| it.send(now, draft.clone()));
    }
    refuses(Refusal::Unknown(id(2, 1)), mine(), false, |it| {
        it.retire([id(1, 1), id(2, 1)])
    });
    let [a, b] = ["a", "b"].map(|raw| Subject::Topic(topic(raw)));
    let pinned = |on: &[&Subject]| {
        let mut one = mine();
        for subject in on {
            let _ = one.label(&owner, subject, &label(Label::PIN)).unwrap();
        }
        one
    };
    // Its identity is a label's.
    refuses(Refusal::Unknown(id(1, 2)), pinned(&[&a]), false, |it| {
        it.retire([id(1, 1), id(1, 2)])
    });
    let (message, thread) = (
        Subject::Message(id(1, 1)),
        Subject::Thread(ThreadId::new(id(2, 1))),
    );
    let retired = one(&[gone(&[(1, 1, 1)])]);
    let (each, all) = (
        full(Limit::LabelsPerMessage, 1),
        full(Limit::TotalLabels, 2),
    );
    for (refusal, station, for_good, on) in [
        (Refusal::Unknown(id(2, 1)), mine(), false, &thread),
        (Refusal::Unknown(id(1, 1)), retired, false, &message),
        (each, pinned(&[&message]), false, &message),
        (all, pinned(&[&a, &b]), false, &message),
        (stations, crowded(), true, &a),
        (gaps, gapped(), false, &a),
        (Refusal::Exhausted, spent(), true, &a),
    ] {
        refuses(refusal, station, for_good, |it| it.label(&owner, on, &mute));
    }
}

#[test]
fn a_read_mark_is_refused_whichever_way_it_is_made() {
    let mut marked = own(&["inbox"]);
    let _ = marked
        .mark_all_read(&address("owner"), &address("inbox"))
        .unwrap();
    let striped = [letter(1, "inbox"), gone(&[(2, 1, 1), (2, 3, 3), (3, 3, 3)])];
    let reader = address(&"r".repeat(64));
    for (refusal, station, for_good) in [
        (full(Limit::ReadMarks, 1), marked, false),
        (full(Limit::ReadRuns, 3), one(&striped), false),
        (
            full(Limit::FrameBytes, 326),
            holding(1, SPARSE, &scattered()),
            false,
        ),
        (full(Limit::Stations, 3), crowded(), true),
        (full(Limit::ContextExceptions, 2), gapped(), false),
        (Refusal::Exhausted, spent(), true),
    ] {
        let first = station.board().query(&Query::all()).entries[0].id;
        let to = station.board().message(first).unwrap().to.clone();
        refuses(refusal, copy(&station), for_good, |it| {
            it.mark_read(&reader, &to, [first])
        });
        refuses(refusal, station, for_good, |it| {
            it.mark_all_read(&reader, &to)
        });
    }
}

/// The ceilings that each operation of a script can meet. Nothing else goes wrong in one.
const fn meets(op: &Op) -> &'static [Limit] {
    use Limit::*;
    match op {
        Op::Send { .. } => &[
            Stations,
            ContextExceptions,
            Boxes,
            MessagesPerBox,
            TotalMessages,
            PayloadBytes,
        ],
        Op::Label { .. } => &[Stations, ContextExceptions, LabelsPerMessage, TotalLabels],
        Op::Read { .. } | Op::ReadAll { .. } => {
            &[Stations, ContextExceptions, ReadMarks, ReadRuns, FrameBytes]
        }
        // Its peers live under the same ceilings, so each record alone fits.
        Op::Deliver(_) => &[
            Stations,
            ContextExceptions,
            Boxes,
            MessagesPerBox,
            TotalMessages,
            LabelsPerMessage,
            TotalLabels,
            ReadMarks,
        ],
        // Removal crosses none.
        Op::Retire(_) | Op::Unlabel { .. } | Op::Sweep => &[],
    }
}

fn ceilings() -> impl Strategy<Value = Limits> {
    let mail = (1..4usize, 1..4usize, 1..7usize, 10..40usize);
    let rest = (1..3usize, 1..4usize, 1..3usize, 1..5usize);
    (mail, rest, 1..4usize, 0..4usize).prop_map(|(mail, rest, max_stations, exceptions)| {
        let mut limits = Limits {
            max_stations,
            max_context_exceptions: exceptions,
            max_boxes: mail.0,
            max_messages_per_box: mail.1,
            max_total_messages: mail.2,
            max_payload_bytes: mail.3,
            max_labels_per_message: rest.0,
            max_total_labels: rest.1,
            max_read_marks: rest.2,
            max_read_runs: rest.3,
            max_frame_bytes: 0,
            max_lead: 0,
        };
        let least = Station::new(1.try_into().unwrap(), limits).unwrap_err();
        limits.max_frame_bytes = least.required;
        limits
    })
}

/// The last stamp there is. The next would pin at the ceiling, and order nothing.
const LAST: (u64, u16) = (u64::MAX - 1, u16::MAX - 1);

fn reading() -> impl Strategy<Value = u64> {
    prop_oneof![0..4u64, u64::MAX - 3..=u64::MAX, any::<u64>()]
}

proptest! {
    /// One fleet runs the script. The other is spared every step the first refused. Every ceiling
    /// holds at every step.
    #[test]
    fn a_refusal_changes_nothing(limits in ceilings(), script in script(90)) {
        let (mut tried, mut spared) = (Fleet::new(limits), Fleet::new(limits));
        let mut refusals = 0;
        for (at, op) in &script {
            if let Err(refusal) = tried.step(*at, op) {
                refusals += 1;
                let is_met = |&met| matches!(refusal, Refusal::Limit { limit, .. } if limit == met);
                prop_assert!(meets(op).iter().any(is_met), "{:?}: {}", op, refusal);
            } else {
                prop_assert_eq!(spared.step(*at, op), Ok(()));
            }
            let board = tried.stations[*at].board();
            prop_assert_eq!(board, spared.stations[*at].board());
            prop_assert!(board.len() <= limits.max_total_messages);
            prop_assert!(board.mailboxes().count() <= limits.max_boxes);
            prop_assert!(board.mailboxes().all(|(_, held)| held <= limits.max_messages_per_box));
            prop_assert!(board.label_count() <= limits.max_total_labels);
            prop_assert!(board.read_mark_count() <= limits.max_read_marks);
            prop_assert!(board.seen().exceptions_len() <= limits.max_context_exceptions);
        }
        // Whatever shipped carries its identity and its stamp.
        prop_assert_eq!(&tried.log, &spared.log);
        for (tried, spared) in tried.stations.iter_mut().zip(&mut spared.stations) {
            prop_assert_eq!(write_next(tried), write_next(spared));
        }
        prop_assume!(script.len() < 60 || refusals > 0);
    }

    /// Two stations start anywhere, up to the end of time, and swap mail under any readings.
    /// The end is an error, not a repeat.
    #[test]
    fn stamps_only_rise_whatever_the_clock_reads(
        start in (reading(), prop_oneof![Just(0), u16::MAX - 3..=u16::MAX]),
        max_lead in reading(),
        steps in prop::collection::vec((0..2usize, any::<bool>(), reading()), 0..40),
    ) {
        let limits = Limits { max_lead, ..Limits::default() };
        let start = Kairos::new(start.0, start.1, 3, 0u16);
        let mut stations = [1, 2].map(|id| holding(id, limits, &[over(start, &[(3, 1, 1)])]));
        let mut horizons = [start; 2];
        let mut shipped = [(Delta::default(), dawn()), (Delta::default(), dawn())];
        let mut minted = BTreeSet::new();
        for (at, send, now) in steps {
            let station = &mut stations[at];
            let before = station.board().snapshot();
            if send {
                let left = now < u64::MAX && horizons[at] < Kairos::new(LAST.0, LAST.1, 0, 0u16);
                match station.send(now, draft("inbox", b"")) {
                    Ok(Sent { id, stamp, delta, .. }) => {
                        prop_assert!(left && stamp > horizons[at] && stamp.physical() >= now);
                        prop_assert!(minted.insert(id));
                        horizons[at] = stamp;
                        shipped[at] = (join([shipped[at].0.clone(), delta]), stamp);
                    }
                    Err(refusal) => {
                        prop_assert_eq!((left, refusal), (false, Refusal::Exhausted));
                        prop_assert_eq!(station.board().snapshot(), before);
                    }
                }
            } else {
                let (news, stamp) = &shipped[1 - at];
                let physical = stamp.physical();
                let near = now.checked_add(max_lead).is_none_or(|most| physical <= most);
                match station.absorb(now, news) {
                    Ok(_) => {
                        prop_assert!(near);
                        horizons[at] = horizons[at].max(*stamp);
                    }
                    Err(refusal) => {
                        let ahead = Refusal::Ahead { physical, now, max_lead };
                        prop_assert_eq!((near, refusal), (false, ahead));
                        prop_assert_eq!(station.board().snapshot(), before);
                    }
                }
            }
            prop_assert_eq!(stations[at].board().horizon(), horizons[at]);
        }
    }
}

#[test]
fn the_end_of_time_is_an_error_and_not_a_repeat() {
    let near = over(Kairos::new(LAST.0, LAST.1 - 2, 2, 0u16), &[(2, 1, 1)]);
    let mut one = one(&[near]);
    let sent = [0, u64::MAX - 1].map(|now| one.send(now, draft("inbox", b"")).unwrap());
    let stamps = sent
        .each_ref()
        .map(|s| (s.stamp.physical(), s.stamp.logical()));
    assert_eq!(stamps, [(LAST.0, LAST.1 - 1), LAST]);
    assert_eq!(sent.map(|sent| sent.id), [id(1, 1), id(1, 2)]);
    for now in [0, NOW, u64::MAX - 1, u64::MAX, 0] {
        assert_eq!(one.send(now, draft("owner", b"")), Err(Refusal::Exhausted));
    }
    // A label needs no stamp, and takes the identity that no message got.
    let on = Subject::Topic(topic("t"));
    let _ = one
        .label(&address("owner"), &on, &label(Label::PIN))
        .unwrap();
    assert_eq!(one.board().seen().high_water_of(1), 3);
}

/// What takes no identity still works, and frees no old one.
#[test]
fn the_last_identity_is_given_once() {
    let mut one = one(&[gone(&[(1, 1, u64::MAX - 1)]), letter(2, "inbox")]);
    let last = one.send(NOW, draft("inbox", b"last")).unwrap();
    assert_eq!(last.id, id(1, u64::MAX));
    // One who has read or retired only the first has the last still to read.
    let mut peer = holding(3, TIGHT, &[letter(1, "inbox")]);
    let (me, inbox) = (address("me"), address("inbox"));
    let _ = peer.mark_all_read(&me, &inbox).unwrap();
    let _ = peer.absorb(NOW, &last.delta).unwrap();
    assert_eq!(peer.board().unread(&me, &inbox), 1);
    let _ = peer.retire([id(1, 1)]).unwrap();
    let glance = Unread::peek(&peer.board().snapshot(), &me, &inbox).unwrap();
    assert_eq!(glance.count, 1);
    for _ in 0..2 {
        assert_eq!(one.send(NOW, draft("inbox", b"")), Err(Refusal::Exhausted));
        let _ = one.retire([last.id, id(2, 1)]).unwrap();
    }
    assert!(one.board().is_empty());
    let mut back = Station::restore(one.id(), TIGHT, &one.board().snapshot()).unwrap();
    assert_eq!(back.send(NOW, draft("inbox", b"")), Err(Refusal::Exhausted));
}
