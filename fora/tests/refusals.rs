//! Whole refusal: what was refused might as well never have been tried.

mod support;

use std::collections::BTreeSet;

use fora::{
    Delta, Glance, Journal, Kairos, Label, Limit, Limits, MessageId, Query, Refusal, Reply, Sent,
    Station, Subject, ThreadId,
};
use proptest::prelude::*;
use support::*;

const TIGHT: Limits = Limits {
    max_stations: 3,
    max_gaps: 2,
    max_boxes: 2,
    max_messages_per_box: 2,
    max_total_messages: 3,
    max_payload_bytes: 4,
    max_labels_per_message: 1,
    max_total_labels: 2,
    max_read_marks: 1,
    max_read_runs: 3,
    // The least that these allow.
    max_frame_bytes: 345,
    max_lead: 10,
};

/// Lets a read mark outgrow the frame.
const SPARSE: Limits = Limits {
    max_gaps: 9,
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
    decode(&raw(5, &[&body]), &Limits::default())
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
    let sent = to.iter().map(|to| post(&mut from, NOW, draft(to, b"hi")));
    sent.map(|sent| sent.delta).collect()
}

fn letter(from: u32, to: &str) -> Delta {
    letters(from, &[to]).remove(0)
}

fn join(parts: impl IntoIterator<Item = Delta>) -> Delta {
    Delta::join(fora::BoardId::ZERO, parts).unwrap()
}

/// Station `id`, holding its own writes and those of others.
fn holding(id: u32, limits: Limits, deltas: &[Delta]) -> Station {
    let empty = station(id, limits);
    let entries: Vec<_> = deltas.iter().map(entry).collect();
    enrolled(replay(empty.id(), limits, &empty.board().snapshot(), &entries).unwrap())
}

/// Once its first snapshot is saved, so that nothing but its own next change is unsaved.
fn enrolled(mut station: Station) -> Station {
    assert!(save(&mut station).is_empty());
    station
}

fn one(deltas: &[Delta]) -> Station {
    holding(1, TIGHT, deltas)
}

fn own(to: &[&str]) -> Station {
    one(&letters(1, to))
}

/// What a peer with room writes, once it holds `news`.
fn wrote(news: &[Delta], write: impl Fn(&mut Station) -> Vec<Result<(), Refusal>>) -> Delta {
    let mut two = holding(2, Limits::default(), news);
    write(&mut two).into_iter().for_each(Result::unwrap);
    save(&mut two)
}

/// A name of the most bytes there are.
fn long(byte: &str) -> String {
    byte.repeat(fora::MAX_NAME_BYTES)
}

/// More mail to one mailbox than a mark in the least frame can name. Each is a run by itself, as long as
/// one can be.
fn scattered() -> [Delta; 9] {
    let last = u32::MAX;
    let mut far = holding(
        last,
        Limits::default(),
        &[gone(&[(last, 1, u64::MAX - 20)])],
    );
    [(); 9].map(|()| {
        let _ = post(&mut far, NOW, draft("owner", b"hi"));
        post(&mut far, NOW, draft(&long("m"), b"hi")).delta
    })
}

/// Three letters from station 3 to the inbox, each a run by itself.
fn striped() -> Vec<Delta> {
    let sent = letters(3, &["inbox", "owner", "inbox", "owner", "inbox"]);
    sent.into_iter().step_by(2).collect()
}

/// It has written nothing, and has no room for a station more.
fn crowded() -> Station {
    one(&[letter(2, "inbox"), letter(3, "inbox"), letter(4, "owner")])
}

/// It has made every write it can.
fn spent() -> Station {
    one(&[gone(&[(1, 1, u64::MAX)]), letter(2, "inbox")])
}

fn copy(station: &Station) -> Station {
    let board = station.board();
    enrolled(restore(station.id(), &board.snapshot(), board.limits()).unwrap())
}

fn id(station: u32, counter: u64) -> MessageId {
    format!("{station}:{counter}").parse().unwrap()
}

/// Makes all the room there is, then sends.
fn write_next(station: &mut Station) -> Result<Sent, Refusal> {
    let live = ids(station.board(), Query::all());
    station.retire(live).unwrap();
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
    let _ = save(&mut station);
    let mut twin = copy(&station);
    assert_eq!(act(&mut station), Err(refusal));
    assert_eq!(station, twin, "{refusal}");
    let next = write_next(&mut station);
    assert_eq!(next, write_next(&mut twin), "{refusal}");
    assert_eq!(station, twin);
    assert_eq!(next.err(), for_good.then_some(refusal));
}

/// Every ceiling and every fault of a peer. One part of each delta is at fault, and the others are
/// good.
#[test]
fn news_is_refused_whole_and_only_the_atom_at_fault_is_refused_alone() {
    let first = letter(1, "inbox");
    let (owner, inbox) = (address("owner"), address("inbox"));
    let say = |two: &mut Station, now, body| two.send(now, draft("inbox", body)).map(drop);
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
            full(Limit::Gaps, 2),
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
            read(std::slice::from_ref(&first), "inbox", &["astra", "owner"]),
        ),
        (
            full(Limit::ReadRuns, 3),
            mine(),
            read(&striped(), "inbox", &["owner"]),
        ),
        (
            full(Limit::FrameBytes, TIGHT.max_frame_bytes),
            holding(1, SPARSE, &[letter(1, "inbox")]),
            read(&scattered(), &long("m"), &[&long("r")]),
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

/// At each ceiling on what is live, news that only adds is refused, and the same news fits where it also
/// ends something. The board is held against what a change leaves, and never counts both.
#[test]
fn what_a_change_ends_makes_room_for_what_it_brings() {
    type Write = fn(&mut Station) -> Result<(), Refusal>;
    fn sends(two: &mut Station, to: &str) -> Result<(), Refusal> {
        two.send(NOW, draft(to, b"new")).map(drop)
    }
    fn on(counter: u64) -> Subject {
        Subject::Message(id(2, counter))
    }
    fn pins(two: &mut Station, owner: &str, subject: &Subject) -> Result<(), Refusal> {
        two.label(&address(owner), subject, &label("pin"))
    }
    fn unpins(two: &mut Station) -> Result<(), Refusal> {
        two.unlabel(&address("a"), &on(1), &label("pin"))
    }
    fn reads(two: &mut Station, reader: &str) -> Result<(), Refusal> {
        two.mark_all_read(&address(reader), &address("inbox"))
    }
    let nothing: Write = |_| Ok(());
    let retires: Write = |two| two.retire([id(2, 1)]);
    let forgets: Write = |two| two.forget_read(&address("a"), &address("inbox"));
    // The mail, what else is there, what ends, and what comes.
    let cases: [(Limit, &[&str], Write, Write, Write); 6] = [
        (Limit::Boxes, &["inbox", "owner"], nothing, retires, |two| {
            sends(two, "third")
        }),
        (
            Limit::MessagesPerBox,
            &["inbox", "inbox"],
            nothing,
            retires,
            |two| sends(two, "inbox"),
        ),
        (
            Limit::TotalMessages,
            &["inbox", "inbox", "owner"],
            nothing,
            retires,
            |two| sends(two, "owner"),
        ),
        (
            Limit::LabelsPerMessage,
            &["inbox"],
            |two| pins(two, "a", &on(1)),
            unpins,
            |two| pins(two, "b", &on(1)),
        ),
        (
            Limit::TotalLabels,
            &["inbox", "inbox"],
            |two| pins(two, "a", &on(1)).and_then(|()| pins(two, "a", &on(2))),
            unpins,
            |two| pins(two, "b", &Subject::Topic(topic("any"))),
        ),
        (
            Limit::ReadMarks,
            &["inbox"],
            |two| reads(two, "a"),
            forgets,
            |two| reads(two, "b"),
        ),
    ];
    for (met, to, had, ends, brings) in cases {
        let mut held = letters(2, to);
        held.push(wrote(&held, |two| vec![had(two)]));
        let mut full = one(&held);

        let alone = wrote(&held, |two| vec![brings(two)]);
        let refused = full.absorb(NOW, &alone);
        assert!(
            matches!(refused, Err(Refusal::Limit { limit, .. }) if limit == met),
            "{met:?}: {refused:?}"
        );
        let both = wrote(&held, |two| vec![ends(two), brings(two)]);
        assert!(full.absorb(NOW, &both).is_ok(), "{met:?}");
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
    let stations = full(Limit::Stations, 3);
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
            one.label(&owner, subject, &label(Label::PIN)).unwrap();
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
        (Refusal::Exhausted, spent(), true, &a),
    ] {
        refuses(refusal, station, for_good, |it| it.label(&owner, on, &mute));
    }
}

/// Its writes follow each other, so they leave no gap, whatever it lost or others left out.
#[test]
fn a_station_with_all_the_gaps_it_may_have_still_writes() {
    let mut one = one(&[letter(2, "inbox"), gone(&[(1, 2, 2), (2, 3, 3)])]);
    let (me, inbox) = (address("owner"), address("inbox"));
    let sent = one.send(NOW, draft("inbox", b"hi")).unwrap();
    one.label(&me, &Subject::Message(sent.id), &label(Label::PIN))
        .unwrap();
    one.mark_all_read(&me, &inbox).unwrap();
    let past = one.absorb(NOW, &gone(&[(2, 5, 5)]));
    assert_eq!(past, Err(full(Limit::Gaps, 2)));
}

/// Each even write closes the gap that the odd one after it opened.
#[test]
fn a_board_at_its_ceiling_opens_a_gap_for_each_it_closes() {
    let mut one = one(&[gone(&[(2, 1, 1), (2, 3, 3), (2, 5, 5)])]);
    for even in (2..100).step_by(2) {
        let next = even + 5;
        let past = one.absorb(NOW, &gone(&[(2, next, next)]));
        assert_eq!(past, Err(full(Limit::Gaps, 2)));
        let _ = one.absorb(NOW, &gone(&[(2, even, even)])).unwrap();
        let _ = one.absorb(NOW, &gone(&[(2, next, next)])).unwrap();
        assert_eq!(copy(&one).board(), one.board());
    }
}

/// One message here is too many where another mark names enough that have yet to arrive.
#[test]
fn a_read_mark_is_refused_whichever_way_it_is_made() {
    let mut marked = own(&["inbox"]);
    marked
        .mark_all_read(&address("owner"), &address("inbox"))
        .unwrap();
    let reader = address(&long("r"));
    let read = |news: &[Delta], to: &str| {
        wrote(news, |two| vec![two.mark_all_read(&reader, &address(to))])
    };
    let far = scattered();
    // No write is left for a mark that would tell the end of what the old one names.
    let [old, _, new] = striped().try_into().unwrap();
    let over = gone(&[(1, 1, u64::MAX), (3, 1, 1)]);
    let marked_and_spent = one(&[read(&[old], "inbox"), over, new]);
    for (refusal, station, for_good) in [
        (full(Limit::ReadMarks, 1), marked, false),
        (
            full(Limit::ReadRuns, 3),
            one(&[letter(1, "inbox"), read(&striped(), "inbox")]),
            false,
        ),
        (
            full(Limit::FrameBytes, TIGHT.max_frame_bytes),
            holding(1, SPARSE, &[read(&far[..8], &long("m")), far[8].clone()]),
            false,
        ),
        (full(Limit::Stations, 3), crowded(), true),
        (Refusal::Exhausted, marked_and_spent, true),
    ] {
        let first = station.board().query(Query::all()).next().unwrap().id;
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
        Op::Send { .. } => &[Stations, Boxes, MessagesPerBox, TotalMessages, PayloadBytes],
        Op::Label { .. } => &[Stations, LabelsPerMessage, TotalLabels],
        Op::Read { .. } | Op::ReadAll { .. } => &[Stations, ReadMarks, ReadRuns, FrameBytes],
        // Its peers live under the same ceilings, so each record alone fits.
        Op::Deliver(_) => &[
            Stations,
            Gaps,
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
    let rest = (1..3usize, 1..4usize, 1..3usize, 0..3usize);
    (mail, rest, 1..4usize, 0..4usize).prop_map(|(mail, rest, max_stations, max_gaps)| {
        tight(Limits {
            max_stations,
            max_gaps,
            max_boxes: mail.0,
            max_messages_per_box: mail.1,
            max_total_messages: mail.2,
            max_payload_bytes: mail.3,
            max_labels_per_message: rest.0,
            max_total_labels: rest.1,
            max_read_marks: rest.2,
            max_read_runs: mail.1 + rest.3,
            max_frame_bytes: 0,
            max_lead: 0,
        })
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
            // That goes for what is unsaved too.
            prop_assert_eq!(&tried.stations[*at], &spared.stations[*at]);
            let board = tried.stations[*at].board();
            prop_assert!(board.len() <= limits.max_total_messages);
            prop_assert!(board.mailboxes().count() <= limits.max_boxes);
            prop_assert!(board.mailboxes().all(|(_, held)| held <= limits.max_messages_per_box));
            prop_assert!(board.label_count() <= limits.max_total_labels);
            prop_assert!(board.read_mark_count() <= limits.max_read_marks);
            let gaps = board.seen().runs().filter(|run| run.first().counter() > 1);
            prop_assert!(gaps.count() <= limits.max_gaps);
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
        let mut shipped = [
            (Delta::empty(fora::BoardId::ZERO), dawn()),
            (Delta::empty(fora::BoardId::ZERO), dawn()),
        ];
        let mut minted = BTreeSet::new();
        for (at, send, now) in steps {
            let station = &mut stations[at];
            let before = station.board().snapshot();
            if send {
                let left = now < u64::MAX && horizons[at] < Kairos::new(LAST.0, LAST.1, 0, 0u16);
                match station.send(now, draft("inbox", b"")) {
                    Ok(Sent { id, stamp, .. }) => {
                        prop_assert!(left && stamp > horizons[at] && stamp.physical() >= now);
                        prop_assert!(minted.insert(id));
                        horizons[at] = stamp;
                        shipped[at] = (join([shipped[at].0.clone(), save(station)]), stamp);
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
    one.label(&address("owner"), &on, &label(Label::PIN))
        .unwrap();
    assert_eq!(one.board().seen().latest(1), Some(id(1, 3).dot()));
}

/// What takes no identity still works, and frees no old one.
#[test]
fn the_last_identity_is_given_once() {
    let mut one = one(&[gone(&[(1, 1, u64::MAX - 1)]), letter(2, "inbox")]);
    let last = post(&mut one, NOW, draft("inbox", b"last"));
    assert_eq!(last.id, id(1, u64::MAX));
    // One who has read or retired only the first has the last still to read.
    let mut peer = holding(3, TIGHT, &[letter(1, "inbox")]);
    let (me, inbox) = (address("me"), address("inbox"));
    peer.mark_all_read(&me, &inbox).unwrap();
    let _ = peer.absorb(NOW, &last.delta).unwrap();
    assert_eq!(peer.board().unread_count(&me, &inbox), 1);
    peer.retire([id(1, 1)]).unwrap();
    let snapshot = peer.board().snapshot();
    let glance = Glance::new(fora::BoardId::ZERO, &snapshot, &Journal::default()).unwrap();
    assert_eq!(glance.unread(&me, &inbox).len(), 1);
    for _ in 0..2 {
        assert_eq!(one.send(NOW, draft("inbox", b"")), Err(Refusal::Exhausted));
        one.retire([last.id, id(2, 1)]).unwrap();
    }
    assert!(one.board().is_empty());
    let mut back = restore(one.id(), &one.board().snapshot(), &TIGHT).unwrap();
    assert_eq!(back.send(NOW, draft("inbox", b"")), Err(Refusal::Exhausted));
}
