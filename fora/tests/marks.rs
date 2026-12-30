//! Read marks: what one costs, and that mail once read stays read wherever a mark of it is known.

mod support;

use std::collections::{BTreeMap, BTreeSet};

use fora::{Address, Delta, Dot, Limits, MessageId, Query, Refusal, Station, Subject};
use prop::sample::Index;
use proptest::prelude::*;
use support::*;

/// A station, and the first and the last of consecutive counters.
type Run = (u32, u64, u64);

/// A read mark as its bytes spell it.
#[derive(Debug)]
struct Mark {
    at: Dot,
    reader: Address,
    mailbox: Address,
    names: Vec<Run>,
}

/// The read marks in `news`, and the runs that it ends.
fn spelled(news: &Delta) -> (Vec<Mark>, Vec<Run>) {
    const SPANS: usize = 22 + 17;
    const READ: u64 = 4;
    let (mut marks, mut gone) = (Vec::new(), Vec::new());
    for atom in news.atoms() {
        let [frame] = &atom.frames(&Limits::default())[..] else {
            panic!("expected one frame");
        };
        let rest = &mut &frame[SPANS..];
        let span = run(rest);
        if varint(rest) == 0 {
            gone.push(span);
        } else if [varint(rest), varint(rest)] == [0, READ] {
            marks.push(Mark {
                at: dot(span.0, span.1),
                reader: name(rest),
                mailbox: name(rest),
                names: (0..varint(rest)).map(|_| run(rest)).collect(),
            });
        }
    }
    (marks, gone)
}

fn varint(rest: &mut &[u8]) -> u64 {
    let len = 1 + rest.iter().position(|byte| byte & 0x80 == 0).unwrap();
    let digits = rest.split_off(..len).unwrap().iter().rev();
    digits.fold(0, |value, byte| value << 7 | u64::from(byte & 0x7f))
}

fn run(rest: &mut &[u8]) -> Run {
    let [station, first, more] = [(); 3].map(|()| varint(rest));
    (station as u32, first, first + more)
}

fn name(rest: &mut &[u8]) -> Address {
    let len = varint(rest) as usize;
    address(str::from_utf8(rest.split_off(..len).unwrap()).unwrap())
}

fn ids_in((station, first, last): Run) -> impl Iterator<Item = MessageId> {
    (first..=last).map(move |counter| format!("{station}:{counter}").parse().unwrap())
}

/// The one mark in `news`, and the runs that it ends.
#[track_caller]
fn one_mark(news: &Delta) -> (Mark, Vec<Run>) {
    let (mut marks, gone) = spelled(news);
    assert_eq!(marks.len(), 1);
    (marks.remove(0), gone)
}

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

fn hear(station: &mut Station, news: &Delta) {
    let _ = station.absorb(NOW, news).unwrap();
}

/// They all hear this, and save it.
fn tell<const N: usize>(stations: [&mut Station; N], news: &[&Delta]) {
    for station in stations {
        news.iter().for_each(|news| hear(station, news));
        assert!(save(station).is_empty());
    }
}

fn mail() -> fora::Draft {
    draft("inbox", b"mail")
}

fn me() -> Address {
    address("me")
}

fn inbox() -> Address {
    address("inbox")
}

fn read_inbox(station: &mut Station) -> Result<(), Refusal> {
    station.mark_all_read(&me(), &inbox())
}

/// Each writes once, and its mail is read and retired. A mark that had a run for each of them would be
/// past its ceiling after half of them, and take kilobytes long before that.
#[test]
fn a_mark_costs_nothing_for_stations_that_have_gone() {
    const GONE: u32 = 2_000;
    let limits = tight(Limits {
        max_stations: GONE as usize + 1,
        ..Limits::default()
    });
    assert!(limits.max_read_runs < GONE as usize);
    let in_turn = |n| n;
    let scattered = |n: u32| n.wrapping_mul(0x9e37_79b9);
    for id in [in_turn, scattered] {
        let mut reader = station(id(GONE + 1), limits);
        for n in 1..=GONE {
            let sent = post(&mut station(id(n), limits), NOW, mail());
            tell([&mut reader], &[&sent.delta]);
            let news = news_of(&mut reader, read_inbox);
            let (mark, gone) = one_mark(&news);
            assert_eq!(mark.names, [(id(n), 1, 1)]);
            // The last mark, and the last message.
            assert!(gone.len() <= 2, "{gone:?}");
            assert!(news.frames(&limits).concat().len() < 100);
            let _ = news_of(&mut reader, |reader| reader.retire([sent.id]));
        }
        assert_eq!(reader.board().seen().station_count(), GONE as usize + 1);
        assert!(reader.board().snapshot().len() < 20_000);
    }
}

/// The hub has a thousand live messages for others all over its history. My mail comes from it and from
/// another station by turns.
#[test]
fn a_mark_costs_nothing_for_the_mail_of_other_mailboxes() {
    let limits = Limits {
        max_messages_per_box: 1_000,
        ..Limits::default()
    };
    let [mut hub, mut other, mut reader] = [1, 2, 3].map(|id| station(id, limits));
    for _ in 0..1_000 {
        let _ = hub.send(NOW, draft("others", b"mail")).unwrap();
        let passing = hub.send(NOW, mail()).unwrap();
        hub.retire([passing.id]).unwrap();
    }
    repair(&mut reader, &mut hub);
    assert_eq!(reader.board().len(), 1_000);
    for turn in 0..100 {
        let from = if turn % 2 == 0 { &mut hub } else { &mut other };
        let sent = post(from, NOW, mail());
        tell([&mut reader], &[&sent.delta]);
        let news = news_of(&mut reader, read_inbox);
        let (mark, gone) = one_mark(&news);
        assert_eq!((mark.names.len(), gone.len()), (1, 2.min(2 * turn)));
        assert!(news.frames(&limits).concat().len() < 100);
        reader.retire([sent.id]).unwrap();
        tell([from], &[&save(&mut reader)]);
    }
}

/// None of it follows other mail by identity, so each message takes a run, and the default ceilings have
/// room for them all.
#[test]
fn a_mark_costs_a_run_for_each_message_of_a_full_mailbox_at_most() {
    let limits = Limits::default();
    let mut reader = station(1, limits);
    for n in 0..128 {
        let mut from = station(u32::MAX - n, limits);
        for _ in 0..4 {
            let _ = from.send(NOW, mail()).unwrap();
            let _ = from.send(NOW, draft("others", b"")).unwrap();
        }
        repair(&mut reader, &mut from);
    }
    let all = ids(reader.board(), Query::mailbox(&inbox()));
    assert_eq!(all.len(), limits.max_messages_per_box);
    assert!(all.len() < limits.max_read_runs);
    let news = news_of(&mut reader, read_inbox);
    assert_eq!(one_mark(&news).0.names.len(), all.len());
    // Five bytes for so high a station, and one each for the counter and for what follows it.
    assert!(news.frames(&limits).concat().len() < 7 * all.len() + 100);

    // Once most of it is retired, the next mark is short, and ends each of those runs once.
    let _ = news_of(&mut reader, |reader| {
        reader.retire(all[1..].iter().copied())
    });
    let _ = reader.send(NOW, mail()).unwrap();
    let _ = save(&mut reader);
    let (mark, gone) = one_mark(&news_of(&mut reader, read_inbox));
    assert_eq!(mark.names.len(), 2);
    // The last mark takes the place of the message that is left.
    assert_eq!(gone.len(), all.len());
    let _ = reader.send(NOW, mail()).unwrap();
    let _ = save(&mut reader);
    let (_, gone) = one_mark(&news_of(&mut reader, read_inbox));
    assert_eq!(gone.len(), 1);
}

/// A run stays whole while one of its messages is live, so each live message can cost a long run. A frame
/// as large as `Limits::max_read_runs` asks for holds the mark, with the longest names.
#[test]
fn a_mark_fits_where_most_of_each_run_is_gone() {
    const RUNS: usize = 64;
    let [reader, mailbox] = ["r", "m"].map(|letter| address(&letter.repeat(64)));
    let limits = Limits {
        max_payload_bytes: 4,
        max_frame_bytes: 11 * (RUNS + 1) + 256,
        ..Limits::default()
    };
    let mut station = station(u32::MAX, limits);
    let send = |station: &mut Station| station.send(NOW, draft(mailbox.as_str(), b"")).unwrap().id;
    // From here on a counter takes three bytes, and the width of each run two.
    for _ in 0..1 << 14 {
        let id = send(&mut station);
        station.retire([id]).unwrap();
    }
    for _ in 0..RUNS {
        let run: Vec<_> = (0..=128).map(|_| send(&mut station)).collect();
        station.mark_all_read(&reader, &mailbox).unwrap();
        station.retire(run[1..].iter().copied()).unwrap();
        let _ = save(&mut station);
    }
    let _ = send(&mut station);
    let _ = save(&mut station);
    let news = news_of(&mut station, |station| {
        station.mark_all_read(&reader, &mailbox)
    });
    assert_eq!(station.board().len(), RUNS + 1);
    assert_eq!(one_mark(&news).0.names.len(), RUNS + 1);
}

/// One reads and marks, another retires, and a third hears of the next mark before it hears of that. Who
/// wrote the mail makes no difference.
#[test]
fn read_mail_stays_read_where_a_retirement_is_late() {
    let [mut one, mut two, mut late] = [1, 2, 3].map(|id| station(id, Limits::default()));
    let old = [&mut one, &mut two].map(|from| post(from, NOW, mail()));
    let sent = old.each_ref().map(|old| &old.delta);
    tell([&mut one, &mut two, &mut late], &sent);
    let first = news_of(&mut one, read_inbox);
    tell([&mut late], &[&first]);

    let ack = news_of(&mut two, |two| two.retire(old.each_ref().map(|old| old.id)));
    tell([&mut one], &[&ack]);
    let new = post(&mut one, NOW, mail());
    let second = news_of(&mut one, read_inbox);
    hear(&mut late, &second);
    assert!(late.board().is_empty());
    // Then the new mail comes, already read.
    hear(&mut late, &new.delta);
    assert_eq!(late.board().len(), 1);
    assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
}

/// Each mark tells the end of what it leaves out once. Who hears only a later one has yet to hear of that.
#[test]
fn a_later_mark_does_not_repeat_the_end_of_mail() {
    let (mut world, [one, two, late]) = (World::new(), [0, 1, 2]);
    let old = world.send(two, 0);
    let sent = world.save(two).unwrap();
    for at in [one, late] {
        world.hear(at, &sent);
    }
    world.mark(one, 0, 0, None);
    let _ = world.save(one);
    world.stations[two].retire([old]).unwrap();
    let ack = world.save(two).unwrap();
    world.hear(one, &ack);
    let [next, last] = [(); 2].map(|()| {
        let _ = world.send(one, 0);
        world.mark(one, 0, 0, None);
        world.save(one).unwrap()
    });
    let unread = |world: &World| {
        world.stations[late]
            .board()
            .unread_count(&reader(0), &mailbox(0))
    };
    world.hear(late, &last);
    world.check(late);
    // The old mail, and what came with the mark between.
    assert_eq!(unread(&world), 1);
    world.hear(late, &next);
    world.check(late);
    assert_eq!(unread(&world), 0);
}

/// The disk has known of the end for long. Only the peers need to hear it again.
#[test]
fn an_entry_does_not_repeat_what_a_mark_leaves_out() {
    const HEAD: usize = 24;
    let [mut one, mut two] = [1, 2].map(|id| station(id, Limits::default()));
    let old = post(&mut two, NOW, mail());
    tell([&mut one], &[&old.delta]);
    let _ = news_of(&mut one, read_inbox);
    let ack = news_of(&mut two, |two| two.retire([old.id]));
    tell([&mut one], &[&ack]);
    let _ = post(&mut one, NOW, mail());
    read_inbox(&mut one).unwrap();
    let entry = due(&mut one);
    let kept = decode(&entry.bytes()[HEAD..], &Limits::default());
    let last_mark = (1, 1, 1);
    assert_eq!(one_mark(&kept).1, [last_mark]);
    assert_eq!(one_mark(&entry.done()).1, [last_mark, (2, 1, 1)]);
}

/// The hub writes to me, and marks what someone else read elsewhere. Its old mark lies right after my old
/// mail, and is gone like that. Told so without the mark that took its place, a third station would find
/// their mail unread.
#[test]
fn a_new_mark_does_not_end_that_of_another_reader() {
    let [mut hub, mut one, mut late] = [1, 2, 3].map(|id| station(id, Limits::default()));
    let them = address("them");
    let read_theirs = |hub: &mut Station| hub.mark_all_read(&them, &address("others"));
    let theirs = post(&mut one, NOW, draft("others", b"mail"));
    tell([&mut hub], &[&theirs.delta]);
    let mine = post(&mut hub, NOW, mail());
    let their_mark = news_of(&mut hub, read_theirs);
    tell([&mut one], &[&mine.delta, &their_mark]);
    let my_mark = news_of(&mut one, read_inbox);
    tell(
        [&mut late],
        &[&theirs.delta, &mine.delta, &their_mark, &my_mark],
    );
    assert_eq!(late.board().unread_count(&them, &address("others")), 0);

    // They read on, and one station hears of it.
    let more = post(&mut one, NOW, draft("others", b"mail"));
    tell([&mut hub], &[&more.delta]);
    let their_next = news_of(&mut hub, read_theirs);
    let _ = news_of(&mut one, |one| one.retire([mine.id]));
    tell([&mut one], &[&their_next]);
    assert!(one.board().seen().contains(dot(1, 2)));
    let _ = post(&mut one, NOW, mail());
    hear(&mut late, &news_of(&mut one, read_inbox));
    assert!(late.board().message(mine.id).is_none());
    assert!(late.board().message(theirs.id).is_some());
    assert_eq!(late.board().unread_count(&them, &address("others")), 0);
}

/// Mail that a peer read is named by each mark from then on, until it comes here and is retired.
#[test]
fn a_mark_names_what_has_yet_to_arrive_until_that_is_gone() {
    let [mut one, mut two] = [1, 2].map(|id| station(id, Limits::default()));
    let late = post(&mut two, NOW, mail());
    let read = news_of(&mut two, read_inbox);
    tell([&mut one], &[&read]);
    let write_and_read = |one: &mut Station| {
        let sent = post(one, NOW, mail());
        let (mark, gone) = one_mark(&news_of(one, read_inbox));
        let _ = news_of(one, |one| one.retire([sent.id]));
        (mark.names, gone)
    };
    let named = (2, 1, 1);
    for counter in [1, 3, 5] {
        let (names, gone) = write_and_read(&mut one);
        assert_eq!(names, [(1, counter, counter), named]);
        assert!(!gone.contains(&named));
    }
    tell([&mut one], &[&late.delta]);
    assert_eq!(one.board().unread_count(&me(), &inbox()), 0);
    assert!(write_and_read(&mut one).0.contains(&named));
    let _ = news_of(&mut one, |one| one.retire([late.id]));
    let (names, gone) = write_and_read(&mut one);
    assert_eq!(names, [(1, 9, 9)]);
    assert!(gone.contains(&named));
}

/// A run can be gone in one part and have yet to arrive in the other. Told as gone, the mail on its way would
/// be lost.
#[test]
fn a_mark_does_not_end_what_has_yet_to_arrive_beside_what_is_gone() {
    for (gone, coming) in [(0, 1), (1, 0)] {
        let [mut one, mut two, mut late] = [1, 2, 3].map(|id| station(id, Limits::default()));
        let sent = [(); 2].map(|()| post(&mut two, NOW, mail()));
        let read = news_of(&mut two, read_inbox);
        let ack = news_of(&mut two, |two| two.retire([sent[gone].id]));
        tell([&mut one], &[&sent[gone].delta, &read, &ack]);
        let _ = post(&mut one, NOW, mail());
        let next = news_of(&mut one, read_inbox);
        tell([&mut late], &[&next, &sent[coming].delta]);
        assert!(late.board().message(sent[coming].id).is_some());
        assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
    }
}

/// Two devices of one reader mark at once. The next mark takes the place of both, and has to stand for
/// both.
#[test]
fn one_mark_in_place_of_two_undoes_neither() {
    let [mut one, mut two, mut late] = [1, 2, 3].map(|id| station(id, Limits::default()));
    let old = [(); 2].map(|()| post(&mut two, NOW, mail()));
    let sent = old.each_ref().map(|old| &old.delta);
    tell([&mut one, &mut late], &sent);
    let marks = [(&mut one, 0), (&mut two, 1)].map(|(device, at)| {
        news_of(device, |device| {
            device.mark_read(&me(), &inbox(), [old[at].id])
        })
    });
    // The third hears one now, and the other only after both are gone.
    tell([&mut late], &[&marks[1]]);
    let ack = news_of(&mut two, |two| two.retire(old.each_ref().map(|old| old.id)));
    let new = post(&mut two, NOW, mail());
    tell([&mut one], &[&marks[1], &ack, &new.delta]);
    assert_eq!(one.board().read_mark_count(), 2);
    let next = news_of(&mut one, read_inbox);
    assert_eq!(one.board().read_mark_count(), 1);
    for news in [&next, &marks[0]] {
        hear(&mut late, news);
        assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
        assert!(late.board().is_empty());
    }
}

/// The mark between them leaves nothing but a gap in the news. What it left out is told all the same,
/// also after a save that failed.
#[test]
fn a_mark_replaced_twice_before_one_save_leaves_nothing_out() {
    let [mut one, mut two, mut late] = [1, 2, 3].map(|id| station(id, Limits::default()));
    let mut sent = vec![post(&mut two, NOW, mail())];
    tell([&mut one, &mut late], &[&sent[0].delta]);
    tell([&mut late], &[&news_of(&mut one, read_inbox)]);
    for _ in 0..2 {
        let old = sent.last().unwrap().id;
        let ack = news_of(&mut two, |two| two.retire([old]));
        // Or the new mail would share a run with the old.
        let _ = post(&mut two, NOW, draft("others", b"mail"));
        let new = post(&mut two, NOW, mail());
        hear(&mut late, &new.delta);
        hear(&mut one, &ack);
        hear(&mut one, &new.delta);
        read_inbox(&mut one).unwrap();
        drop(one.save());
        sent.push(new);
    }
    assert_eq!(late.board().len(), 3);
    hear(&mut late, &save(&mut one));
    assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
    assert_eq!(ids(late.board(), Query::all()), [sent[2].id]);
}

/// So much is retired by turns before one save that no removal is news. Then neither is the end of the old
/// mark, which would leave its mail unread.
#[test]
fn a_mark_among_too_many_removals_undoes_nothing() {
    let limits = Limits {
        max_messages_per_box: 3_000,
        max_read_runs: 3_000,
        ..Limits::default()
    };
    let [mut one, mut two, mut late] = [1, 2, 3].map(|id| station(id, limits));
    let read = post(&mut two, NOW, mail());
    let passing: Vec<_> = (0..2_200)
        .map(|_| two.send(NOW, draft("others", b"")).unwrap().id)
        .collect();
    let _ = save(&mut two);
    repair(&mut one, &mut two);
    repair(&mut late, &mut two);
    tell([&mut late], &[&news_of(&mut one, read_inbox)]);

    let ack = news_of(&mut two, |two| two.retire([read.id]));
    hear(&mut one, &ack);
    let new = one.send(NOW, mail()).unwrap();
    read_inbox(&mut one).unwrap();
    for pair in passing.chunks(2) {
        one.retire([pair[0]]).unwrap();
        hear(&mut one, &news_of(&mut two, |two| two.retire([pair[1]])));
    }
    hear(&mut late, &save(&mut one));
    assert!(late.board().message(read.id).is_some());
    assert!(late.board().message(new.id).is_some());
    assert_eq!(late.board().read_mark_count(), 2);
    assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
    repair(&mut late, &mut one);
    assert_eq!(shared(late.board()), shared(one.board()));
    assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
}

/// The marks of three devices name so much that is gone that its end is too much for one news. Then the end of
/// the marks is no news either.
#[test]
fn one_mark_in_place_of_long_ones_is_short_news() {
    const EACH: usize = 400;
    let limits = Limits {
        max_messages_per_box: 2_000,
        max_read_runs: 2_000,
        ..Limits::default()
    };
    let [mut one, mut two, mut late] = [1, 2, 3].map(|id| station(id, limits));
    let (sent, between): (Vec<_>, Vec<_>) = (0..3 * EACH)
        .map(|_| [mail(), draft("others", b"")].map(|mail| two.send(NOW, mail).unwrap().id))
        .map(|[mine, other]| (mine, other))
        .unzip();
    let _ = save(&mut two);
    repair(&mut one, &mut two);
    repair(&mut late, &mut two);
    for (id, read) in (4..).zip(sent.chunks(EACH)) {
        let mut device = station(id, limits);
        repair(&mut device, &mut two);
        let news = news_of(&mut device, |device| {
            device.mark_read(&me(), &inbox(), read.iter().copied())
        });
        tell([&mut one, &mut late], &[&news]);
    }
    // One span, though the marks name each message by itself.
    let ack = news_of(&mut two, |two| two.retire(sent.into_iter().chain(between)));
    tell([&mut one], &[&ack]);
    let _ = post(&mut one, NOW, mail());

    let news = news_of(&mut one, read_inbox);
    assert_eq!(one_mark(&news).1, []);
    hear(&mut late, &news);
    assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
    repair(&mut late, &mut one);
    assert_eq!(shared(late.board()), shared(one.board()));
    assert_eq!(late.board().unread_count(&me(), &inbox()), 0);
}

/// No station names anything but mail of the mailbox in a mark, but a peer can say anything. A label, a mark
/// and mail that are live here are not ended by that.
#[test]
fn a_mark_that_names_what_is_not_its_mail_does_not_end_it() {
    let [mut one, mut two] = [1, 2].map(|id| station(id, Limits::default()));
    let (them, others) = (address("them"), address("others"));
    let theirs = || draft("others", b"mail");
    let news = [
        news_of(&mut two, |two| {
            two.label(&them, &Subject::Topic(topic("t")), &label("pin"))
        }),
        post(&mut two, NOW, theirs()).delta,
        news_of(&mut two, |two| two.mark_all_read(&them, &others)),
        post(&mut two, NOW, theirs()).delta,
    ];
    let mine = post(&mut two, NOW, mail());
    let last = post(&mut two, NOW, theirs());
    // At 3:1, of the label, their mark, and both of the last.
    let names = [2, 1, 0, 2, 3, 0, 2, 5, 1];
    let names = [&[2_u8, b'm', b'e', 5][..], b"inbox", &[3], &names].concat();
    let forged = raw(5, &[&[1], &[0; 16], &[3, 1, 0, 1, 0, 4], &names]);
    let forged = decode(&forged, &Limits::default());
    tell([&mut one], &news.each_ref());
    tell([&mut one], &[&mine.delta, &last.delta, &forged]);
    assert_eq!(one.board().unread_count(&me(), &inbox()), 0);
    let _ = news_of(&mut one, |one| one.retire([mine.id]));
    let _ = post(&mut one, NOW, mail());
    let (mark, gone) = one_mark(&news_of(&mut one, read_inbox));
    assert_eq!(mark.names, [(1, 1, 1), (2, 1, 1), (2, 3, 3), (2, 5, 6)]);
    assert_eq!(gone, [(3, 1, 1)]);
}

#[test]
fn a_mark_of_nothing_is_never_written() {
    let mut one = station(1, Limits::default());
    let nothing = |one: &mut Station| {
        read_inbox(one).unwrap();
        one.mark_read(&me(), &inbox(), []).unwrap();
        assert!(is_all_saved(one));
    };
    nothing(&mut one);
    let sent = post(&mut one, NOW, mail());
    let _ = news_of(&mut one, read_inbox);
    nothing(&mut one);
    let _ = news_of(&mut one, |one| one.retire([sent.id]));
    nothing(&mut one);
    one.mark_read(&me(), &inbox(), [sent.id]).unwrap();
    nothing(&mut one);
}

const STATIONS: usize = 4;

#[derive(Clone, Debug)]
enum Event {
    Send(usize, u8),
    /// Any live message, whoever sent it and whoever read it.
    Retire(usize, Index),
    /// One message of the mailbox, or all.
    Mark(usize, u8, u8, Option<Index>),
    /// All it wrote and heard in one entry. Its news is then there for the others.
    Save(usize),
    /// Any past news of anybody, whole.
    Hear(usize, Index),
    /// A whole answer to its beacon, from the station so many further on.
    Ask(usize, usize),
}

fn event() -> impl Strategy<Value = Event> {
    let at = || 0..STATIONS;
    let pick = any::<Index>;
    let one = prop::option::of(pick());
    prop_oneof![
        5 => (at(), 0..2u8).prop_map(|(at, to)| Event::Send(at, to)),
        4 => (at(), pick()).prop_map(|(at, pick)| Event::Retire(at, pick)),
        6 => (at(), 0..2u8, 0..2u8, one).prop_map(|(at, by, to, one)| Event::Mark(at, by, to, one)),
        4 => at().prop_map(Event::Save),
        12 => (at(), pick()).prop_map(|(at, pick)| Event::Hear(at, pick)),
        1 => (at(), 1..STATIONS).prop_map(|(at, gap)| Event::Ask(at, gap)),
    ]
}

/// A mark that was written.
struct Written {
    dot: Dot,
    by: u8,
    to: u8,
    /// What its reader had read of the mailbox, by the marks that its writer had heard.
    read: BTreeSet<MessageId>,
    /// What was gone there.
    gone: BTreeSet<MessageId>,
    /// What it names, once news has spelled it.
    names: BTreeSet<MessageId>,
}

struct World {
    stations: Vec<Station>,
    /// The mailbox of each message.
    sent: BTreeMap<MessageId, u8>,
    marks: Vec<Written>,
    /// What each reader has read, by the names in the marks that each station has heard.
    heard: [BTreeSet<(u8, MessageId)>; STATIONS],
    /// Whole news, each of one save.
    news: Vec<Delta>,
}

impl World {
    fn new() -> Self {
        let stations = (1..=STATIONS as u32).map(|id| station(id, Limits::default()));
        Self {
            stations: stations.collect(),
            sent: BTreeMap::new(),
            marks: Vec::new(),
            heard: Default::default(),
            news: Vec::new(),
        }
    }

    fn known_read(&self, at: usize, by: u8, to: u8) -> BTreeSet<MessageId> {
        let heard = self.heard[at].iter();
        let here = heard.filter(|(reader, id)| *reader == by && self.sent[id] == to);
        here.map(|&(_, id)| id).collect()
    }

    fn written(&self, at: Dot) -> &Written {
        self.marks.iter().find(|mark| mark.dot == at).unwrap()
    }

    fn mark(&mut self, at: usize, by: u8, to: u8, one: Option<Index>) {
        let mut read = self.known_read(at, by, to);
        let (station, me, inbox) = (&mut self.stations[at], reader(by), mailbox(to));
        let held = ids(station.board(), Query::mailbox(&inbox));
        let picked = match one {
            Some(_) if held.is_empty() => return,
            Some(pick) => vec![*pick.get(&held)],
            None => held,
        };
        let gone = |id: &MessageId| {
            let board = station.board();
            board.seen().contains(id.dot()) && board.message(*id).is_none()
        };
        let gone = self.sent.keys().copied().filter(gone).collect();
        let own = station.id().get();
        let latest = station.board().seen().latest(own);
        if one.is_some() {
            let picked = picked.iter().copied();
            station.mark_read(&me, &inbox, picked).unwrap();
        } else {
            station.mark_all_read(&me, &inbox).unwrap();
        }
        let written = station.board().seen().latest(own);
        let written = written.filter(|_| written != latest);
        assert_eq!(
            written.is_some(),
            picked.iter().any(|id| !read.contains(id))
        );
        if let Some(dot) = written {
            read.extend(picked);
            self.heard[at].extend(read.iter().map(|&id| (by, id)));
            self.marks.push(Written {
                dot,
                by,
                to,
                read,
                gone,
                names: BTreeSet::new(),
            });
        }
    }

    fn send(&mut self, at: usize, to: u8) -> MessageId {
        let mail = draft(mailbox(to).as_str(), b"");
        let id = self.stations[at].send(NOW, mail).unwrap().id;
        let _ = self.sent.insert(id, to);
        id
    }

    fn hear(&mut self, at: usize, news: &Delta) {
        hear(&mut self.stations[at], news);
        for mark in spelled(news).0 {
            let by = self.written(mark.at).by;
            let names = mark.names.into_iter().flat_map(ids_in);
            self.heard[at].extend(names.map(|id| (by, id)));
        }
    }

    /// Returns the news, if there is any. A mark names what was read and nothing else, leaves out only
    /// what is gone, and needs each run. What news ends is gone. Where that is an older mark of the same
    /// reader and mailbox, so is all that it named and the new one does not.
    fn save(&mut self, at: usize) -> Option<Delta> {
        let news = save(&mut self.stations[at]);
        let board = self.stations[at].board();
        let (marks, gone) = spelled(&news);
        let gone: BTreeSet<_> = gone.into_iter().flat_map(ids_in).collect();
        assert!(gone.iter().all(|id| board.message(*id).is_none()));
        for mark in marks {
            let written = self.written(mark.at);
            assert_eq!(mark.reader, reader(written.by));
            assert_eq!(mark.mailbox, mailbox(written.to));
            assert!(!mark.names.is_empty());
            let is_gone = |id| written.gone.contains(&id);
            assert!(!mark.names.iter().any(|&run| ids_in(run).all(is_gone)));
            let names: BTreeSet<_> = mark.names.into_iter().flat_map(ids_in).collect();
            assert!(names.is_subset(&written.read));
            assert!(written.read.difference(&names).copied().all(is_gone));
            let same = |old: &&Written| (old.by, old.to) == (written.by, written.to);
            for old in self.marks.iter().filter(same) {
                if gone.iter().any(|id| id.dot() == old.dot) {
                    assert!(old.names.difference(&names).all(|id| gone.contains(id)));
                }
            }
            let mut marks = self.marks.iter_mut();
            marks.find(|old| old.dot == mark.at).unwrap().names = names;
        }
        if news.is_empty() {
            return None;
        }
        self.news.push(news.clone());
        Some(news)
    }

    /// Mail is read exactly where its reader read it, by the marks that this station has heard.
    fn check(&self, at: usize) {
        let board = self.stations[at].board();
        for (by, to) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            let held = ids(board, Query::mailbox(&mailbox(to)));
            let one_by_one = held.into_iter();
            let one_by_one = one_by_one.filter(|id| board.has_read(&reader(by), *id));
            let read = ids(board, Query::mailbox(&mailbox(to)).read_by(&reader(by)));
            assert!(one_by_one.eq(read.iter().copied()));
            let mut known = self.known_read(at, by, to);
            known.retain(|id| board.message(*id).is_some());
            assert_eq!(
                BTreeSet::from_iter(read),
                known,
                "{} at {}",
                reader(by),
                at + 1
            );
        }
    }

    fn act(&mut self, event: &Event) {
        let at = match event {
            Event::Send(at, to) => {
                let _ = self.send(*at, *to);
                at
            }
            Event::Retire(at, pick) => {
                let live = ids(self.stations[*at].board(), Query::all());
                if !live.is_empty() {
                    self.stations[*at].retire([*pick.get(&live)]).unwrap();
                }
                at
            }
            Event::Mark(at, by, to, one) => {
                self.mark(*at, *by, *to, *one);
                at
            }
            Event::Save(at) => {
                let _ = self.save(*at);
                at
            }
            Event::Hear(at, pick) => {
                if !self.news.is_empty() {
                    let news = pick.get(&self.news).clone();
                    self.hear(*at, &news);
                }
                at
            }
            Event::Ask(at, gap) => {
                self.ask(*at, (at + gap) % STATIONS);
                at
            }
        };
        self.check(*at);
    }

    fn ask(&mut self, to: usize, from: usize) {
        let _ = [to, from].map(|at| self.save(at));
        let beacon = self.stations[to].saved().unwrap().beacon();
        let owed = self.stations[from].saved().unwrap().owed(&beacon).unwrap();
        hear(&mut self.stations[to], &owed);
        let told = self.heard[from].clone();
        self.heard[to].extend(told);
    }
}

proptest! {
    /// Whoever has heard a mark has all that it says, whatever order the changes came in.
    #[test]
    fn mail_once_read_stays_read_wherever_a_mark_is_known(
        events in prop::collection::vec(event(), 0..120),
    ) {
        let mut world = World::new();
        events.iter().for_each(|event| world.act(event));
        for (to, from) in (1..STATIONS).map(|at| (0, at)).chain((1..STATIONS).map(|at| (at, 0))) {
            world.ask(to, from);
            world.check(to);
        }
        let boards = world.stations.iter().map(|station| shared(station.board()));
        prop_assert_eq!(boards.collect::<BTreeSet<_>>().len(), 1);
    }
}
