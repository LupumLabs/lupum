//! Named cases: each is a way a mailbox has lost, revived, or stranded a message.

mod support;

use std::num::NonZeroUsize;

use fora::{
    Board, Delta, Draft, Frame, Glance, Journal, Limit, Limits, MessageId, Preview, Query, Refusal,
    Reply, RestoreError, Station, Subject, ThreadId, Unread,
};
use support::*;

fn pair() -> (Station, Station) {
    (station(1, Limits::default()), station(2, Limits::default()))
}

#[test]
fn a_retired_message_stays_retired_and_a_concurrent_one_survives() {
    let (mut a, mut b) = pair();
    let old = a.send(NOW, draft("inbox", b"old")).unwrap();
    let _ = b.absorb(NOW, &old.delta).unwrap();
    let new = a.send(NOW, draft("inbox", b"new")).unwrap();
    let ack = b.retire([old.id]).unwrap();

    // Every delta again, late and out of order, on both sides.
    for delta in [&ack, &new.delta, &old.delta, &ack, &old.delta] {
        let _ = a.absorb(NOW, delta).unwrap();
        let _ = b.absorb(NOW, delta).unwrap();
    }
    assert_eq!(ids(a.board(), &Query::all()), [new.id]);
    assert_eq!(a.board(), b.board());
    // A retried acknowledgement says nothing new.
    assert!(b.retire([old.id]).unwrap().is_empty());
}

/// Acknowledging blind would destroy the message in flight.
#[test]
fn an_unseen_message_cannot_be_retired() {
    let (mut a, mut b) = pair();
    let sent = a.send(NOW, draft("inbox", b"in flight")).unwrap();
    assert_eq!(b.retire([sent.id]), Err(Refusal::Unknown(sent.id)));
    assert_eq!(b.absorb(NOW, &sent.delta).unwrap().arrived, [sent.id]);
}

/// A snapshot is not a datagram, and one large reply is several.
#[test]
fn state_larger_than_a_frame_persists_and_repairs() {
    let (mut a, mut b) = pair();
    let body = vec![7; a.board().limits().max_payload_bytes];
    for _ in 0..40 {
        let _ = a.send(NOW, draft("inbox", &body)).unwrap();
    }
    let snapshot = a.board().snapshot();
    assert!(snapshot.len() > a.board().limits().max_frame_bytes);
    assert_eq!(
        &Board::restore(Limits::default(), &snapshot).unwrap(),
        a.board()
    );

    repair(&mut b, &a);
    assert_eq!(a.board(), b.board());
}

/// Causal order must outlive the messages that established it.
#[test]
fn the_clock_survives_an_empty_mailbox() {
    let mut a = station(1, Limits::default());
    let sent = a.send(NOW, draft("inbox", b"late")).unwrap();
    let _ = a.retire([sent.id]).unwrap();
    let mut a = Station::restore(a.id(), Limits::default(), &a.board().snapshot()).unwrap();
    assert!(a.board().is_empty());
    let next = a.send(0, draft("inbox", b"next")).unwrap();
    assert!(next.stamp > sent.stamp);
    assert_ne!(next.id, sent.id);
    assert!(!a.board().is_empty());
}

/// The horizon is a station's own, and so is the print that covers it.
#[test]
fn boards_agree_on_what_they_share_under_different_horizons() {
    let limits = Limits::default();
    let [mut a, mut b, mut c] = [1, 2, 3].map(|id| station(id, limits));
    let body = vec![0; limits.max_payload_bytes];
    let first = a.send(NOW, draft("inbox", &body)).unwrap();
    let _ = b.absorb(NOW, &first.delta).unwrap();
    let _ = a.send(NOW + 1, draft("inbox", &body)).unwrap();
    // Every frame of a reply carries the whole horizon, and here only one arrives.
    let reply = a.board().owed(&c.board().beacon()).frames(&limits);
    assert_eq!(reply.len(), 2);
    let _ = c.absorb(NOW, &decode(&reply[0], &limits)).unwrap();
    assert_eq!(ids(c.board(), &Query::all()), [first.id]);
    assert_ne!(b.board().snapshot(), c.board().snapshot());
    assert_eq!(shared(b.board()), shared(c.board()));
}

/// Two processes over one snapshot mint the same identity twice.
#[test]
fn a_twice_minted_identity_is_reported_on_every_path() {
    let limits = Limits::default();
    let snapshot = station(1, limits).board().snapshot();
    let twin = || Station::restore(1.try_into().unwrap(), limits, &snapshot).unwrap();
    let (mut cli, mut daemon) = (twin(), twin());
    let one = cli.send(NOW, draft("inbox", b"one")).unwrap();
    let two = daemon.send(NOW, draft("inbox", b"two")).unwrap();
    assert_eq!(one.id, two.id);

    let (mut b, mut c) = (station(2, limits), station(3, limits));
    let _ = b.absorb(NOW, &one.delta).unwrap();
    let _ = c.absorb(NOW, &two.delta).unwrap();
    let conflict = Refusal::Conflict(one.id.dot());
    assert_eq!(b.absorb(NOW, &two.delta), Err(conflict));
    let both = [one.delta.clone(), two.delta.clone()];
    assert_eq!(Delta::join(both.clone()), Err(conflict));
    let journal = both.each_ref().map(Journal::entry);
    let back = replay(1.try_into().unwrap(), limits, &snapshot, &journal);
    assert_eq!(back, Err(conflict.into()));
    // Contexts agree, yet the digests do not: repair finds it with no record on the wire.
    assert_eq!(b.board().seen(), c.board().seen());
    let owed = c.board().owed(&b.board().beacon());
    assert!(!owed.is_empty());
    assert_eq!(b.absorb(NOW, &owed), Err(conflict));
    // Retiring the identity settles both sides.
    let ack = b.retire([one.id]).unwrap();
    let _ = c.absorb(NOW, &ack).unwrap();
    assert_eq!(shared(b.board()), shared(c.board()));
    assert!(Delta::join(both.into_iter().chain([ack])).is_ok());
}

#[test]
fn a_rolled_back_station_is_told_and_recovers_under_a_fresh_id() {
    let (mut a, mut b) = pair();
    let stale = a.board().snapshot();
    let sent = a.send(NOW, draft("inbox", b"shipped")).unwrap();
    let _ = b.absorb(NOW, &sent.delta).unwrap();

    let mut lost = Station::restore(a.id(), Limits::default(), &stale).unwrap();
    let owed = b.board().owed(&lost.board().beacon());
    assert_eq!(
        lost.absorb(NOW, &owed),
        Err(Refusal::Unminted(sent.id.dot()))
    );

    let mut fresh = Station::restore(7.try_into().unwrap(), Limits::default(), &stale).unwrap();
    repair(&mut fresh, &b);
    assert_eq!(ids(fresh.board(), &Query::all()), [sent.id]);
}

/// A claim without its record is absorbed even where the record is unknown, and changes nothing.
/// A twin's write may arrive under that identity later. The snapshot then holds what the claim
/// contradicts, and the journal still holds the claim.
#[test]
fn a_withheld_claim_does_not_clash_with_a_later_snapshot() {
    let limits = Limits::default();
    let (mut a, mut b) = pair();
    let one = a.send(NOW, draft("inbox", b"one")).unwrap();
    let brief = a.send(NOW, draft("inbox", b"brief")).unwrap();
    repair(&mut b, &a);
    let _ = a.retire([brief.id]).unwrap();
    let meant_for_b = a.board().owed(&b.board().beacon());
    let twin = station(1, limits).send(NOW, draft("inbox", b"twin"));
    let twin = twin.unwrap();
    assert_eq!(one.id, twin.id);

    let mut c = station(3, limits);
    let mut snapshots = vec![c.board().snapshot()];
    for delta in [&meant_for_b, &twin.delta] {
        let _ = c.absorb(NOW, delta).unwrap();
        snapshots.push(c.board().snapshot());
    }
    let clash = Err(Refusal::Conflict(one.id.dot()));
    assert_eq!(c.absorb(NOW, &meant_for_b), clash);
    let journal = [&meant_for_b, &twin.delta].map(Journal::entry);
    for snapshot in &snapshots {
        let back = replay(c.id(), limits, snapshot, &journal);
        assert_eq!(back.as_ref(), Ok(&c));
        assert_eq!(glance(snapshot, &journal.concat()), [twin.id]);
    }
}

#[test]
fn what_is_left_of_a_journal_guards_a_write_missing_from_it() {
    let limits = Limits::default();
    let (mut a, mut b) = pair();
    let before = a.board().snapshot();
    let sent = [(); 3].map(|()| a.send(NOW, draft("inbox", b"mine")).unwrap());
    let [first, second, third] = sent.each_ref().map(|sent| Journal::entry(&sent.delta));
    let recover = |journal: &[&Vec<u8>]| replay(a.id(), limits, &before, journal);

    // Missing before another of the same station, it leaves a gap, and peers bring it back.
    let mut back = recover(&[&first, &third]).unwrap();
    let next = back.send(NOW, draft("inbox", b"next")).unwrap();
    assert!(sent.iter().all(|sent| sent.id != next.id));
    let absorbed = back.absorb(NOW, &sent[1].delta).unwrap();
    assert_eq!(absorbed.arrived, [sent[1].id]);

    // Missing from the end, it shows only if news names it, even news that did not last.
    repair(&mut b, &a);
    let (me, pin) = (address("me"), label("pin"));
    let on = Subject::Thread(ThreadId::new(sent[2].id));
    let label = b.label(&me, &on, &pin).unwrap();
    let pinned = Journal::entry(&label);
    let unpinned = Journal::entry(&b.unlabel(&me, &on, &pin).unwrap());
    assert!(recover(&[&first, &second, &third, &pinned, &unpinned]).is_ok());
    let lost = Err(Refusal::Unminted(sent[2].id.dot()).into());
    assert_eq!(recover(&[&first, &second, &pinned]), lost);
    assert_eq!(recover(&[&first, &second, &pinned, &unpinned]), lost);

    // The same if the snapshot named it, and the journal drops that.
    let mut c = station(3, limits);
    let _ = c.absorb(NOW, &label).unwrap();
    let naming = c.board().snapshot();
    assert_eq!(Station::restore(a.id(), limits, &naming), lost);
    assert_eq!(replay(a.id(), limits, &naming, &[&unpinned]), lost);
}

/// A board takes a claim it has no room for if that write was already retired. So must a replay.
#[test]
fn a_replay_admits_what_the_board_did_and_no_more() {
    let tight = Limits {
        max_payload_bytes: 4,
        ..Limits::default()
    };
    let mut a = station(1, Limits::default());
    let [old, new] = [(); 2].map(|()| a.send(NOW, draft("inbox", b"too long")).unwrap());
    let retired = a.retire([old.id]).unwrap();
    let mut b = station(2, tight);
    let before = b.board().snapshot();
    for delta in [&retired, &old.delta] {
        let _ = b.absorb(NOW, delta).unwrap();
    }
    let refused = b.absorb(NOW, &new.delta).unwrap_err();
    let journal = [&retired, &old.delta, &new.delta].map(Journal::entry);
    let recover = |journal: &[Vec<u8>]| replay(b.id(), tight, &before, journal);
    assert_eq!(recover(&journal[..2]).as_ref(), Ok(&b));
    assert_eq!(recover(&journal), Err(refused.into()));
}

/// Split into frames, it could be recovered by halves. And no clock is asked for one far ahead.
#[test]
fn a_write_larger_than_a_frame_is_one_entry() {
    let limits = Limits::default();
    let mut a = station(1, limits);
    let before = a.board().snapshot();
    let body = vec![7; limits.max_payload_bytes];
    let batch = (0..4).map(|_| a.send(u64::MAX / 2, draft("inbox", &body)).unwrap().delta);
    let batch = Delta::join(batch.collect::<Vec<_>>()).unwrap();
    let whole = Journal::entry(&batch);
    assert!(whole.len() > limits.max_frame_bytes);
    assert_eq!(replay(a.id(), limits, &before, &[&whole]), Ok(a));
    // Cut short, all of it is as if never written.
    let cut = Journal::read(&whole[..whole.len() - 1]).unwrap();
    assert_eq!(cut.into_iter().count(), 0);
}

/// A host whose store already tells one record from the next needs no journal around them.
#[test]
fn bare_frames_recover_as_a_journal_does() {
    let limits = Limits::default();
    let mut a = station(1, limits);
    let before = a.board().snapshot();
    let kept = a.send(NOW, draft("inbox", b"kept")).unwrap();
    let gone = a.send(NOW, draft("inbox", b"gone")).unwrap();
    let retired = a.retire([gone.id]).unwrap();
    let rows = [&kept.delta, &gone.delta, &retired].map(|delta| delta.frames(&limits).concat());
    let inbox = address("inbox");
    let glance = Glance::new(&before, &rows).unwrap();
    assert_eq!(glance.unread(&inbox, &inbox).count, 1);
    assert_eq!(Station::recover(a.id(), limits, &before, &rows), Ok(a));
}

/// One abandoned mailbox must not stop the rest.
#[test]
fn a_full_mailbox_does_not_hold_back_the_others() {
    let small = Limits {
        max_messages_per_box: 2,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, small), station(2, small));
    for _ in 0..2 {
        let _ = a.send(NOW, draft("dead", b"a")).unwrap();
        let _ = b.send(NOW, draft("dead", b"b")).unwrap();
    }
    let wanted = a.send(NOW, draft("live", b"hello")).unwrap();

    let owed = a.board().owed(&b.board().beacon());
    let before = b.board().clone();
    let full = Refusal::Limit {
        limit: Limit::MessagesPerBox,
        max: 2,
    };
    assert_eq!(b.absorb(NOW, &owed), Err(full));
    assert_eq!(&before, b.board());

    let refused = owed
        .atoms()
        .filter(|atom| b.absorb(NOW, atom).is_err())
        .count();
    assert_eq!(refused, 2);
    assert!(b.board().message(wanted.id).is_some());
    // What was refused is still owed, and fits once there is room.
    let dead = ids(b.board(), &Query::mailbox(address("dead")));
    let _ = b.retire(dead).unwrap();
    repair(&mut b, &a);
    assert_eq!(b.board().len(), 3);
}

/// If its frame did not decode, no atom could get past it, and every beacon would bring it back.
#[test]
fn a_body_past_the_ceiling_does_not_hold_back_its_neighbours() {
    let tight = Limits::default();
    let roomy = Limits {
        max_payload_bytes: 5_000,
        ..tight
    };
    let mut a = station(1, roomy);
    let sent = [&b"first"[..], &[7; 4_500], b"last"]
        .map(|body| a.send(NOW, draft("inbox", body)).unwrap());
    let past = Refusal::Limit {
        limit: Limit::PayloadBytes,
        max: tight.max_payload_bytes,
    };

    let bytes = station(2, tight).board().beacon().encode();
    let Frame::Beacon(beacon) = Frame::decode(&bytes, &roomy).unwrap() else {
        panic!("expected a beacon");
    };
    let shipped = Delta::join(sent.each_ref().map(|sent| sent.delta.clone())).unwrap();
    for delta in [shipped, a.board().owed(&beacon)] {
        let mut b = station(2, tight);
        let [frame] = &delta.frames(&roomy)[..] else {
            panic!("expected one frame");
        };
        let delta = decode(frame, &tight);
        assert_eq!(b.absorb(NOW, &delta), Err(past));
        assert_eq!(b, station(2, tight));
        let refused = delta.atoms().filter_map(|atom| b.absorb(NOW, &atom).err());
        assert_eq!(refused.collect::<Vec<_>>(), [past]);
        assert_eq!(ids(b.board(), &Query::all()), [sent[0].id, sent[2].id]);
    }

    let kept = Board::restore(tight, &a.board().snapshot());
    assert_eq!(kept, Err(RestoreError::Refused(past)));
}

#[test]
fn a_stamp_from_the_far_future_is_refused() {
    let (mut a, mut b) = pair();
    let sound = a.send(NOW, draft("inbox", b"sound")).unwrap();
    let sent = a.send(u64::MAX - 1, draft("inbox", b"2554")).unwrap();
    assert!(matches!(
        b.absorb(NOW, &sent.delta),
        Err(Refusal::Ahead { .. })
    ));
    // It does not hold back the message beside it.
    let owed = a.board().owed(&b.board().beacon());
    let admitted = owed.atoms().filter(|atom| b.absorb(NOW, atom).is_ok());
    assert_eq!(admitted.count(), 1);
    assert_eq!(ids(b.board(), &Query::all()), [sound.id]);
    // Its own clock would pin at the ceiling and stop ordering anything.
    assert_eq!(
        a.send(u64::MAX, draft("inbox", b"")),
        Err(Refusal::Exhausted)
    );
}

#[test]
fn replies_file_under_their_thread_in_any_order_and_after_retirement() {
    let (mut a, mut b) = pair();
    let root = a.send(NOW, draft("inbox", b"root")).unwrap();
    let _ = b.absorb(NOW, &root.delta).unwrap();
    let answer = b.board().query(&Query::all()).entries[0].reply();
    // Read, acknowledge, then answer: the usual agent loop.
    let ack = b.retire([root.id]).unwrap();
    let child = b
        .send(
            NOW,
            Draft {
                reply: Some(answer),
                ..draft("inbox", b"child")
            },
        )
        .unwrap();
    let deeper = Some(Reply {
        parent: child.id,
        ..answer
    });
    let grandchild = b
        .send(
            NOW,
            Draft {
                reply: deeper,
                ..draft("inbox", b"deeper")
            },
        )
        .unwrap();

    let mut c = station(3, Limits::default());
    for delta in [&grandchild.delta, &child.delta, &root.delta, &ack] {
        let _ = c.absorb(NOW, delta).unwrap();
    }
    let thread = ThreadId::new(root.id);
    assert_eq!(
        ids(c.board(), &Query::all().thread(thread)),
        [child.id, grandchild.id]
    );
    assert_eq!(
        ids(c.board(), &Query::all().replies_to(child.id)),
        [grandchild.id]
    );

    let astray = Some(Reply {
        thread: ThreadId::new(child.id),
        parent: grandchild.id,
    });
    assert_eq!(
        c.send(
            NOW,
            Draft {
                reply: astray,
                ..draft("inbox", b"")
            }
        ),
        Err(Refusal::ThreadMismatch(grandchild.id))
    );
}

#[test]
fn a_label_wins_over_a_concurrent_removal_but_dies_with_its_message() {
    let (me, pin) = (address("me"), label("pin"));
    let (mut a, mut b) = pair();
    let sent = a.send(NOW, draft("inbox", b"x")).unwrap();
    let _ = b.absorb(NOW, &sent.delta).unwrap();
    let on = Subject::Message(sent.id);
    let first = a.label(&me, &on, &pin).unwrap();
    assert!(a.label(&me, &on, &pin).unwrap().is_empty());

    // B labels without having seen A's label; A removes only its own.
    let second = b.label(&me, &on, &pin).unwrap();
    let removal = a.unlabel(&me, &on, &pin).unwrap();
    for delta in [&first, &second, &removal] {
        let _ = a.absorb(NOW, delta).unwrap();
        let _ = b.absorb(NOW, delta).unwrap();
    }
    assert_eq!(a.board().labels(&me, &on).collect::<Vec<_>>(), [&pin]);

    // A label may arrive before its message.
    let mut early = station(4, Limits::default());
    let _ = early.absorb(NOW, &second).unwrap();
    let _ = early.absorb(NOW, &sent.delta).unwrap();
    assert_eq!(early.board().labels(&me, &on).count(), 1);

    // B labels again just as A retires; A never hears of that label, yet none is left behind.
    let unseen = b.label(&me, &on, &label("mute")).unwrap();
    let ack = a.retire([sent.id]).unwrap();
    let _ = b.absorb(NOW, &ack).unwrap();
    let _ = a.absorb(NOW, &unseen).unwrap();
    let mut c = station(3, Limits::default());
    for delta in [&unseen, &ack, &second, &first, &sent.delta, &removal] {
        let _ = c.absorb(NOW, delta).unwrap();
    }
    for board in [a.board(), b.board(), c.board()] {
        assert_eq!(board.labels(&me, &on).count(), 0);
        assert_eq!(shared(board), shared(a.board()));
    }
}

/// An answer to an old beacon omits what the beacon claimed to hold. If that was since lost,
/// the omission must not read as a retirement.
#[test]
fn an_answer_to_a_stale_beacon_buries_nothing() {
    let (mut a, mut b) = pair();
    let before = b.board().snapshot();
    let kept = a.send(NOW, draft("inbox", b"kept")).unwrap();
    let dropped = a.send(NOW, draft("inbox", b"dropped")).unwrap();
    repair(&mut b, &a);
    let stale = b.board().beacon();
    let _ = a.retire([dropped.id]).unwrap();

    let mut b = Station::restore(b.id(), Limits::default(), &before).unwrap();
    let absorbed = b.absorb(NOW, &a.board().owed(&stale)).unwrap();
    assert!(absorbed.arrived.is_empty());
    repair(&mut b, &a);
    assert_eq!(ids(b.board(), &Query::all()), [kept.id]);
}

#[test]
fn reading_is_per_reader_and_costs_one_record() {
    let (astra, owner, forum) = (address("astra"), address("owner"), address("forum"));
    let (mut a, mut b) = pair();
    for _ in 0..200 {
        let _ = a.send(NOW, draft("forum", b"post")).unwrap();
    }
    repair(&mut b, &a);
    let marked = a.mark_all_read(&astra, &forum).unwrap();
    assert!(marked.frames(&Limits::default()).concat().len() < 100);
    assert_eq!(a.board().unread(&astra, &forum), 0);
    assert_eq!(a.board().unread(&owner, &forum), 200);
    assert_eq!(a.board().len(), 200);

    // Another device reads three concurrently, then both learn of each other.
    let three = Query::mailbox(forum.clone()).limit(NonZeroUsize::new(3).unwrap());
    let picked = ids(b.board(), &three);
    let some = b.mark_read(&owner, &forum, picked).unwrap();
    let also = b.mark_all_read(&astra, &forum).unwrap();
    for delta in [&some, &also, &marked] {
        let _ = a.absorb(NOW, delta).unwrap();
        let _ = b.absorb(NOW, delta).unwrap();
    }
    assert_eq!(a.board(), b.board());
    assert_eq!(a.board().unread(&owner, &forum), 197);

    // A mark names one mailbox; a message elsewhere is not in it.
    let elsewhere = a.send(NOW, draft("inbox", b"other")).unwrap();
    let refusal = Err(Refusal::Unknown(elsewhere.id));
    assert_eq!(a.mark_read(&owner, &forum, [elsewhere.id]), refusal);

    let late = b.send(NOW, draft("forum", b"new")).unwrap();
    let _ = a.absorb(NOW, &late.delta).unwrap();
    let unread = Query::mailbox(forum.clone()).unread_by(astra.clone());
    assert_eq!(ids(a.board(), &unread), [late.id]);
    let _ = a.forget_read(&astra, &forum).unwrap();
    assert_eq!(a.board().unread(&astra, &forum), 201);
}

/// A label on a topic outlives its messages, and nothing else would tell a restarted host of it.
#[test]
fn thousands_of_forgotten_labels_are_found_and_dropped_in_one_small_frame() {
    const LABELS: usize = 4_000;
    let (me, mute) = (address("me"), label("mute"));
    let (mut a, mut b) = pair();
    for n in 0..LABELS {
        let on = Subject::Topic(topic(&format!("job:{n:04}")));
        let _ = a.label(&me, &on, &mute).unwrap();
    }
    repair(&mut b, &a);
    let before = b.board().snapshot();

    let mut a = Station::restore(a.id(), Limits::default(), &a.board().snapshot()).unwrap();
    assert_eq!(
        (a.board().label_count(), a.board().topics().count()),
        (LABELS, 0)
    );
    let dropped: Vec<_> = tags(a.board())
        .iter()
        .map(|(owner, subject, label)| a.unlabel(owner, subject, label).unwrap())
        .collect();
    assert_eq!((dropped.len(), a.board().label_count()), (LABELS, 0));
    let limits = Limits::default();
    let whole = Delta::join(dropped.clone()).unwrap();
    let [frame] = &whole.frames(&limits)[..] else {
        panic!("expected one frame");
    };
    assert!(frame.len() < 40, "{} bytes", frame.len());
    let _ = b.absorb(NOW, &decode(frame, &limits)).unwrap();
    assert_eq!(shared(b.board()), shared(a.board()));

    // With a neighbour left out each time, every one costs a span of its own.
    let mut b = Station::restore(b.id(), limits, &before).unwrap();
    let scattered = Delta::join(dropped.into_iter().step_by(2)).unwrap();
    let frames = scattered.frames(&limits);
    assert!(frames.len() > 1);
    for frame in &frames {
        let _ = b.absorb(NOW, &decode(frame, &limits)).unwrap();
    }
    assert_eq!(b.board().label_count(), LABELS / 2);
}

/// Until the reader marks again, both marks hold room.
#[test]
fn concurrent_labels_and_marks_count_apart_but_are_named_once() {
    let (me, forum, pin) = (address("me"), address("forum"), label("pin"));
    let (mut a, mut b) = pair();
    let sent = a.send(NOW, draft("forum", b"post")).unwrap();
    let _ = b.absorb(NOW, &sent.delta).unwrap();
    let on = Subject::Thread(ThreadId::new(sent.id));
    for station in [&mut a, &mut b] {
        let _ = station.label(&me, &on, &pin).unwrap();
        let _ = station.mark_all_read(&me, &forum).unwrap();
    }
    repair(&mut a, &b);
    let board = a.board();
    assert_eq!((board.label_count(), board.read_mark_count()), (2, 2));
    assert_eq!(
        board.tagged_subjects().collect::<Vec<_>>(),
        [(&me, &on, &pin)]
    );
    assert_eq!(board.readers().collect::<Vec<_>>(), [(&me, &forum)]);
}

/// The newest by stamp, not the last by identity. A caller may ask for more than there is.
#[test]
fn previews_copy_the_start_of_the_newest_messages_and_no_more() {
    let (mut a, mut b) = pair();
    let inbox = address("inbox");
    let late = a.send(NOW + 2, draft("inbox", "καλή".as_bytes())).unwrap();
    let early = b.send(NOW + 1, draft("inbox", b"brief")).unwrap();
    repair(&mut b, &a);
    let snapshot = b.board().snapshot();
    let peek = |items, bytes| {
        let (unread, previews) =
            Unread::peek_recent(&snapshot, &inbox, &inbox, items, bytes).unwrap();
        assert_eq!(unread.count, 2);
        let head = |preview: Preview| (preview.id, preview.head.into_vec());
        previews.into_iter().map(head).collect::<Vec<_>>()
    };
    assert_eq!(peek(0, 9), []);
    // Three bytes stop inside the second letter.
    assert_eq!(peek(1, 3), [(late.id, "καλή".as_bytes()[..3].to_vec())]);
    let whole = [(late.id, "καλή".into()), (early.id, b"brief".to_vec())];
    assert_eq!(peek(usize::MAX, usize::MAX), whole);
    assert!(Unread::peek_recent(&snapshot[1..], &inbox, &inbox, 1, 1).is_err());
}

/// Each mark steps over what the other covers, so only both together say that nothing is unread.
#[test]
fn a_glance_joins_marks_made_on_two_devices_at_once() {
    let (me, forum) = (address("me"), address("forum"));
    let (mut a, mut b) = pair();
    let [one, two] = [b"one", b"two"].map(|body| a.send(NOW, draft("forum", body)).unwrap().id);
    repair(&mut b, &a);
    let _ = a.mark_read(&me, &forum, [one]).unwrap();
    let _ = b.mark_read(&me, &forum, [two]).unwrap();
    for station in [&a, &b] {
        let glance = Unread::peek(&station.board().snapshot(), &me, &forum).unwrap();
        assert_eq!((glance.count, station.board().unread(&me, &forum)), (1, 1));
    }
    repair(&mut a, &b);
    let glance = Unread::peek(&a.board().snapshot(), &me, &forum).unwrap();
    assert_eq!((glance.count, a.board().unread(&me, &forum)), (0, 0));
}

/// What a passer-by finds unread in the inbox, newest first.
fn glance(snapshot: &[u8], journal: &[u8]) -> Vec<MessageId> {
    let inbox = address("inbox");
    let glance = Glance::new(snapshot, &Journal::read(journal).unwrap()).unwrap();
    let (unread, previews) = glance.recent(&inbox, &inbox, usize::MAX, 0);
    assert_eq!(unread.count, previews.len());
    previews.into_iter().map(|preview| preview.id).collect()
}

/// A snapshot alone would show both old messages to the end.
#[test]
fn a_glance_takes_in_every_entry_of_the_journal() {
    let mut a = station(1, Limits::default());
    let inbox = address("inbox");
    let send = |a: &mut Station| a.send(NOW, draft("inbox", b"news")).unwrap();
    let [old, kept] = [(); 2].map(|()| send(&mut a).id);
    let mut snapshots = vec![a.board().snapshot()];
    let mut journals = vec![Vec::new()];
    let mut after = |a: &Station, delta: &Delta| {
        snapshots.push(a.board().snapshot());
        journals.push([journals.last().unwrap(), &Journal::entry(delta)[..]].concat());
        // Either may be older than the other. Only together do they lack nothing.
        let (snapshot, journal) = (snapshots.last().unwrap(), journals.last().unwrap());
        let seen = glance(&snapshots[0], journal);
        assert!(snapshots.iter().all(|older| glance(older, journal) == seen));
        assert!(journals.iter().all(|older| glance(snapshot, older) == seen));
        seen
    };
    let retired = a.retire([old]).unwrap();
    assert_eq!(after(&a, &retired), [kept]);
    let brief = send(&mut a);
    assert_eq!(after(&a, &brief.delta), [brief.id, kept]);
    let last = send(&mut a);
    assert_eq!(after(&a, &last.delta), [last.id, brief.id, kept]);
    let retired = a.retire([brief.id]).unwrap();
    assert_eq!(after(&a, &retired), [last.id, kept]);
    let read = a.mark_all_read(&inbox, &inbox).unwrap();
    assert_eq!(after(&a, &read), []);
}

/// Station 3 minted 3:2 twice, for a label and for a message. The label went with what it was on,
/// so the message came too late. Nothing in the journal says that the label went.
#[test]
fn a_glance_does_not_show_a_write_whose_identity_a_label_had() {
    let limits = Limits::default();
    let news = |station: &mut Station| station.send(NOW, draft("inbox", b"news")).unwrap();
    let (mut held, mut twin) = (station(3, limits), station(3, limits));
    let first = news(&mut held);
    let on = Subject::Message(first.id);
    let label = held.label(&address("me"), &on, &label("pin")).unwrap();
    let _ = news(&mut twin);
    let late = news(&mut twin);
    let retired = twin.retire([first.id]).unwrap();

    let mut c = station(4, limits);
    let before = c.board().snapshot();
    let deltas = [&first.delta, &label, &retired, &late.delta];
    for delta in deltas {
        let _ = c.absorb(NOW, delta).unwrap();
    }
    assert!(c.board().is_empty() && c.board().seen().contains(late.id.dot()));
    let journal = deltas.map(Journal::entry);
    assert_eq!(replay(c.id(), limits, &before, &journal), Ok(c));
    assert_eq!(glance(&before, &journal.concat()), []);
}

/// A passer-by cannot know what limits the board was kept under.
#[test]
fn a_glance_needs_no_limits_and_refuses_what_is_not_a_snapshot() {
    let roomy = Limits {
        max_payload_bytes: 100_000,
        max_frame_bytes: 120_000,
        ..Limits::default()
    };
    let mut a = station(1, roomy);
    let before = a.board().snapshot();
    let sent = a.send(NOW, draft("inbox", &[b'x'; 100_000])).unwrap();
    assert_eq!(glance(&before, &Journal::entry(&sent.delta)), [sent.id]);
    let (snapshot, inbox) = (a.board().snapshot(), address("inbox"));
    assert!(Board::restore(Limits::default(), &snapshot).is_err());
    let glance = Unread::peek(&snapshot, &inbox, &inbox).unwrap();
    assert_eq!((glance.count, glance.topics.len()), (1, 1));

    let nobody = address("nobody");
    assert_eq!(
        Unread::peek(&snapshot, &nobody, &nobody).unwrap(),
        Unread::default()
    );
    assert!(Unread::peek(&snapshot[..snapshot.len() - 1], &inbox, &inbox).is_err());
    for frame in sent.delta.frames(&roomy) {
        assert!(Unread::peek(&frame, &inbox, &inbox).is_err());
        assert!(Glance::new(&frame, &Journal::default()).is_err());
    }
}

#[test]
fn a_beacon_with_too_many_gaps_still_fits_a_frame() {
    let mut limits = Limits {
        max_stations: 64,
        max_payload_bytes: 64,
        ..Limits::default()
    };
    limits.max_frame_bytes = 1;
    limits.max_frame_bytes = Station::new(1.try_into().unwrap(), limits)
        .unwrap_err()
        .required;
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let sent: Vec<_> = (0..400)
        .map(|_| a.send(NOW, draft("inbox", b"x")).unwrap())
        .collect();
    for sent in sent.iter().skip(1).step_by(2) {
        let _ = b.absorb(NOW, &sent.delta).unwrap();
    }
    assert_eq!(b.board().seen().exceptions_len(), 200);
    assert!(b.board().beacon().encode().len() <= limits.max_frame_bytes);
    // What the beacon leaves out is still news to a peer that lacks it.
    let crowded = b.board().beacon();
    let mut twin = station(3, limits);
    assert!(twin.board().lags(&crowded));
    repair(&mut twin, &b);

    // Agreement ends the exchange, or two such peers would trade beacons forever.
    assert_eq!(shared(b.board()), shared(twin.board()));
    assert!(!twin.board().lags(&crowded));
    assert!(twin.board().owed(&crowded).is_empty());

    // Agreeing on what was seen is not enough: one of them retires a message past the gap.
    let _ = twin.retire([sent[3].id]).unwrap();
    assert!(twin.board().lags(&crowded));
    repair(&mut b, &twin);
    assert_eq!(shared(b.board()), shared(twin.board()));

    repair(&mut b, &a);
    repair(&mut a, &b);
    assert_eq!(shared(a.board()), shared(b.board()));
}

/// `Entry::reply` stays valid, even when nothing here can confirm the thread any more.
#[test]
fn a_saved_reply_outlives_its_parent_before_the_root_arrives() {
    let (mut a, mut b) = pair();
    let root = a.send(NOW, draft("inbox", b"root")).unwrap();
    let child = Draft {
        reply: Some(a.board().query(&Query::all()).entries[0].reply()),
        ..draft("inbox", b"child")
    };
    let child = a.send(NOW, child).unwrap();

    let _ = b.absorb(NOW, &child.delta).unwrap();
    let saved = b.board().query(&Query::all()).entries[0].reply();
    let _ = b.retire([child.id]).unwrap();
    let answer = Draft {
        reply: Some(saved),
        ..draft("inbox", b"answer")
    };
    let answer = b.send(NOW, answer).unwrap();
    let _ = b.absorb(NOW, &root.delta).unwrap();
    let thread = Query::all().thread(ThreadId::new(root.id));
    assert_eq!(ids(b.board(), &thread), [root.id, answer.id]);
}

/// A retired parent cannot vouch for the thread a reply names.
#[test]
fn a_reply_cannot_name_a_write_its_station_has_yet_to_make() {
    let (mut a, _) = pair();
    let parent = a.send(NOW, draft("inbox", b"parent")).unwrap();
    let _ = a.retire([parent.id]).unwrap();
    // The next identity this station will mint, so the reply would name itself.
    let unminted: MessageId = "1:2".parse().unwrap();
    let reply = |root| Draft {
        reply: Some(Reply {
            thread: ThreadId::new(root),
            parent: parent.id,
        }),
        ..draft("inbox", b"reply")
    };
    assert_eq!(
        a.send(NOW, reply(unminted)),
        Err(Refusal::Unknown(unminted))
    );
    let sent = a.send(NOW, reply(parent.id)).unwrap();
    for frame in sent.delta.frames(&Limits::default()) {
        assert_eq!(decode(&frame, &Limits::default()), sent.delta);
    }
    assert!(Board::restore(Limits::default(), &a.board().snapshot()).is_ok());
}

/// Learning only that a message was retired still means having learned of it.
#[test]
fn a_reply_sorts_after_a_parent_its_author_saw_only_retired() {
    let (mut a, mut b) = pair();
    let parent = a.send(NOW, draft("inbox", b"parent")).unwrap();
    let saved = a.board().query(&Query::all()).entries[0].reply();
    let retired = a.retire([parent.id]).unwrap();
    let owed = a.board().owed(&b.board().beacon());
    let atom = owed.atoms().next().unwrap();
    for news in [retired, owed, atom] {
        b = station(2, Limits::default());
        for frame in news.frames(&Limits::default()) {
            let _ = b.absorb(NOW, &decode(&frame, &Limits::default())).unwrap();
        }
        let reply = Draft {
            reply: Some(saved),
            ..draft("inbox", b"reply")
        };
        let reply = b.send(NOW - 500, reply).unwrap();
        assert!(reply.stamp > parent.stamp);

        // A third board may hold both before it hears of the retirement.
        let mut c = station(3, Limits::default());
        let _ = c.absorb(NOW, &reply.delta).unwrap();
        let _ = c.absorb(NOW, &parent.delta).unwrap();
        assert_eq!(ids(c.board(), &Query::all()), [parent.id, reply.id]);
    }
}

/// A peer's mark, label, or reply can name a lost write before the write itself returns.
#[test]
fn any_mention_of_a_lost_write_reveals_a_rollback() {
    let (inbox, me) = (address("inbox"), address("owner"));
    let (mut a, mut b) = pair();
    let before = a.board().snapshot();
    let lost = a.send(NOW, draft("inbox", b"lost")).unwrap();
    let _ = b.absorb(NOW, &lost.delta).unwrap();
    let answer = b.board().query(&Query::all()).entries[0].reply();
    let reply = Draft {
        reply: Some(answer),
        ..draft("inbox", b"reply")
    };
    let mut mentions = vec![
        b.mark_all_read(&me, &inbox).unwrap(),
        b.label(&me, &Subject::Message(lost.id), &label("pin"))
            .unwrap(),
        b.label(&me, &Subject::Thread(answer.thread), &label("pin"))
            .unwrap(),
        b.send(NOW, reply).unwrap().delta,
    ];
    // Named as a parent alone.
    let thread = ThreadId::new(b.send(NOW, draft("inbox", b"root")).unwrap().id);
    let _ = b.retire([lost.id]).unwrap();
    let parent = lost.id;
    let astray = Draft {
        reply: Some(Reply { thread, parent }),
        ..draft("inbox", b"astray")
    };
    mentions.push(b.send(NOW, astray).unwrap().delta);
    for mention in &mentions {
        let mut a = Station::restore(a.id(), Limits::default(), &before).unwrap();
        assert_eq!(
            a.absorb(NOW, mention),
            Err(Refusal::Unminted(lost.id.dot()))
        );
        assert_eq!(a.board().snapshot(), before);

        // Nor may the old id resume over a board that names it so.
        let mut c = station(3, Limits::default());
        let _ = c.absorb(NOW, mention).unwrap();
        let resumed = Station::restore(a.id(), Limits::default(), &c.board().snapshot());
        assert_eq!(resumed, Err(Refusal::Unminted(lost.id.dot()).into()));
    }
}

/// Nothing live differs, yet the retirement is still news.
#[test]
fn a_board_lags_a_peer_that_saw_more_even_if_nothing_survives() {
    let (mut a, b) = pair();
    let sent = a.send(NOW, draft("inbox", b"brief")).unwrap();
    let _ = a.retire([sent.id]).unwrap();
    assert!(b.board().lags(&a.board().beacon()));
    assert!(!a.board().lags(&b.board().beacon()));
}

#[test]
fn a_station_past_the_ceiling_is_refused() {
    let limits = Limits {
        max_stations: 1,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let _ = a.send(NOW, draft("inbox", b"mine")).unwrap();
    let sent = b.send(NOW, draft("inbox", b"theirs")).unwrap();
    let before = a.board().clone();
    let refusal = Refusal::Limit {
        limit: Limit::Stations,
        max: 1,
    };
    assert_eq!(a.absorb(NOW, &sent.delta), Err(refusal));
    assert_eq!(*a.board(), before);
}

#[test]
fn contradictory_limits_are_refused_at_the_door() {
    let limits = Limits {
        max_payload_bytes: 60_000,
        ..Limits::default()
    };
    let error = Station::new(1.try_into().unwrap(), limits).unwrap_err();
    let fixed = Limits {
        max_frame_bytes: error.required,
        ..limits
    };
    let mut a = station(1, fixed);
    // The largest admissible message, in the worst position, fits exactly one frame.
    let long = "n".repeat(fora::MAX_NAME_BYTES);
    let first = a.send(NOW, draft("inbox", b"")).unwrap();
    let largest = Draft {
        to: address(&long),
        from: address(&long),
        topic: topic(&long),
        reply: Some(Reply {
            thread: ThreadId::new(first.id),
            parent: first.id,
        }),
        body: vec![0; fixed.max_payload_bytes],
    };
    let sent = a.send(NOW, largest.clone()).unwrap();
    let frames = sent.delta.frames(&fixed);
    assert_eq!(frames.len(), 1);
    assert!(matches!(
        Frame::decode(&frames[0], &fixed),
        Ok(Frame::Delta(_))
    ));

    let over = Draft {
        body: vec![0; fixed.max_payload_bytes + 1],
        ..largest
    };
    let refused = Refusal::Limit {
        limit: Limit::PayloadBytes,
        max: fixed.max_payload_bytes,
    };
    assert_eq!(a.send(NOW, over), Err(refused));
}

/// A mark takes in what the one it replaces had read, even of mail that has yet to come here.
#[test]
fn a_mark_keeps_what_another_device_read() {
    let (me, inbox) = (address("me"), address("inbox"));
    let (mut a, mut b) = pair();
    let read = b.send(NOW, draft("inbox", b"read there")).unwrap();
    let mark = b.mark_all_read(&me, &inbox).unwrap();
    let _ = a.absorb(NOW, &mark).unwrap();
    let _ = a.send(NOW, draft("inbox", b"read here")).unwrap();
    let _ = a.mark_all_read(&me, &inbox).unwrap();
    let _ = a.absorb(NOW, &read.delta).unwrap();
    assert_eq!((a.board().len(), a.board().unread(&me, &inbox)), (2, 0));
}

/// Oldest first, so none is refused over a gap that a later one fills.
#[test]
fn atoms_come_in_order() {
    let strict = Limits {
        max_context_exceptions: 0,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, strict), station(2, strict));
    let sent = [(); 3].map(|()| a.send(NOW, draft("inbox", b"x")).unwrap());
    let _ = a.retire([sent[1].id]).unwrap();
    for atom in a.board().owed(&b.board().beacon()).atoms() {
        let _ = b.absorb(NOW, &atom).unwrap();
    }
    assert_eq!(shared(b.board()), shared(a.board()));
}

/// To lower one is to refuse a board that was kept under it.
#[test]
fn the_default_ceilings_stay_and_leave_room_for_a_beacon() {
    let limits = Limits::default();
    let mail = (limits.max_boxes, limits.max_messages_per_box);
    let labels = (limits.max_labels_per_message, limits.max_total_labels);
    let marks = (limits.max_read_marks, limits.max_read_runs);
    assert_eq!((mail, labels), ((256, 512), (16, 8_192)));
    assert_eq!((limits.max_total_messages, marks), (4_096, (1_024, 1_024)));
    let seen = (limits.max_stations, limits.max_context_exceptions);
    assert_eq!((seen, limits.max_payload_bytes), ((256, 4_096), 4_096));
    assert_eq!(
        (limits.max_frame_bytes, limits.max_lead),
        (8_192, 300_000_000_000)
    );

    let crowd = Limits {
        max_stations: 1_000,
        ..limits
    };
    assert!(Station::new(1.try_into().unwrap(), crowd).is_err());
}
