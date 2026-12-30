//! Named cases: each is a way a mailbox has lost, revived, or stranded a message.

mod support;

use std::collections::BTreeSet;
use std::iter;
use std::num::NonZeroU32;

use fora::{
    Board, BoardId, Delta, Dot, Draft, Frame, Glance, Journal, Label, Limit, Limits, LimitsError,
    Message, MessageId, Query, Refusal, Reply, RestoreError, Station, Subject, ThreadId,
};
use support::*;

fn pair() -> (Station, Station) {
    (station(1, Limits::default()), station(2, Limits::default()))
}

#[test]
fn a_retired_message_stays_retired_and_a_concurrent_one_survives() {
    let (mut a, mut b) = pair();
    let old = post(&mut a, NOW, draft("inbox", b"old"));
    let _ = b.absorb(NOW, &old.delta).unwrap();
    let new = post(&mut a, NOW, draft("inbox", b"new"));
    let ack = news_of(&mut b, |b| b.retire([old.id]));

    // Every delta again, late and out of order, on both sides.
    for delta in [&ack, &new.delta, &old.delta, &ack, &old.delta] {
        let _ = a.absorb(NOW, delta).unwrap();
        let _ = b.absorb(NOW, delta).unwrap();
    }
    assert_eq!(ids(a.board(), Query::all()), [new.id]);
    assert_eq!(a.board(), b.board());
    // A retried acknowledgement says nothing new.
    assert!(news_of(&mut b, |b| b.retire([old.id])).is_empty());
}

/// Acknowledging blind would destroy the message in flight.
#[test]
fn an_unseen_message_cannot_be_retired() {
    let (mut a, mut b) = pair();
    let sent = post(&mut a, NOW, draft("inbox", b"in flight"));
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
        &Board::restore(BoardId::ZERO, &snapshot, &Limits::default()).unwrap(),
        a.board()
    );

    repair(&mut b, &mut a);
    assert_eq!(a.board(), b.board());
}

/// Lets `to` hear `from` out in rounds of `most` frames, each answering a fresh beacon, for one turn
/// through the dots. Returns how many rounds that took.
fn hear_out(from: &mut Station, to: &mut Station, most: usize) -> usize {
    let limits = *from.board().limits();
    let (mut start, mut rounds) = (None, 0);
    loop {
        let owed = saved(from).owed(&saved(to).beacon()).unwrap();
        let (frames, next) = owed.frames_from(start, most.try_into().unwrap(), &limits);
        for frame in frames {
            let _ = to.absorb(NOW, &decode(&frame, &limits)).unwrap();
        }
        rounds += 1;
        if next <= start {
            return rounds;
        }
        start = next;
    }
}

/// Of a row that is only printed, a beacon does not tell what differs there. If the peer is ahead in one,
/// the first frames of an answer can say what it knows every time, and never the news in another.
#[test]
fn an_answer_cut_short_every_round_still_arrives() {
    let limits = tight(Limits {
        max_stations: 3,
        max_payload_bytes: 0,
        ..Limits::default()
    });
    for (held, most) in [(64, 1), (109, 2), (163, 3), (217, 4)] {
        // Two boards hold every other message of a third station.
        let (mut a, mut b) = (station(1, limits), station(2, limits));
        let mut writer = station(3, limits);
        let sent = (0..held).map(|_| {
            let _ = post(&mut writer, NOW, draft("inbox", b""));
            post(&mut writer, NOW, draft("inbox", b""))
        });
        let sent: Vec<_> = sent.collect();
        for sent in &sent {
            let _ = a.absorb(NOW, &sent.delta).unwrap();
            let _ = b.absorb(NOW, &sent.delta).unwrap();
        }
        a.retire([sent[held - 1].id]).unwrap();
        b.retire([sent[0].id]).unwrap();

        let stale = saved(&mut b).beacon();
        let frames = saved(&mut a).owed(&stale).unwrap().frames(&limits);
        for frame in &frames[..most] {
            let _ = b.absorb(NOW, &decode(frame, &limits)).unwrap();
        }
        assert_eq!(saved(&mut b).beacon(), stale, "the first frames were news");

        let _ = hear_out(&mut a, &mut b, most);
        repair(&mut a, &mut b);
        assert_eq!(shared(a.board()), shared(b.board()));
    }
}

/// News moves the rows of the peer's beacon. The next answer then says again what the peer holds in a
/// row that it knew to match before, ahead of what the peer still lacks.
#[test]
fn an_answer_that_grows_in_its_turn_still_arrives() {
    let limits = tight(Limits {
        max_stations: 5,
        max_payload_bytes: 0,
        ..Limits::default()
    });
    let (mut a, mut b) = (station(4, limits), station(5, limits));
    for (writer, writes, stride, both) in [(1, 8, 1, false), (2, 180, 2, true), (3, 1, 1, false)] {
        let mut writer = station(writer, limits);
        let sent = (0..writes).map(|_| post(&mut writer, NOW, draft("inbox", b"")));
        for sent in sent
            .collect::<Vec<_>>()
            .iter()
            .skip(stride - 1)
            .step_by(stride)
        {
            let _ = a.absorb(NOW, &sent.delta).unwrap();
            if both {
                let _ = b.absorb(NOW, &sent.delta).unwrap();
            }
        }
    }
    let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    let first = owed.frames(&limits).len();
    assert!(hear_out(&mut a, &mut b, 1) > first, "the answer never grew");
    assert_eq!(shared(a.board()), shared(b.board()));
}

/// Causal order must outlive the messages that established it.
#[test]
fn the_clock_survives_an_empty_mailbox() {
    let mut a = station(1, Limits::default());
    let sent = a.send(NOW, draft("inbox", b"late")).unwrap();
    a.retire([sent.id]).unwrap();
    let mut a = restore(a.id(), &a.board().snapshot(), &Limits::default()).unwrap();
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
    let first = post(&mut a, NOW, draft("inbox", &body));
    let _ = b.absorb(NOW, &first.delta).unwrap();
    let _ = post(&mut a, NOW + 1, draft("inbox", &body));
    // Every frame of a reply carries the whole horizon, and here only one arrives.
    let reply = saved(&mut a)
        .owed(&saved(&mut c).beacon())
        .unwrap()
        .frames(&limits);
    assert_eq!(reply.len(), 2);
    let _ = c.absorb(NOW, &decode(&reply[0], &limits)).unwrap();
    assert_eq!(ids(c.board(), Query::all()), [first.id]);
    assert_ne!(b.board().snapshot(), c.board().snapshot());
    assert_eq!(shared(b.board()), shared(c.board()));
}

/// Two processes over one snapshot mint the same identity twice.
#[test]
fn a_twice_minted_identity_is_reported_on_every_path() {
    let limits = Limits::default();
    let snapshot = station(1, limits).board().snapshot();
    let twin = || restore(1.try_into().unwrap(), &snapshot, &limits).unwrap();
    let (mut cli, mut daemon) = (twin(), twin());
    let one = post(&mut cli, NOW, draft("inbox", b"one"));
    let two = post(&mut daemon, NOW, draft("inbox", b"two"));
    assert_eq!(one.id, two.id);

    let (mut b, mut c) = (station(2, limits), station(3, limits));
    let _ = b.absorb(NOW, &one.delta).unwrap();
    let _ = c.absorb(NOW, &two.delta).unwrap();
    let conflict = Refusal::Conflict(one.id.dot());
    assert_eq!(b.absorb(NOW, &two.delta), Err(conflict));
    let both = [one.delta.clone(), two.delta.clone()];
    assert_eq!(Delta::join(BoardId::ZERO, both.clone()), Err(conflict));
    let journal = both.each_ref().map(entry);
    let back = replay(1.try_into().unwrap(), limits, &snapshot, &journal);
    assert_eq!(back, Err(conflict.into()));
    // Both have seen the same, yet the prints differ: repair finds it with no record on the wire.
    assert_eq!(b.board().seen(), c.board().seen());
    let owed = saved(&mut c).owed(&saved(&mut b).beacon()).unwrap();
    assert!(!owed.is_empty());
    assert_eq!(b.absorb(NOW, &owed), Err(conflict));
    // Retiring the identity settles both sides.
    let ack = news_of(&mut b, |b| b.retire([one.id]));
    let _ = c.absorb(NOW, &ack).unwrap();
    assert_eq!(shared(b.board()), shared(c.board()));
    assert!(Delta::join(BoardId::ZERO, both.into_iter().chain([ack])).is_ok());
}

/// Two boards that hold 20 messages of one station, but another write each in place of the first. Gives
/// the news of a removal by that station too.
fn at_odds() -> ([Station; 2], Dot, impl FnMut(usize) -> Delta) {
    let limits = Limits::default();
    let mut writer = station(1, limits);
    let sent = [(); 20].map(|()| post(&mut writer, NOW, draft("inbox", b"mail")));
    let twin = post(&mut station(1, limits), NOW, draft("inbox", b"twin"));
    let boards = [(2, &sent[0]), (3, &twin)].map(|(id, first)| {
        let mut board = station(id, limits);
        let rest = sent[1..].iter().map(|sent| &sent.delta);
        for delta in iter::once(&first.delta).chain(rest) {
            let _ = board.absorb(NOW, delta).unwrap();
        }
        board
    });
    let ids = sent.map(|sent| sent.id);
    let retire = move |n| news_of(&mut writer, |writer| writer.retire([ids[n]]));
    (boards, twin.id.dot(), retire)
}

/// While each side has yet to hear of removals in that row, an answer cannot name what survives there.
/// The next can.
#[test]
fn a_conflict_behind_removals_shows_once_they_are_heard() {
    let ([mut b, mut c], dot, mut retire) = at_odds();
    let _ = b.absorb(NOW, &retire(1)).unwrap();
    for n in [2, 3] {
        let _ = c.absorb(NOW, &retire(n)).unwrap();
    }
    let owed = [
        saved(&mut b).owed(&saved(&mut c).beacon()).unwrap(),
        saved(&mut c).owed(&saved(&mut b).beacon()).unwrap(),
    ];
    let _ = c.absorb(NOW, &owed[0]).unwrap();
    let _ = b.absorb(NOW, &owed[1]).unwrap();
    assert!(
        b.board().is_behind(&saved(&mut c).beacon()).unwrap()
            && c.board().is_behind(&saved(&mut b).beacon()).unwrap()
    );
    let owed = saved(&mut b).owed(&saved(&mut c).beacon()).unwrap();
    assert_eq!(c.absorb(NOW, &owed), Err(Refusal::Conflict(dot)));
}

#[test]
fn a_conflict_shows_beside_a_removal_in_another_row() {
    let ([mut b, mut c], dot, mut retire) = at_odds();
    let _ = b.absorb(NOW, &retire(19)).unwrap();
    let owed = [
        saved(&mut b).owed(&saved(&mut c).beacon()).unwrap(),
        saved(&mut c).owed(&saved(&mut b).beacon()).unwrap(),
    ];
    assert_eq!(c.absorb(NOW, &owed[0]), Err(Refusal::Conflict(dot)));
    assert_eq!(b.absorb(NOW, &owed[1]), Err(Refusal::Conflict(dot)));
}

#[test]
fn a_rolled_back_station_is_told_and_recovers_under_a_fresh_id() {
    let (mut a, mut b) = pair();
    let stale = a.board().snapshot();
    let sent = post(&mut a, NOW, draft("inbox", b"shipped"));
    let _ = b.absorb(NOW, &sent.delta).unwrap();

    let mut lost = restore(a.id(), &stale, &Limits::default()).unwrap();
    let owed = saved(&mut b).owed(&saved(&mut lost).beacon()).unwrap();
    assert_eq!(
        lost.absorb(NOW, &owed),
        Err(Refusal::Unminted(sent.id.dot()))
    );

    let mut fresh = restore(7.try_into().unwrap(), &stale, &Limits::default()).unwrap();
    repair(&mut fresh, &mut b);
    assert_eq!(ids(fresh.board(), Query::all()), [sent.id]);

    // Nor may it go on once it has given that identity to another message.
    let twin = post(&mut lost, NOW, draft("inbox", b"minted twice"));
    assert_eq!(twin.id, sent.id);
    let withheld = saved(&mut b).owed(&saved(&mut lost).beacon()).unwrap();
    // No other refusal may hide it.
    let late = NOW + Limits::default().max_lead + 1;
    let _ = post(&mut b, late, draft("inbox", b"late"));
    let ahead = saved(&mut b).owed(&saved(&mut lost).beacon()).unwrap();
    for held in [&sent.delta, &owed, &withheld, &ahead] {
        let clash = lost.absorb(NOW, held);
        assert_eq!(clash, Err(Refusal::Unminted(sent.id.dot())));
    }
}

/// The peer's beacon does not list the writes of a station where nothing is live, and only shows that the
/// boards differ. The station is behind, asks, and is told.
#[test]
fn a_rolled_back_station_is_told_of_lost_writes_that_a_peer_retired() {
    let (mut a, mut b) = pair();
    let kept = post(&mut b, NOW, draft("inbox", b"kept"));
    let _ = a.absorb(NOW, &kept.delta).unwrap();
    let stale = a.board().snapshot();
    let lost = [(); 3].map(|()| post(&mut a, NOW, draft("inbox", b"shipped")));
    for lost in &lost {
        let _ = b.absorb(NOW, &lost.delta).unwrap();
    }
    b.retire(lost.each_ref().map(|lost| lost.id)).unwrap();

    let mut back = restore(a.id(), &stale, &Limits::default()).unwrap();
    assert!(back.board().is_behind(&saved(&mut b).beacon()).unwrap());
    let owed = saved(&mut b).owed(&saved(&mut back).beacon()).unwrap();
    let past = Refusal::Unminted(lost[2].id.dot());
    assert_eq!(back.absorb(NOW, &owed), Err(past));
}

/// A claim without its record is absorbed even where the record is unknown, and changes nothing.
/// A twin's write may arrive under that identity later. The snapshot then holds what the claim
/// contradicts, and the journal still holds the claim.
#[test]
fn a_withheld_claim_does_not_clash_with_a_later_snapshot() {
    let limits = Limits::default();
    let (mut a, mut b) = pair();
    let one = post(&mut a, NOW, draft("inbox", b"one"));
    let [brief, other] = [b"brief", b"other"].map(|body| post(&mut a, NOW, draft("inbox", body)));
    // Enough for one row to cover the first three.
    for _ in 0..6 {
        let _ = post(&mut a, NOW, draft("inbox", b"more"));
    }
    repair(&mut b, &mut a);
    a.retire([brief.id]).unwrap();
    b.retire([other.id]).unwrap();
    let meant_for_b = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    let twin = post(&mut station(1, limits), NOW, draft("inbox", b"twin"));
    assert_eq!(one.id, twin.id);

    let mut c = station(3, limits);
    let mut snapshots = vec![c.board().snapshot()];
    for delta in [&meant_for_b, &twin.delta] {
        let _ = c.absorb(NOW, delta).unwrap();
        snapshots.push(c.board().snapshot());
    }
    let clash = Err(Refusal::Conflict(one.id.dot()));
    assert_eq!(c.absorb(NOW, &meant_for_b), clash);
    let journal = [&meant_for_b, &twin.delta].map(entry);
    for snapshot in &snapshots {
        let back = replay(c.id(), limits, snapshot, &journal);
        assert_eq!(back.unwrap().board(), c.board());
        assert_eq!(glance(snapshot, &journal.concat()), [twin.id]);
    }
}

#[test]
fn what_is_left_of_a_journal_guards_a_write_missing_from_it() {
    let limits = Limits::default();
    let (mut a, mut b) = pair();
    let before = a.board().snapshot();
    let sent = [(); 3].map(|()| post(&mut a, NOW, draft("inbox", b"mine")));
    let [first, second, third] = sent.each_ref().map(|sent| entry(&sent.delta));
    let id = a.id();
    let recover = |journal: &[&Vec<u8>]| replay(id, limits, &before, journal);

    // Missing before another of the same station, it leaves a gap, and peers bring it back.
    let mut back = recover(&[&first, &third]).unwrap();
    let next = post(&mut back, NOW, draft("inbox", b"next"));
    assert!(sent.iter().all(|sent| sent.id != next.id));
    let absorbed = back.absorb(NOW, &sent[1].delta).unwrap();
    assert_eq!(absorbed.arrived, [sent[1].id]);

    // Missing from the end, it shows only if news names it, even news that did not last.
    repair(&mut b, &mut a);
    let (me, pin) = (address("me"), label("pin"));
    let [known, on] = [0, 2].map(|n: usize| Subject::Thread(ThreadId::new(sent[n].id)));
    // Beside one that is not missing, which must not hide it.
    let label = news_of(&mut b, |b| {
        b.label(&me, &known, &pin)?;
        b.label(&me, &on, &pin)
    });
    let pinned = entry(&label);
    let unpinned = entry(&news_of(&mut b, |b| b.unlabel(&me, &on, &pin)));
    assert!(recover(&[&first, &second, &third, &pinned, &unpinned]).is_ok());
    let lost = Err(Refusal::Unminted(sent[2].id.dot()).into());
    assert_eq!(recover(&[&first, &second, &pinned]), lost);
    assert_eq!(recover(&[&first, &second, &pinned, &unpinned]), lost);

    // The same if the snapshot named it, and the journal drops that.
    let mut c = station(3, limits);
    let _ = c.absorb(NOW, &label).unwrap();
    let naming = c.board().snapshot();
    assert_eq!(restore(a.id(), &naming, &limits), lost);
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
    let [old, new] = [(); 2].map(|()| post(&mut a, NOW, draft("inbox", b"too long")));
    let retired = news_of(&mut a, |a| a.retire([old.id]));
    let mut b = station(2, tight);
    let before = b.board().snapshot();
    for delta in [&retired, &old.delta] {
        let _ = b.absorb(NOW, delta).unwrap();
    }
    let refused = b.absorb(NOW, &new.delta).unwrap_err();
    let journal = [&retired, &old.delta, &new.delta].map(entry);
    let recover = |journal: &[Vec<u8>]| replay(b.id(), tight, &before, journal);
    assert_eq!(recover(&journal[..2]).unwrap().board(), b.board());
    assert_eq!(recover(&journal), Err(refused.into()));
}

/// Split into frames, it could be recovered by halves. And no clock is asked for one far ahead.
#[test]
fn a_write_larger_than_a_frame_is_one_entry() {
    let limits = Limits::default();
    let mut a = station(1, limits);
    let before = a.board().snapshot();
    let body = vec![7; limits.max_payload_bytes];
    for _ in 0..4 {
        let _ = a.send(u64::MAX / 2, draft("inbox", &body)).unwrap();
    }
    let whole = due(&mut a).bytes().to_vec();
    assert!(whole.len() > limits.max_frame_bytes);
    let back = replay(a.id(), limits, &before, &[&whole]).unwrap();
    assert_eq!(back.board(), a.board());
    // Cut short, all of it is as if never written.
    let cut = Journal::read(&whole[..whole.len() - 1]).unwrap();
    assert_eq!(cut.into_iter().count(), 0);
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

    let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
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
    let dead = ids(b.board(), Query::mailbox(&address("dead")));
    b.retire(dead).unwrap();
    repair(&mut b, &mut a);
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
    let sent =
        [&b"first"[..], &[7; 4_500], b"last"].map(|body| post(&mut a, NOW, draft("inbox", body)));
    let past = Refusal::Limit {
        limit: Limit::PayloadBytes,
        max: tight.max_payload_bytes,
    };

    let bytes = saved(&mut station(2, tight)).beacon().encode();
    let Frame::Beacon(beacon) = Frame::decode(BoardId::ZERO, &bytes, &roomy).unwrap() else {
        panic!("expected a beacon");
    };
    let shipped = Delta::join(
        BoardId::ZERO,
        sent.each_ref().map(|sent| sent.delta.clone()),
    )
    .unwrap();
    for delta in [shipped, saved(&mut a).owed(&beacon).unwrap()] {
        let mut b = station(2, tight);
        let [frame] = &delta.frames(&roomy)[..] else {
            panic!("expected one frame");
        };
        let delta = decode(frame, &tight);
        assert_eq!(b.absorb(NOW, &delta), Err(past));
        assert_eq!(b, station(2, tight));
        let refused = delta.atoms().filter_map(|atom| b.absorb(NOW, &atom).err());
        assert_eq!(refused.collect::<Vec<_>>(), [past]);
        assert_eq!(ids(b.board(), Query::all()), [sent[0].id, sent[2].id]);
    }

    let kept = Board::restore(BoardId::ZERO, &a.board().snapshot(), &tight);
    assert_eq!(kept, Err(RestoreError::Refused(past)));
}

#[test]
fn a_stamp_from_the_far_future_is_refused() {
    let (mut a, mut b) = pair();
    let sound = post(&mut a, NOW, draft("inbox", b"sound"));
    let sent = post(&mut a, u64::MAX - 1, draft("inbox", b"2554"));
    assert!(matches!(
        b.absorb(NOW, &sent.delta),
        Err(Refusal::Ahead { .. })
    ));
    // It does not hold back the message beside it.
    let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    let admitted = owed.atoms().filter(|atom| b.absorb(NOW, atom).is_ok());
    assert_eq!(admitted.count(), 1);
    assert_eq!(ids(b.board(), Query::all()), [sound.id]);
    // Its own clock would pin at the ceiling and stop ordering anything.
    assert_eq!(
        a.send(u64::MAX, draft("inbox", b"")),
        Err(Refusal::Exhausted)
    );
}

#[test]
fn replies_file_under_their_thread_in_any_order_and_after_retirement() {
    let (mut a, mut b) = pair();
    let root = post(&mut a, NOW, draft("inbox", b"root"));
    let _ = b.absorb(NOW, &root.delta).unwrap();
    let answer = b.board().query(Query::all()).next().unwrap().reply();
    // Read, acknowledge, then answer: the usual agent loop.
    let ack = news_of(&mut b, |b| b.retire([root.id]));
    let child = post(
        &mut b,
        NOW,
        Draft {
            reply: Some(answer),
            ..draft("inbox", b"child")
        },
    );
    let deeper = Some(Reply {
        parent: child.id,
        ..answer
    });
    let grandchild = post(
        &mut b,
        NOW,
        Draft {
            reply: deeper,
            ..draft("inbox", b"deeper")
        },
    );

    let mut c = station(3, Limits::default());
    for delta in [&grandchild.delta, &child.delta, &root.delta, &ack] {
        let _ = c.absorb(NOW, delta).unwrap();
    }
    let thread = ThreadId::new(root.id);
    assert_eq!(
        ids(c.board(), Query::all().thread(thread)),
        [child.id, grandchild.id]
    );
    assert_eq!(
        ids(c.board(), Query::all().replies_to(child.id)),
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
    let sent = post(&mut a, NOW, draft("inbox", b"x"));
    let _ = b.absorb(NOW, &sent.delta).unwrap();
    let on = Subject::Message(sent.id);
    let first = news_of(&mut a, |a| a.label(&me, &on, &pin));
    assert!(news_of(&mut a, |a| a.label(&me, &on, &pin)).is_empty());

    // B labels without having seen A's label; A removes only its own.
    let second = news_of(&mut b, |b| b.label(&me, &on, &pin));
    let removal = news_of(&mut a, |a| a.unlabel(&me, &on, &pin));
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
    let unseen = news_of(&mut b, |b| b.label(&me, &on, &label("mute")));
    let ack = news_of(&mut a, |a| a.retire([sent.id]));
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
    repair(&mut b, &mut a);
    let stale = saved(&mut b).beacon();
    a.retire([dropped.id]).unwrap();

    let mut b = restore(b.id(), &before, &Limits::default()).unwrap();
    let absorbed = b.absorb(NOW, &saved(&mut a).owed(&stale).unwrap()).unwrap();
    assert!(absorbed.arrived.is_empty());
    repair(&mut b, &mut a);
    assert_eq!(ids(b.board(), Query::all()), [kept.id]);
}

/// The same where the beacon has room to list only some of its rows.
#[test]
fn an_answer_to_a_stale_beacon_of_many_gaps_buries_nothing() {
    let limits = tight(Limits {
        max_stations: 3,
        max_payload_bytes: 0,
        ..Limits::default()
    });
    let (mut a, mut writer) = (station(1, limits), station(3, limits));
    let sent = (0..200).map(|_| post(&mut writer, NOW, draft("inbox", b"")));
    let sent: Vec<_> = sent.collect();
    for sent in sent
        .iter()
        .filter(|sent| !sent.id.counter().is_multiple_of(4))
    {
        let _ = a.absorb(NOW, &sent.delta).unwrap();
    }
    let stale = saved(&mut a).beacon();
    a.retire([20, 100, 180].map(|n| sent[n].id)).unwrap();
    let owed = saved(&mut a).owed(&stale).unwrap();
    let mut b = station(2, limits);
    let arrived = b.absorb(NOW, &owed).unwrap().arrived.len();
    // Some rows were told in full, and some were not.
    assert!((1..147).contains(&arrived), "{arrived}");
    let seen = |id: MessageId| b.board().seen().contains(id.dot());
    let live = ids(a.board(), Query::all());
    assert!(
        live.iter()
            .all(|id| b.board().message(*id).is_some() || !seen(*id))
    );
}

#[test]
fn reading_is_per_reader_and_costs_one_record() {
    let (astra, owner, forum) = (address("astra"), address("owner"), address("forum"));
    let (mut a, mut b) = pair();
    for _ in 0..200 {
        let _ = post(&mut a, NOW, draft("forum", b"post"));
    }
    repair(&mut b, &mut a);
    let marked = news_of(&mut a, |a| a.mark_all_read(&astra, &forum));
    assert!(marked.frames(&Limits::default()).concat().len() < 100);
    assert_eq!(a.board().unread_count(&astra, &forum), 0);
    assert_eq!(a.board().unread_count(&owner, &forum), 200);
    assert_eq!(a.board().len(), 200);

    // Another device reads three concurrently, then both learn of each other.
    let three = b.board().query(Query::mailbox(&forum)).take(3);
    let picked: Vec<_> = three.map(|entry| entry.id).collect();
    let some = news_of(&mut b, |b| b.mark_read(&owner, &forum, picked));
    let also = news_of(&mut b, |b| b.mark_all_read(&astra, &forum));
    for delta in [&some, &also, &marked] {
        let _ = a.absorb(NOW, delta).unwrap();
        let _ = b.absorb(NOW, delta).unwrap();
    }
    assert_eq!(a.board(), b.board());
    assert_eq!(a.board().unread_count(&owner, &forum), 197);

    // A mark names one mailbox; a message elsewhere is not in it.
    let elsewhere = post(&mut a, NOW, draft("inbox", b"other"));
    let refusal = Err(Refusal::Unknown(elsewhere.id));
    assert_eq!(a.mark_read(&owner, &forum, [elsewhere.id]), refusal);

    let late = post(&mut b, NOW, draft("forum", b"new"));
    let _ = a.absorb(NOW, &late.delta).unwrap();
    let unread = Query::mailbox(&forum).unread_by(&astra);
    assert_eq!(ids(a.board(), unread), [late.id]);
    a.forget_read(&astra, &forum).unwrap();
    assert_eq!(a.board().unread_count(&astra, &forum), 201);
}

/// A label on a topic outlives its messages, and nothing else would tell a restarted host of it.
#[test]
fn thousands_of_forgotten_labels_are_found_and_dropped_in_one_small_frame() {
    const LABELS: usize = 4_000;
    let (me, mute) = (address("me"), label("mute"));
    let (mut a, mut b) = pair();
    for n in 0..LABELS {
        let on = Subject::Topic(topic(&format!("job:{n:04}")));
        a.label(&me, &on, &mute).unwrap();
    }
    repair(&mut b, &mut a);
    let before = b.board().snapshot();

    let mut a = restore(a.id(), &a.board().snapshot(), &Limits::default()).unwrap();
    assert_eq!(
        (a.board().label_count(), a.board().topics().count()),
        (LABELS, 0)
    );
    let dropped: Vec<_> = tags(a.board())
        .iter()
        .map(|(owner, subject, label)| news_of(&mut a, |a| a.unlabel(owner, subject, label)))
        .collect();
    assert_eq!((dropped.len(), a.board().label_count()), (LABELS, 0));
    let limits = Limits::default();
    let whole = Delta::join(BoardId::ZERO, dropped.clone()).unwrap();
    let [frame] = &whole.frames(&limits)[..] else {
        panic!("expected one frame");
    };
    assert!(frame.len() < 60, "{} bytes", frame.len());
    let _ = b.absorb(NOW, &decode(frame, &limits)).unwrap();
    assert_eq!(shared(b.board()), shared(a.board()));

    // With a neighbour left out each time, every one costs a span of its own.
    let mut b = restore(b.id(), &before, &limits).unwrap();
    let scattered = Delta::join(BoardId::ZERO, dropped.into_iter().step_by(2)).unwrap();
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
    let sent = post(&mut a, NOW, draft("forum", b"post"));
    let _ = b.absorb(NOW, &sent.delta).unwrap();
    let on = Subject::Thread(ThreadId::new(sent.id));
    for station in [&mut a, &mut b] {
        station.label(&me, &on, &pin).unwrap();
        station.mark_all_read(&me, &forum).unwrap();
    }
    repair(&mut a, &mut b);
    let board = a.board();
    assert_eq!((board.label_count(), board.read_mark_count()), (2, 2));
    assert_eq!(
        board.tagged_subjects().collect::<Vec<_>>(),
        [(&me, &on, &pin)]
    );
    assert_eq!(board.readers().collect::<Vec<_>>(), [(&me, &forum)]);
}

/// The newest by stamp, and not the last by identity.
#[test]
fn a_glance_lists_the_newest_first() {
    let (mut a, mut b) = pair();
    let inbox = address("inbox");
    let late = a.send(NOW + 2, draft("inbox", b"late")).unwrap();
    let early = b.send(NOW + 1, draft("inbox", b"early")).unwrap();
    repair(&mut b, &mut a);
    let snapshot = b.board().snapshot();
    let unread = glimpse(&snapshot).unread(&inbox, &inbox);
    let listed: Vec<_> = unread
        .iter()
        .map(|unread| (unread.id, unread.body))
        .collect();
    assert_eq!(listed, [(late.id, &b"late"[..]), (early.id, b"early")]);
}

/// Where nothing was saved after the snapshot.
fn glimpse(snapshot: &[u8]) -> Glance<'_> {
    Glance::new(BoardId::ZERO, snapshot, &Journal::default()).unwrap()
}

/// Each mark steps over what the other covers, so only both together say that nothing is unread.
#[test]
fn a_glance_joins_marks_made_on_two_devices_at_once() {
    let (me, forum) = (address("me"), address("forum"));
    let (mut a, mut b) = pair();
    let [one, two] = [b"one", b"two"].map(|body| a.send(NOW, draft("forum", body)).unwrap().id);
    repair(&mut b, &mut a);
    a.mark_read(&me, &forum, [one]).unwrap();
    b.mark_read(&me, &forum, [two]).unwrap();
    for station in [&a, &b] {
        let unread = glimpse(&station.board().snapshot())
            .unread(&me, &forum)
            .len();
        assert_eq!((unread, station.board().unread_count(&me, &forum)), (1, 1));
    }
    repair(&mut a, &mut b);
    let unread = glimpse(&a.board().snapshot()).unread(&me, &forum).len();
    assert_eq!((unread, a.board().unread_count(&me, &forum)), (0, 0));
}

/// What a passer-by finds unread in the inbox, newest first.
fn glance(snapshot: &[u8], journal: &[u8]) -> Vec<MessageId> {
    let inbox = address("inbox");
    let glance = Glance::new(BoardId::ZERO, snapshot, &Journal::read(journal).unwrap()).unwrap();
    let unread = glance.unread(&inbox, &inbox);
    unread.into_iter().map(|unread| unread.id).collect()
}

/// A snapshot alone would show both old messages to the end.
#[test]
fn a_glance_takes_in_every_entry_of_the_journal() {
    let mut a = station(1, Limits::default());
    let inbox = address("inbox");
    let send = |a: &mut Station| post(a, NOW, draft("inbox", b"news"));
    let [old, kept] = [(); 2].map(|()| send(&mut a).id);
    let mut snapshots = vec![a.board().snapshot()];
    let mut journals = vec![Vec::new()];
    let mut after = |a: &Station, delta: &Delta| {
        snapshots.push(a.board().snapshot());
        journals.push([journals.last().unwrap(), &entry(delta)[..]].concat());
        // Either may be older than the other. Only together do they lack nothing.
        let (snapshot, journal) = (snapshots.last().unwrap(), journals.last().unwrap());
        let seen = glance(&snapshots[0], journal);
        assert!(snapshots.iter().all(|older| glance(older, journal) == seen));
        assert!(journals.iter().all(|older| glance(snapshot, older) == seen));
        seen
    };
    let retired = news_of(&mut a, |a| a.retire([old]));
    assert_eq!(after(&a, &retired), [kept]);
    let brief = send(&mut a);
    assert_eq!(after(&a, &brief.delta), [brief.id, kept]);
    let last = send(&mut a);
    assert_eq!(after(&a, &last.delta), [last.id, brief.id, kept]);
    let retired = news_of(&mut a, |a| a.retire([brief.id]));
    assert_eq!(after(&a, &retired), [last.id, kept]);
    let read = news_of(&mut a, |a| a.mark_all_read(&inbox, &inbox));
    assert_eq!(after(&a, &read), []);
}

/// Station 3 minted 3:2 twice, for a label and for a message. The label went with what it was on,
/// so the message came too late. Nothing in the journal says that the label went.
#[test]
fn a_glance_does_not_show_a_write_whose_identity_a_label_had() {
    let limits = Limits::default();
    let news = |station: &mut Station| post(station, NOW, draft("inbox", b"news"));
    let (mut held, mut twin) = (station(3, limits), station(3, limits));
    let first = news(&mut held);
    let on = Subject::Message(first.id);
    let label = news_of(&mut held, |held| {
        held.label(&address("me"), &on, &label("pin"))
    });
    let _ = news(&mut twin);
    let late = news(&mut twin);
    let retired = news_of(&mut twin, |twin| twin.retire([first.id]));

    let mut c = station(4, limits);
    let before = c.board().snapshot();
    let deltas = [&first.delta, &label, &retired, &late.delta];
    for delta in deltas {
        let _ = c.absorb(NOW, delta).unwrap();
    }
    assert!(c.board().is_empty() && c.board().seen().contains(late.id.dot()));
    let journal = deltas.map(entry);
    let back = replay(c.id(), limits, &before, &journal).unwrap();
    assert_eq!(back.board(), c.board());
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
    let sent = post(&mut a, NOW, draft("inbox", &[b'x'; 100_000]));
    assert_eq!(glance(&before, &entry(&sent.delta)), [sent.id]);
    let (snapshot, inbox) = (a.board().snapshot(), address("inbox"));
    assert!(Board::restore(BoardId::ZERO, &snapshot, &Limits::default()).is_err());
    assert_eq!(glimpse(&snapshot).unread(&inbox, &inbox).len(), 1);

    let nobody = address("nobody");
    assert_eq!(glimpse(&snapshot).unread(&nobody, &nobody), []);
    let cut = &snapshot[..snapshot.len() - 1];
    assert!(Glance::new(BoardId::ZERO, cut, &Journal::default()).is_err());
    for frame in sent.delta.frames(&roomy) {
        assert!(Glance::new(BoardId::ZERO, &frame, &Journal::default()).is_err());
    }
}

#[test]
fn a_beacon_with_too_many_gaps_still_fits_a_frame() {
    let limits = tight(Limits {
        max_stations: 3,
        max_payload_bytes: 64,
        ..Limits::default()
    });
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let sent: Vec<_> = (0..400)
        .map(|_| post(&mut a, NOW, draft("inbox", b"x")))
        .collect();
    for sent in sent.iter().skip(1).step_by(2) {
        let _ = b.absorb(NOW, &sent.delta).unwrap();
    }
    assert_eq!(b.board().seen().run_count(), 200);
    let crowded = saved(&mut b).beacon();
    assert!(crowded.encode().len() <= limits.max_frame_bytes);
    // The least run takes three bytes.
    assert!(crowded.encode().len() < 3 * 200);
    // What the beacon leaves out is still news to a peer that lacks it.
    let mut twin = station(3, limits);
    assert!(twin.board().is_behind(&crowded).unwrap());
    repair(&mut twin, &mut b);

    // Agreement ends the exchange, or two such peers would trade beacons forever.
    assert_eq!(shared(b.board()), shared(twin.board()));
    assert!(!twin.board().is_behind(&crowded).unwrap());
    assert!(saved(&mut twin).owed(&crowded).unwrap().is_empty());

    // Agreeing on what was seen is not enough: one of them retires a message past the gap.
    twin.retire([sent[3].id]).unwrap();
    assert!(twin.board().is_behind(&crowded).unwrap());
    repair(&mut b, &mut twin);
    assert_eq!(shared(b.board()), shared(twin.board()));

    repair(&mut b, &mut a);
    repair(&mut a, &mut b);
    assert_eq!(shared(a.board()), shared(b.board()));
}

#[test]
fn an_answer_goes_to_the_sender_on_the_topic_and_in_the_thread() {
    let (mut a, mut b) = pair();
    let [ann, bob, forum] = ["ann", "bob", "forum"].map(address);
    let root = Draft {
        to: forum,
        from: ann.clone(),
        topic: topic("plans"),
        kind: 0,
        reply: None,
        body: b"root".to_vec(),
    };
    let root = post(&mut a, NOW, root);
    let _ = b.absorb(NOW, &root.delta).unwrap();
    let to_root = b.board().query(Query::all()).next().unwrap();
    let to_root = to_root.answer(&bob, "first");
    let first = post(&mut b, NOW, to_root);
    let _ = a.absorb(NOW, &first.delta).unwrap();
    let to_first = a.board().query(Query::mailbox(&ann)).next().unwrap();
    let to_first = to_first.answer(&ann, vec![0xff]);
    let second = post(&mut a, NOW, to_first);

    let thread = ThreadId::new(root.id);
    let said = |id| {
        let message = a.board().message(id).unwrap();
        let Message {
            to,
            from,
            topic,
            reply,
            body,
            ..
        } = message;
        (to, from, topic.as_str(), *reply, &body[..])
    };
    let reply = |parent| Some(Reply { thread, parent });
    assert_eq!(
        said(first.id),
        (&ann, &bob, "plans", reply(root.id), &b"first"[..])
    );
    assert_eq!(
        said(second.id),
        (&bob, &ann, "plans", reply(first.id), &[0xff][..])
    );
}

/// `Entry::reply` stays valid, even when nothing here can confirm the thread any more.
#[test]
fn a_saved_reply_outlives_its_parent_before_the_root_arrives() {
    let (mut a, mut b) = pair();
    let root = post(&mut a, NOW, draft("inbox", b"root"));
    let child = Draft {
        reply: Some(a.board().query(Query::all()).next().unwrap().reply()),
        ..draft("inbox", b"child")
    };
    let child = post(&mut a, NOW, child);

    let _ = b.absorb(NOW, &child.delta).unwrap();
    let saved = b.board().query(Query::all()).next().unwrap().reply();
    let _ = news_of(&mut b, |b| b.retire([child.id]));
    let answer = Draft {
        reply: Some(saved),
        ..draft("inbox", b"answer")
    };
    let answer = post(&mut b, NOW, answer);
    let _ = b.absorb(NOW, &root.delta).unwrap();
    let thread = Query::all().thread(ThreadId::new(root.id));
    assert_eq!(ids(b.board(), thread), [root.id, answer.id]);
}

/// A retired parent cannot vouch for the thread a reply names.
#[test]
fn a_reply_cannot_name_a_write_its_station_has_yet_to_make() {
    let (mut a, _) = pair();
    let parent = post(&mut a, NOW, draft("inbox", b"parent"));
    let _ = news_of(&mut a, |a| a.retire([parent.id]));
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
    let sent = post(&mut a, NOW, reply(parent.id));
    for frame in sent.delta.frames(&Limits::default()) {
        assert_eq!(decode(&frame, &Limits::default()), sent.delta);
    }
    assert!(Board::restore(BoardId::ZERO, &a.board().snapshot(), &Limits::default()).is_ok());
}

/// Learning only that a message was retired still means having learned of it.
#[test]
fn a_reply_sorts_after_a_parent_its_author_saw_only_retired() {
    let (mut a, mut b) = pair();
    let parent = post(&mut a, NOW, draft("inbox", b"parent"));
    let answer = a.board().query(Query::all()).next().unwrap().reply();
    let retired = news_of(&mut a, |a| a.retire([parent.id]));
    let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    let atom = owed.atoms().next().unwrap();
    for news in [retired, owed, atom] {
        b = station(2, Limits::default());
        for frame in news.frames(&Limits::default()) {
            let _ = b.absorb(NOW, &decode(&frame, &Limits::default())).unwrap();
        }
        let reply = Draft {
            reply: Some(answer),
            ..draft("inbox", b"reply")
        };
        let reply = post(&mut b, NOW - 500, reply);
        assert!(reply.stamp > parent.stamp);

        // A third board may hold both before it hears of the retirement.
        let mut c = station(3, Limits::default());
        let _ = c.absorb(NOW, &reply.delta).unwrap();
        let _ = c.absorb(NOW, &parent.delta).unwrap();
        assert_eq!(ids(c.board(), Query::all()), [parent.id, reply.id]);
    }
}

/// A peer's mark, label, or reply can name a lost write before the write itself returns.
#[test]
fn any_mention_of_a_lost_write_reveals_a_rollback() {
    let (inbox, me) = (address("inbox"), address("owner"));
    let (mut a, mut b) = pair();
    let before = a.board().snapshot();
    let lost = post(&mut a, NOW, draft("inbox", b"lost"));
    let _ = b.absorb(NOW, &lost.delta).unwrap();
    let answer = b.board().query(Query::all()).next().unwrap().reply();
    let reply = Draft {
        reply: Some(answer),
        ..draft("inbox", b"reply")
    };
    let mut mentions = vec![
        news_of(&mut b, |b| b.mark_all_read(&me, &inbox)),
        news_of(&mut b, |b| {
            b.label(&me, &Subject::Message(lost.id), &label("pin"))
        }),
        news_of(&mut b, |b| {
            b.label(&me, &Subject::Thread(answer.thread), &label("pin"))
        }),
        post(&mut b, NOW, reply).delta,
    ];
    // Named as a parent alone.
    let thread = ThreadId::new(post(&mut b, NOW, draft("inbox", b"root")).id);
    let _ = news_of(&mut b, |b| b.retire([lost.id]));
    let parent = lost.id;
    let astray = Draft {
        reply: Some(Reply { thread, parent }),
        ..draft("inbox", b"astray")
    };
    mentions.push(post(&mut b, NOW, astray).delta);
    for mention in &mentions {
        let mut a = restore(a.id(), &before, &Limits::default()).unwrap();
        assert_eq!(
            a.absorb(NOW, mention),
            Err(Refusal::Unminted(lost.id.dot()))
        );
        assert_eq!(a.board().snapshot(), before);

        // Nor may the old id resume over a board that names it so.
        let mut c = station(3, Limits::default());
        let _ = c.absorb(NOW, mention).unwrap();
        let resumed = restore(a.id(), &c.board().snapshot(), &Limits::default());
        assert_eq!(resumed, Err(Refusal::Unminted(lost.id.dot()).into()));
    }
}

/// Nothing live differs, yet the retirement is still news.
#[test]
fn a_board_lags_a_peer_that_saw_more_even_if_nothing_survives() {
    let (mut a, mut b) = pair();
    let sent = a.send(NOW, draft("inbox", b"brief")).unwrap();
    a.retire([sent.id]).unwrap();
    assert!(b.board().is_behind(&saved(&mut a).beacon()).unwrap());
    assert!(!a.board().is_behind(&saved(&mut b).beacon()).unwrap());
}

#[test]
fn a_station_past_the_ceiling_is_refused() {
    let limits = Limits {
        max_stations: 1,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let _ = post(&mut a, NOW, draft("inbox", b"mine"));
    let sent = post(&mut b, NOW, draft("inbox", b"theirs"));
    let before = a.board().clone();
    let refusal = Refusal::Limit {
        limit: Limit::Stations,
        max: 1,
    };
    assert_eq!(a.absorb(NOW, &sent.delta), Err(refusal));
    assert_eq!(*a.board(), before);
}

/// Else it would be found out late, by a reader of the first mailbox that is full.
#[test]
fn a_mark_has_room_for_as_many_runs_as_a_mailbox_has_messages() {
    let with = |max_read_runs| Limits {
        max_messages_per_box: 1_100,
        max_read_runs,
        ..Limits::default()
    };
    let one = NonZeroU32::MIN;
    let refused = Err(LimitsError::ReadRuns {
        actual: 1_099,
        required: 1_100,
    });
    assert_eq!(Station::new(BoardId::ZERO, one, &with(1_099)), refused);
    let empty = station(1, Limits::default()).board().snapshot();
    let error = Board::restore(BoardId::ZERO, &empty, &with(1_099)).unwrap_err();
    assert_eq!(Err(error), refused.map_err(RestoreError::Limits));
    assert!(!error.is_damage());

    // No two messages of the mailbox are neighbors.
    let (me, inbox, mut one) = (address("me"), address("inbox"), station(1, with(1_100)));
    for _ in 0..1_100 {
        let _ = one.send(NOW, draft("inbox", b"")).unwrap();
        let other = one.send(NOW, draft("other", b"")).unwrap();
        one.retire([other.id]).unwrap();
        let kept = one.send(NOW, draft("kept", b"")).unwrap();
        one.label(&me, &Subject::Message(kept.id), &label(Label::PIN))
            .unwrap();
        one.retire([kept.id]).unwrap();
    }
    one.mark_all_read(&me, &inbox).unwrap();
    assert_eq!(one.board().unread_count(&me, &inbox), 0);
}

/// So whoever reads a refusal knows what to raise.
#[test]
fn a_refused_ceiling_goes_by_the_name_of_its_field() {
    use Limit::*;
    let all = [
        Stations,
        Gaps,
        Boxes,
        MessagesPerBox,
        TotalMessages,
        PayloadBytes,
        LabelsPerMessage,
        TotalLabels,
        ReadMarks,
        ReadRuns,
        FrameBytes,
    ];
    let fields = format!("{:?}", Limits::default());
    let named: BTreeSet<_> = all.iter().map(Limit::to_string).collect();
    assert_eq!(named.len(), all.len());
    for name in &named {
        assert!(fields.contains(&format!(" {name}: ")), "{name}");
    }
    // The one field that is no ceiling on what a board holds is the lead of a clock.
    assert_eq!(fields.matches("max_").count(), all.len() + 1);
    let full = Refusal::Limit {
        limit: MessagesPerBox,
        max: 512,
    };
    assert_eq!(
        full.to_string(),
        "this would exceed max_messages_per_box, which is 512"
    );
}

#[test]
fn contradictory_limits_are_refused_at_the_door() {
    let limits = Limits {
        max_payload_bytes: 60_000,
        ..Limits::default()
    };
    let refused = |limits| Station::new(BoardId::ZERO, 1.try_into().unwrap(), &limits).unwrap_err();
    let LimitsError::FrameBytes { actual, required } = refused(limits) else {
        panic!("the frame is too short");
    };
    assert_eq!(actual, limits.max_frame_bytes);
    let fixed = Limits {
        max_frame_bytes: required,
        ..limits
    };
    let one_less = Limits {
        max_frame_bytes: required - 1,
        ..limits
    };
    assert!(matches!(refused(one_less), LimitsError::FrameBytes { .. }));
    let mut a = station(1, fixed);
    // The largest admissible message, in the worst position, fits exactly one frame.
    let long = "n".repeat(fora::MAX_NAME_BYTES);
    let first = post(&mut a, NOW, draft("inbox", b""));
    let largest = Draft {
        to: address(&long),
        from: address(&long),
        topic: topic(&long),
        kind: u16::MAX,
        reply: Some(Reply {
            thread: ThreadId::new(first.id),
            parent: first.id,
        }),
        body: vec![0; fixed.max_payload_bytes],
    };
    let sent = post(&mut a, NOW, largest.clone());
    let frames = sent.delta.frames(&fixed);
    assert_eq!(frames.len(), 1);
    assert!(matches!(
        Frame::decode(BoardId::ZERO, &frames[0], &fixed),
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

#[test]
fn message_kind_and_reply_helpers_round_trip_across_delta_snapshot_and_glance() {
    let limits = Limits::default();
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let root_draft = Draft::new(
        address("owner"),
        address("worker"),
        topic("review"),
        b"root",
    )
    .with_kind(42);
    let root = post(&mut a, NOW, root_draft);
    assert_eq!(a.board().message(root.id).unwrap().kind, 42);
    assert_eq!(a.board().message(root.id).unwrap().in_reply_to(), None);

    let reply_ref = a.board().reply_to(root.id).unwrap();
    let child_draft = Draft::new(
        address("worker"),
        address("owner"),
        topic("review"),
        b"lgtm",
    )
    .with_kind(u16::MAX)
    .with_reply(reply_ref);
    let child = post(&mut a, NOW + 1, child_draft);
    assert_eq!(a.board().message(child.id).unwrap().kind, u16::MAX);
    assert_eq!(
        a.board().message(child.id).unwrap().in_reply_to(),
        Some(root.id)
    );
    let grandchild_ref = a.board().reply_to(child.id).unwrap();
    assert_eq!(grandchild_ref.thread, ThreadId::new(root.id));
    assert_eq!(grandchild_ref.parent, child.id);

    // Delta inspection exposes kind directly for authorization preflight.
    let kinds: Vec<u16> = child.delta.messages().map(|(_, m)| m.kind).collect();
    assert_eq!(kinds, vec![u16::MAX]);

    // Round-trip over frames, snapshot, and Glance.
    for delta in [&root.delta, &child.delta] {
        for frame in delta.frames(&limits) {
            let decoded = decode(&frame, &limits);
            let _ = b.absorb(NOW + 2, &decoded).unwrap();
        }
    }
    let snap = b.board().snapshot();
    let restored = Board::restore(fora::BoardId::ZERO, &snap, &limits).unwrap();
    assert_eq!(restored.message(root.id).unwrap().kind, 42);
    assert_eq!(restored.message(child.id).unwrap().kind, u16::MAX);
    assert_eq!(
        restored.message(child.id).unwrap().in_reply_to(),
        Some(root.id)
    );

    let glance = fora::Glance::new(fora::BoardId::ZERO, &snap, &fora::Journal::default()).unwrap();
    let tail = glance.topic_tail(&topic("review"), 10);
    assert_eq!(tail.len(), 2);
    assert_eq!(tail[0].id, child.id);
    assert_eq!(tail[0].kind, u16::MAX);
    assert_eq!(tail[0].in_reply_to(), Some(root.id));
    assert_eq!(tail[1].id, root.id);
    assert_eq!(tail[1].kind, 42);
    assert_eq!(tail[1].in_reply_to(), None);
}

/// A mark takes in what the one it replaces had read, even of mail that has yet to come here.
#[test]
fn a_mark_keeps_what_another_device_read() {
    let (me, inbox) = (address("me"), address("inbox"));
    let (mut a, mut b) = pair();
    let read = post(&mut b, NOW, draft("inbox", b"read there"));
    let mark = news_of(&mut b, |b| b.mark_all_read(&me, &inbox));
    let _ = a.absorb(NOW, &mark).unwrap();
    let _ = post(&mut a, NOW, draft("inbox", b"read here"));
    a.mark_all_read(&me, &inbox).unwrap();
    let _ = a.absorb(NOW, &read.delta).unwrap();
    assert_eq!(
        (a.board().len(), a.board().unread_count(&me, &inbox)),
        (2, 0)
    );
}

/// Its first frames join nothing yet, and a board at its ceiling must still take them the first time.
#[test]
fn a_repair_closes_the_last_gap_a_board_may_have_in_one_round() {
    let strict = Limits {
        max_gaps: 1,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, strict), station(2, strict));
    let sent = [(); 5].map(|()| post(&mut a, NOW, draft("inbox", &[7; 4_000])));
    let _ = b.absorb(NOW, &sent[4].delta).unwrap();
    let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    assert_eq!(owed.frames(&strict).len(), 2);
    repair(&mut b, &mut a);
    assert_eq!(shared(b.board()), shared(a.board()));
}

/// Where nobody has the first write, what follows it stays past a gap. At its ceiling a board takes only
/// the frame that joins what it has, and the rest over the next rounds.
#[test]
fn a_repair_past_a_lost_write_still_arrives() {
    let strict = Limits {
        max_gaps: 1,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(2, strict), station(3, strict));
    let mut writer = station(1, strict);
    let sent = [(); 9].map(|()| post(&mut writer, NOW, draft("inbox", &[7; 4_000])));
    for sent in &sent[1..] {
        let _ = a.absorb(NOW, &sent.delta).unwrap();
    }
    let _ = b.absorb(NOW, &sent[8].delta).unwrap();
    let past = Refusal::Limit {
        limit: Limit::Gaps,
        max: 1,
    };
    let mut rounds = 0;
    while a.board().seen() != b.board().seen() {
        rounds += 1;
        for frame in saved(&mut a)
            .owed(&saved(&mut b).beacon())
            .unwrap()
            .frames(&strict)
        {
            let heard = b.absorb(NOW, &decode(&frame, &strict));
            assert!(heard.is_ok() || heard == Err(past));
        }
        assert!(rounds <= 8, "no nearer");
    }
    assert!(rounds > 1);
    assert_eq!(shared(b.board()), shared(a.board()));
}

/// Many stations, none with a gap: nothing here counts against a ceiling of none.
#[test]
fn a_journal_of_many_stations_replays_with_no_gap_allowed() {
    let strict = Limits {
        max_stations: 2_000,
        max_gaps: 0,
        max_frame_bytes: 1 << 17,
        ..Limits::default()
    };
    let mut heard = station(9_999, strict);
    let before = heard.board().snapshot();
    let entries: Vec<_> = (1..=1_500)
        .map(|id| {
            let to = draft(&format!("m{}", id % 9), b"");
            let sent = post(&mut station(id, strict), NOW, to);
            let _ = heard.absorb(NOW, &sent.delta).unwrap();
            entry(&sent.delta)
        })
        .collect();
    let back = replay(heard.id(), strict, &before, &entries).unwrap();
    assert_eq!(back.board(), heard.board());
}

/// Oldest first, so none is refused over a gap that a later one fills.
#[test]
fn atoms_come_in_order() {
    let strict = Limits {
        max_gaps: 0,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, strict), station(2, strict));
    let sent = [(); 3].map(|()| a.send(NOW, draft("inbox", b"x")).unwrap());
    a.retire([sent[1].id]).unwrap();
    let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    for (atom, sent) in owed.atoms().zip(&sent) {
        let _ = b.absorb(NOW, &atom).unwrap();
        assert_eq!(b.board().seen().latest(1), Some(sent.id.dot()));
    }
    assert_eq!(shared(b.board()), shared(a.board()));
}

/// How many stations a board knows says nothing of how large its frames must be.
#[test]
fn thousands_of_dead_stations_need_no_larger_frame() {
    let limits = Limits::default();
    let least = tight(Limits {
        max_payload_bytes: 4,
        ..limits
    });
    // Numbered in turn, and as far apart as chance would have them.
    for step in [1, 0x9e37_79b1_u32] {
        let writes = |n: u32| {
            let mut writer = station(n.wrapping_mul(step), limits);
            post(&mut writer, NOW, draft("inbox", b"mail"))
        };
        let (mut a, mut b) = (station(u32::MAX, limits), station(u32::MAX - 1, limits));
        for n in 1..=4_095 {
            let sent = writes(n);
            let _ = a.absorb(NOW, &sent.delta).unwrap();
            a.retire([sent.id]).unwrap();
        }
        repair(&mut b, &mut a);
        assert_eq!(shared(a.board()), shared(b.board()));

        // One more comes, and `b` misses it. None comes after that.
        let _ = a.absorb(NOW, &writes(4_096).delta).unwrap();
        let full = full(Limit::Stations, limits.max_stations);
        assert_eq!(a.absorb(NOW, &writes(4_097).delta), Err(full));
        let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
        assert_eq!(owed.frames(&limits).len(), 1);
        let [mut a, mut b] = [&a, &b].map(|station| {
            let snapshot = station.board().snapshot();
            let mut back = restore(station.id(), &snapshot, &least).unwrap();
            let _ = save(&mut back);
            back
        });
        repair(&mut b, &mut a);
        assert_eq!(shared(a.board()), shared(b.board()));
    }
}

/// A station that heard all of `sent` at once.
fn heard(id: u32, limits: Limits, sent: &Delta) -> Station {
    let mut board = station(id, limits);
    let _ = board.absorb(NOW, sent).unwrap();
    board
}

fn both(limits: Limits, sent: &Delta) -> [Station; 2] {
    [1, 2].map(|id| heard(id, limits, sent))
}

/// A row that lists its runs shows what is missing there, so no more is sent, and whoever answers has
/// nothing to ask.
#[test]
fn a_missed_message_costs_nothing_but_itself() {
    let limits = Limits::default();
    let mut writer = station(3, limits);
    let mut sent: Vec<_> = (0..200)
        .map(|_| post(&mut writer, NOW, draft("inbox", b"mail")))
        .collect();
    let read = news_of(&mut writer, |writer| writer.retire([sent[99].id]));
    let missed = sent.remove(100);
    let news = sent.iter().map(|sent| &sent.delta).chain([&read]);
    let [mut a, mut b] = both(limits, &Delta::join(BoardId::ZERO, news.cloned()).unwrap());
    let _ = a.absorb(NOW, &missed.delta).unwrap();
    let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
    assert_eq!(owed.atoms().count(), 1);
    assert!(!a.board().is_behind(&saved(&mut b).beacon()).unwrap());
    assert!(b.board().is_behind(&saved(&mut a).beacon()).unwrap());
    assert_eq!(b.absorb(NOW, &owed).unwrap().arrived, [missed.id]);
    assert_eq!(shared(a.board()), shared(b.board()));
}

/// A printed row does not tell which side is behind. One board refuses a message, and both lag for as long
/// as it does.
#[test]
fn one_refusing_board_keeps_both_lagging() {
    let limits = Limits {
        max_messages_per_box: 1,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, limits), station(2, Limits::default()));
    let mut writer = station(3, Limits::default());
    let _ = post(&mut a, NOW, draft("inbox", b"kept"));
    let read = post(&mut writer, NOW, draft("other", b"read"));
    let _ = a.absorb(NOW, &read.delta).unwrap();
    a.retire([read.id]).unwrap();
    repair(&mut b, &mut a);
    let more = post(&mut writer, NOW, draft("inbox", b"more"));
    let _ = b.absorb(NOW, &more.delta).unwrap();
    let beacons = [saved(&mut a).beacon(), saved(&mut b).beacon()];
    assert!(a.board().is_behind(&beacons[1]).unwrap() && b.board().is_behind(&beacons[0]).unwrap());
    assert!(saved(&mut a).owed(&beacons[1]).unwrap().is_empty());
    let owed = saved(&mut b).owed(&beacons[0]).unwrap();
    assert_eq!(a.absorb(NOW, &owed), Err(full(Limit::MessagesPerBox, 1)));
    // Nothing has changed, so the next beacons say the same.
    assert_eq!(saved(&mut a).beacon(), beacons[0]);
}

/// An answer names what shares a row with a removal, and nothing else that the same station wrote.
#[test]
fn one_removal_on_each_side_costs_one_row() {
    let limits = Limits::default();
    let mut writer = station(3, limits);
    let mut mailboxes = (0..8).cycle().map(|n| format!("inbox:{n}"));
    let sent = (0..limits.max_total_messages).map(|_| {
        let mail = draft(&mailboxes.next().unwrap(), b"mail");
        writer.send(NOW, mail).unwrap().id
    });
    let sent: Vec<_> = sent.collect();
    let all = save(&mut writer);
    // In two rows, and in one, which has 65 live records on either side.
    for (one, other, named) in [(100, 4_000, [1, 1]), (100, 101, [66, 66])] {
        let [mut a, mut b] = both(limits, &all);
        a.retire([sent[one]]).unwrap();
        b.retire([sent[other]]).unwrap();
        let owed = [
            saved(&mut a).owed(&saved(&mut b).beacon()).unwrap(),
            saved(&mut b).owed(&saved(&mut a).beacon()).unwrap(),
        ];
        for owed in &owed {
            assert_eq!(owed.frames(&limits).len(), 1);
        }
        assert_eq!(owed.each_ref().map(|owed| owed.atoms().count()), named);
        let _ = b.absorb(NOW, &owed[0]).unwrap();
        let _ = a.absorb(NOW, &owed[1]).unwrap();
        assert_eq!(shared(a.board()), shared(b.board()));
    }
}

/// Sixteen stations with 250 gaps each. A beacon has no room for 4,000 runs, so of most rows it gives
/// a print, and an answer repeats one of these.
#[test]
fn a_gappy_board_repairs_one_message_in_two_frames() {
    let limits = Limits::default();
    let mut news = Vec::new();
    for id in 3..19 {
        let mut writer = station(id, limits);
        for _ in 0..250 {
            let _ = post(&mut writer, NOW, draft("lost", b""));
            let mail = draft(&format!("inbox:{id}"), &[7; 200]);
            news.push(post(&mut writer, NOW, mail));
        }
    }
    let all = Delta::join(BoardId::ZERO, news.iter().map(|sent| sent.delta.clone())).unwrap();
    let mut a = heard(1, limits, &all);
    assert_eq!(a.board().seen().run_count(), 4_000);
    for missed in [0, 2_000, 3_999] {
        let rest = news.iter().enumerate().filter(|(at, _)| *at != missed);
        let rest = Delta::join(BoardId::ZERO, rest.map(|(_, sent)| sent.delta.clone())).unwrap();
        let mut b = heard(2, limits, &rest);
        let owed = saved(&mut a).owed(&saved(&mut b).beacon()).unwrap();
        assert!(owed.frames(&limits).len() <= 2);
        repair(&mut b, &mut a);
        assert_eq!(shared(a.board()), shared(b.board()));
    }
}

/// Equal limits do not keep two full boards alike. Each has taken the newcomer that it heard first, and
/// refuses the other. Only more room on both helps.
#[test]
fn boards_that_fill_up_apart_need_more_room_to_agree() {
    let strict = Limits {
        max_stations: 3,
        ..Limits::default()
    };
    let (mut a, mut b) = (station(1, strict), station(2, strict));
    let sent = [3, 4].map(|id| post(&mut station(id, strict), NOW, draft("inbox", b"mail")));
    let own = post(&mut a, NOW, draft("inbox", b"mail"));
    let _ = b.absorb(NOW, &own.delta).unwrap();
    let own = post(&mut b, NOW, draft("inbox", b"mail"));
    let _ = a.absorb(NOW, &own.delta).unwrap();
    let _ = a.absorb(NOW, &sent[0].delta).unwrap();
    let _ = b.absorb(NOW, &sent[1].delta).unwrap();
    let owed = [
        saved(&mut a).owed(&saved(&mut b).beacon()).unwrap(),
        saved(&mut b).owed(&saved(&mut a).beacon()).unwrap(),
    ];
    let full = full(Limit::Stations, 3);
    assert_eq!(b.absorb(NOW, &owed[0]), Err(full));
    assert_eq!(a.absorb(NOW, &owed[1]), Err(full));

    let raised = Limits {
        max_stations: 4,
        ..strict
    };
    let [mut a, mut b] = [&a, &b].map(|full| {
        let snapshot = full.board().snapshot();
        restore(full.id(), &snapshot, &raised).unwrap()
    });
    repair(&mut b, &mut a);
    repair(&mut a, &mut b);
    assert_eq!(shared(a.board()), shared(b.board()));
}

/// As many as the default ceiling allows come one after another. Each writes to the hub, marks the mailbox
/// read, forgets that, and is gone. The hub reads what it wrote and retires it. That leaves a span of each
/// on disk, and next to nothing in what is said later.
#[test]
fn a_fleet_that_comes_and_goes_costs_a_span_for_each_station() {
    const SPAN: usize = 8;
    let limits = Limits::default();
    let (hubs, inbox) = (address("hub"), address("inbox"));
    let (mut hub, mut peer) = (station(u32::MAX, limits), station(u32::MAX - 1, limits));
    let _ = post(&mut hub, NOW, draft("other", b"kept"));
    // Returns the bytes of the news that the hub has read it.
    let life = |hub: &mut Station, n: u32| {
        let mut agent = station(n.wrapping_mul(0x9e37_79b1), limits);
        let sent = agent.send(NOW, draft("inbox", b"mail")).unwrap().id;
        agent.mark_all_read(&address("agent"), &inbox).unwrap();
        agent.forget_read(&address("agent"), &inbox).unwrap();
        let _ = hub.absorb(NOW, &save(&mut agent)).unwrap();
        let read = news_of(hub, |hub| hub.mark_all_read(&hubs, &inbox));
        hub.retire([sent]).unwrap();
        let _ = save(hub);
        read.frames(&limits).concat().len()
    };
    let most = limits.max_stations as u32 - 2;
    let few = (1..=16).map(|n| life(&mut hub, n)).max().unwrap();
    let small = hub.board().snapshot().len();
    let many = (17..=most).map(|n| life(&mut hub, n)).max().unwrap();
    // Only the counters of the hub are longer now.
    assert!(many <= few + 8, "{many} B, and {few} at first");
    let grown = hub.board().snapshot().len() - small;
    assert!(grown <= SPAN * (most as usize - 16) + 8, "{grown} B");

    // The peer missed all of it, and then one message. Either answer names one row at most.
    repair(&mut peer, &mut hub);
    assert_eq!(shared(peer.board()), shared(hub.board()));
    let _ = hub.send(NOW, draft("inbox", b"missed")).unwrap();
    let owed = [
        saved(&mut hub).owed(&saved(&mut peer).beacon()).unwrap(),
        saved(&mut peer).owed(&saved(&mut hub).beacon()).unwrap(),
    ];
    for owed in owed {
        assert!(owed.frames(&limits).concat().len() < 1_024);
    }
    let _ = post(&mut peer, NOW, draft("inbox", b"the last station"));
    let stranger = post(
        &mut station(1, limits),
        NOW,
        draft("inbox", b"one too many"),
    );
    let full = full(Limit::Stations, limits.max_stations);
    assert_eq!(peer.board().seen().station_count(), limits.max_stations);
    assert_eq!(peer.absorb(NOW, &stranger.delta), Err(full));
}

fn assert_strictly_authored_by(delta: &Delta, station_id: u32) {
    for (id, _) in delta.messages() {
        assert_eq!(id.station().get(), station_id);
    }
    for (dot, _, _, _) in delta.labels() {
        assert_eq!(dot.station(), station_id);
    }
    for (dot, _, _) in delta.read_marks() {
        assert_eq!(dot.station(), station_id);
    }
    for dot in delta.withheld_dots() {
        assert_eq!(dot.station(), station_id);
    }
    for run in delta.retired_runs() {
        assert_eq!(run.station(), station_id);
    }
}

#[test]
fn owed_authored_converges_in_either_sync_order_under_direct_origin_constraints() {
    let limits = Limits::default();
    let mut hub = station(1, limits);
    let mut worker_a = station(2, limits);
    let mut worker_b = station(3, limits);

    // Seed shared state across all three stations, including a prior retirement from worker_a.
    let task_b = post(&mut hub, NOW, draft("worker-b", b"task-b")).id;
    let _hub_keep = post(&mut hub, NOW + 1, draft("worker-a", b"keep")).id;
    let a_old = post(&mut worker_a, NOW + 2, draft("hub", b"a-old")).id;
    worker_a.retire([a_old]).unwrap();
    let _ = save(&mut worker_a);
    let b_old = post(&mut worker_b, NOW + 3, draft("hub", b"b-old")).id;
    repair(&mut hub, &mut worker_a);
    repair(&mut hub, &mut worker_b);
    repair(&mut worker_a, &mut hub);
    repair(&mut worker_b, &mut hub);
    assert!(
        worker_b.board().message(task_b).is_some(),
        "worker_b must hold hub's task_b before partition"
    );

    // Partition worker_b while hub retires task_b and adds a topic label (Rest::Level: same live
    // count, different row print), and worker_b concurrently writes and retires its own older dot.
    {
        let mut batch = hub.batch();
        batch.retire([task_b]).unwrap();
        batch
            .label(
                &address("hub"),
                &Subject::Topic(fora::Topic::new("status").unwrap()),
                &Label::new("pin").unwrap(),
            )
            .unwrap();
        batch.commit();
    }
    let _ = save(&mut hub);
    let _ = post(&mut worker_a, NOW + 4, draft("hub", b"from-a"));
    repair(&mut hub, &mut worker_a);

    worker_b.retire([b_old]).unwrap();
    let _b_new = worker_b
        .send(NOW + 5, draft("hub", b"b-during-partition"))
        .unwrap();
    let _ = save(&mut worker_b);

    // WrongBoard still fails closed on owed_authored.
    let other_board = BoardId::from_bytes([9u8; 16]);
    let mut foreign = Station::new(other_board, 1.try_into().unwrap(), &limits).unwrap();
    let _ = foreign.snapshot().done();
    let foreign_beacon = foreign.saved().unwrap().beacon();
    assert_eq!(
        saved(&mut worker_b).owed_authored(&foreign_beacon),
        Err(Refusal::WrongBoard {
            expected: BoardId::ZERO,
            actual: other_board,
        })
    );

    // Order A: worker_b -> hub FIRST using owed_authored, then hub -> worker_b using owed.
    let mut hub_a = Station::recover(
        BoardId::ZERO,
        1.try_into().unwrap(),
        &hub.board().snapshot(),
        &Journal::default(),
        &limits,
    )
    .unwrap();
    let _ = hub_a.snapshot().done();
    let mut wb_a = Station::recover(
        BoardId::ZERO,
        3.try_into().unwrap(),
        &worker_b.board().snapshot(),
        &Journal::default(),
        &limits,
    )
    .unwrap();
    let _ = wb_a.snapshot().done();

    let wb_to_hub = saved(&mut wb_a)
        .owed_authored(&saved(&mut hub_a).beacon())
        .unwrap();
    assert_strictly_authored_by(&wb_to_hub, 3);
    let _ = hub_a.absorb(NOW + 10, &wb_to_hub).unwrap();
    let _ = save(&mut hub_a);

    let hub_to_wb = saved(&mut hub_a).owed(&saved(&mut wb_a).beacon()).unwrap();
    let _ = wb_a.absorb(NOW + 10, &hub_to_wb).unwrap();
    let _ = save(&mut wb_a);
    assert_eq!(shared(hub_a.board()), shared(wb_a.board()));
    assert!(
        saved(&mut wb_a)
            .owed_authored(&saved(&mut hub_a).beacon())
            .unwrap()
            .is_empty()
    );

    // Order B: hub -> worker_b FIRST, then worker_b -> hub using owed_authored.
    let hub_to_wb_b = saved(&mut hub)
        .owed(&saved(&mut worker_b).beacon())
        .unwrap();
    let _ = worker_b.absorb(NOW + 10, &hub_to_wb_b).unwrap();
    let _ = save(&mut worker_b);

    let wb_to_hub_b = saved(&mut worker_b)
        .owed_authored(&saved(&mut hub).beacon())
        .unwrap();
    assert_strictly_authored_by(&wb_to_hub_b, 3);
    let _ = hub.absorb(NOW + 10, &wb_to_hub_b).unwrap();
    let _ = save(&mut hub);

    assert_eq!(shared(hub.board()), shared(worker_b.board()));
    assert_eq!(shared(hub.board()), shared(hub_a.board()));

    // Dense unlisted rows: even with a tight frame budget forcing unlisted rows, owed_authored
    // never leaks foreign live records, withheld probes, or retirements.
    let tight = Limits {
        max_payload_bytes: 512,
        max_frame_bytes: 1_024,
        ..limits
    };
    let mut dense_hub = station(1, tight);
    let mut dense_edge = station(2, tight);
    for i in 0..40u64 {
        let _ = dense_hub
            .send(NOW + i, draft("box", b"hub-dense-row-fill"))
            .unwrap();
    }
    let _ = save(&mut dense_hub);
    repair(&mut dense_edge, &mut dense_hub);
    assert_eq!(dense_edge.board().len(), 40);
    let _ = dense_hub
        .send(NOW + 50, draft("box", b"hub-new-after-sync"))
        .unwrap();
    let _ = save(&mut dense_hub);
    let _ = dense_edge
        .send(NOW + 51, draft("box", b"edge-new-after-sync"))
        .unwrap();
    let _ = save(&mut dense_edge);

    let edge_ans = saved(&mut dense_edge)
        .owed_authored(&saved(&mut dense_hub).beacon())
        .unwrap();
    assert_strictly_authored_by(&edge_ans, 2);
    let _ = dense_hub.absorb(NOW + 60, &edge_ans).unwrap();
    let _ = save(&mut dense_hub);
    let hub_ans = saved(&mut dense_hub)
        .owed(&saved(&mut dense_edge).beacon())
        .unwrap();
    let _ = dense_edge.absorb(NOW + 60, &hub_ans).unwrap();
    let _ = save(&mut dense_edge);
    assert_eq!(shared(dense_hub.board()), shared(dense_edge.board()));
}

#[test]
fn reseed_rolls_epoch_cleanly_with_zero_retired_residue() {
    let limits = Limits::default();
    let mut s1 = station(1, limits);
    let mut s2 = station(2, limits);
    let mut s3 = station(3, limits);
    let mut s4 = station(4, limits);

    // Build churn across 4 stations (retired heartbeats + departed station s4).
    let mut hb = s1
        .send(
            NOW,
            Draft::new(
                address("hub"),
                address("s1"),
                fora::Topic::new("hb").unwrap(),
                b"hb-0",
            )
            .with_kind(2),
        )
        .unwrap()
        .id;
    for i in 1..=50u64 {
        hb = s1
            .supersede(
                NOW + i,
                hb,
                Draft::new(
                    address("hub"),
                    address("s1"),
                    fora::Topic::new("hb").unwrap(),
                    format!("hb-{i}").into_bytes(),
                )
                .with_kind(2),
            )
            .unwrap()
            .id;
    }
    let _ = save(&mut s1);

    // Station 4 sends and retires one message, leaving a permanently occupied station slot.
    let s4_msg = post(&mut s4, NOW + 60, draft("inbox", b"ephemeral")).id;
    s4.retire([s4_msg]).unwrap();
    let _ = save(&mut s4);

    // Thread A: intact root + two replies.
    let a_root = post(&mut s1, NOW + 70, draft("inbox", b"thread-a-root")).id;
    let r = s1.board().reply_to(a_root).unwrap();
    let a_r1 = post(
        &mut s1,
        NOW + 71,
        draft("inbox", b"thread-a-r1").with_reply(r),
    )
    .id;
    let r = s1.board().reply_to(a_r1).unwrap();
    let _a_r2 = post(
        &mut s1,
        NOW + 72,
        draft("inbox", b"thread-a-r2").with_reply(r),
    )
    .id;

    // Thread B: root retired, two surviving replies (one replying to root, one to r1).
    let b_root = post(&mut s1, NOW + 80, draft("inbox", b"thread-b-root")).id;
    let r = s1.board().reply_to(b_root).unwrap();
    let b_r1 = post(
        &mut s1,
        NOW + 81,
        draft("inbox", b"thread-b-r1").with_reply(r),
    )
    .id;
    let r = s1.board().reply_to(b_r1).unwrap();
    let _b_r2 = post(
        &mut s1,
        NOW + 82,
        draft("inbox", b"thread-b-r2").with_reply(r),
    )
    .id;
    let r = s1.board().reply_to(b_root).unwrap();
    let _b_r3 = post(
        &mut s1,
        NOW + 83,
        draft("inbox", b"thread-b-r3").with_reply(r),
    )
    .id;

    // Thread C: labeled thread whose only message is retired (label must be dropped on reseed).
    let c_root = post(&mut s1, NOW + 90, draft("inbox", b"thread-c-dead")).id;
    s1.label(
        &address("alice"),
        &Subject::Thread(ThreadId::new(c_root)),
        &Label::new("dead-thread").unwrap(),
    )
    .unwrap();
    s1.label(
        &address("alice"),
        &Subject::Thread(ThreadId::new(b_root)),
        &Label::new("surviving-b").unwrap(),
    )
    .unwrap();
    s1.label(
        &address("alice"),
        &Subject::Topic(fora::Topic::new("empty-topic").unwrap()),
        &Label::new("keep-topic").unwrap(),
    )
    .unwrap();
    s1.retire([b_root, c_root]).unwrap();
    let _ = save(&mut s1);

    repair(&mut s2, &mut s1);
    repair(&mut s3, &mut s1);
    repair(&mut s1, &mut s4);

    // Concurrent identical label from s2 and s3 on a_root -> 2 records before, 1 after reseed.
    let pin = Label::new("pin").unwrap();
    s2.label(&address("alice"), &Subject::Message(a_root), &pin)
        .unwrap();
    s3.label(&address("alice"), &Subject::Message(a_root), &pin)
        .unwrap();
    // Mark a_root and a_r1 read by bob (plus ghost reader reading only retired s4_msg? Mark bob
    // on two stations concurrently to test collapsing).
    s2.mark_read(&address("bob"), &address("inbox"), [a_root])
        .unwrap();
    s3.mark_read(&address("bob"), &address("inbox"), [a_r1])
        .unwrap();
    let _ = save(&mut s2);
    let _ = save(&mut s3);
    repair(&mut s1, &mut s2);
    repair(&mut s1, &mut s3);

    let old = s1.board();
    assert_eq!(old.seen().station_count(), 4);
    assert!(old.seen().runs().map(|r| r.width()).sum::<u64>() > (old.len() + 40) as u64);

    // Fail-closed checks: SameBoard, invalid Limits, tighter Limits.
    assert_eq!(
        old.reseed(BoardId::ZERO, 9.try_into().unwrap(), &limits),
        Err(fora::RestoreError::Refused(Refusal::SameBoard(
            BoardId::ZERO
        )))
    );
    let bad_limits = Limits {
        max_frame_bytes: 64,
        ..limits
    };
    assert!(matches!(
        old.reseed(
            BoardId::from_bytes([2u8; 16]),
            9.try_into().unwrap(),
            &bad_limits
        ),
        Err(fora::RestoreError::Limits(_))
    ));
    let too_small = Limits {
        max_total_messages: 1,
        ..limits
    };
    assert_eq!(
        old.reseed(
            BoardId::from_bytes([2u8; 16]),
            9.try_into().unwrap(),
            &too_small
        ),
        Err(fora::RestoreError::Refused(Refusal::Limit {
            limit: Limit::TotalMessages,
            max: 1,
        }))
    );

    // Perform epoch rollover onto next_board under station 9.
    let next_board = BoardId::from_bytes([7u8; 16]);
    let mut next = old
        .reseed(next_board, 9.try_into().unwrap(), &limits)
        .unwrap();
    assert!(
        next.saved().is_none(),
        "reseeded station must save snapshot before speaking"
    );
    let _ = next.snapshot().done();

    let nb = next.board();
    assert_eq!(nb.board_id(), next_board);
    assert!(nb.horizon() >= old.horizon());
    assert_eq!(nb.len(), old.len());
    // Canonical snapshot round-trips identically through Board::restore.
    let reseeded_snap = nb.snapshot();
    assert_eq!(
        Board::restore(next_board, &reseeded_snap, &limits).unwrap(),
        *nb
    );
    // Zero retired DotRuns residue: 1 station, 1 contiguous run, seen == live records.
    assert_eq!(nb.seen().station_count(), 1);
    assert_eq!(nb.seen().run_count(), 1);
    let expected_live_records = (nb.len() + nb.label_count() + nb.read_mark_count()) as u64;
    assert_eq!(
        nb.seen().runs().map(|r| r.width()).sum::<u64>(),
        expected_live_records
    );
    // Concurrent duplicate labels and read marks collapsed cleanly.
    assert_eq!(nb.label_count(), 3); // pin on a_root, surviving-b on Thread B, keep-topic
    assert_eq!(nb.read_mark_count(), 1);

    // Exact message content & canonical timeline order preserved 1-to-1.
    let old_entries: Vec<_> = old.query(Query::all()).collect();
    let new_entries: Vec<_> = nb.query(Query::all()).collect();
    assert_eq!(old_entries.len(), new_entries.len());
    for (oe, ne) in old_entries.iter().zip(new_entries.iter()) {
        assert_eq!(ne.message.stamp.station_id(), 9);
        assert!(ne.message.stamp.physical() >= oe.message.stamp.physical());
        assert_eq!(oe.message.to, ne.message.to);
        assert_eq!(oe.message.from, ne.message.from);
        assert_eq!(oe.message.topic, ne.message.topic);
        assert_eq!(oe.message.kind, ne.message.kind);
        assert_eq!(oe.message.body, ne.message.body);
        assert_eq!(
            old.has_read(&address("bob"), oe.id),
            nb.has_read(&address("bob"), ne.id)
        );
        // Every surviving reply must attach to a live parent in its own thread.
        if let Some(reply) = ne.message.reply {
            assert_ne!(reply.parent, ne.id);
            let parent = nb.message(reply.parent).expect("parent must be live");
            assert_eq!(
                parent
                    .reply
                    .map_or(ThreadId::new(reply.parent), |r| r.thread),
                reply.thread
            );
        }
    }
    assert_eq!(
        nb.unread_count(&address("bob"), &address("inbox")),
        old.unread_count(&address("bob"), &address("inbox"))
    );

    // Thread B's three surviving replies still share one thread whose root has reply == None
    // and bears the remapped "surviving-b" thread label.
    let b_survivors: Vec<_> = new_entries
        .iter()
        .filter(|e| e.message.body.starts_with(b"thread-b-"))
        .collect();
    assert_eq!(b_survivors.len(), 3);
    let b_new_thread = b_survivors[0].thread();
    assert!(b_survivors[0].message.reply.is_none());
    for e in &b_survivors[1..] {
        assert_eq!(e.thread(), b_new_thread);
    }
    assert!(
        nb.labels(&address("alice"), &Subject::Thread(b_new_thread))
            .any(|l| l.as_str() == "surviving-b")
    );

    // Old-epoch delta and beacon fail closed with WrongBoard.
    let old_horizon = old.horizon();
    let old_beacon = saved(&mut s1).beacon();
    assert_eq!(
        next.board().is_behind(&old_beacon),
        Err(Refusal::WrongBoard {
            expected: next_board,
            actual: BoardId::ZERO,
        })
    );

    // New writes advance monotonically past old horizon and replicate to a peer on next_board.
    let after = next.send(0, draft("inbox", b"epoch-2-msg")).unwrap();
    assert!(after.stamp > old_horizon);
    let _delta = save(&mut next);
    let mut peer2 = Station::new(next_board, 10.try_into().unwrap(), &limits).unwrap();
    let _ = peer2.snapshot().done();
    let owed = next
        .saved()
        .unwrap()
        .owed(&peer2.saved().unwrap().beacon())
        .unwrap();
    let _ = peer2.absorb(u64::MAX, &owed).unwrap();
    assert_eq!(peer2.board().len(), next.board().len());

    // Reseeding an empty board with retired stations frees all station slots and preserves horizon.
    let empty_next = BoardId::from_bytes([8u8; 16]);
    let mut empty_reseeded = s4
        .board()
        .reseed(empty_next, 1.try_into().unwrap(), &limits)
        .unwrap();
    let _ = empty_reseeded.snapshot().done();
    // s4 had seen s1..s4 before repair; test a truly empty retired board directly.
    let mut lone = station(1, limits);
    let m = post(&mut lone, NOW + 500, draft("inbox", b"bye")).id;
    lone.retire([m]).unwrap();
    let _ = save(&mut lone);
    let rolled = lone
        .board()
        .reseed(empty_next, 1.try_into().unwrap(), &limits)
        .unwrap();
    assert_eq!(rolled.board().seen().run_count(), 0);
    assert_eq!(rolled.board().seen().station_count(), 0);
    assert_eq!(rolled.board().horizon(), lone.board().horizon());
}

#[test]
fn glance_with_journal_reuses_snapshot_replaces_prior_overlay_and_checks_board_id() {
    let limits = Limits::default();
    let board = BoardId::from_bytes([0x55; 16]);
    let mut s = Station::new(board, 1.try_into().unwrap(), &limits).unwrap();
    let _ = s.snapshot().done();
    let alice = address("alice");

    // Record a pre-snapshot message `m0` in an older journal entry, then retire `m0` before
    // taking the base snapshot. Replaying that older journal entry via `with_journal` must filter
    // `m0` against the snapshot's seen spans and never resurrect it.
    let m0 = s
        .send(NOW, draft("alice", b"retired-before-snap"))
        .unwrap()
        .id;
    let pre_snap_entry = match s.save() {
        fora::Save::Entry(e) => {
            let b = e.bytes().to_vec();
            let _ = e.done();
            b
        }
        other => panic!("expected journal entry, got {other:?}"),
    };
    s.retire([m0]).unwrap();
    let m1 = s.send(NOW + 1, draft("alice", b"in-snap")).unwrap().id;
    let _ = s.snapshot().done();
    let snap = s.board().snapshot();
    let base = Glance::new(board, &snap, &Journal::default()).unwrap();
    assert_eq!(base.unread(&alice, &alice).len(), 1);
    assert_eq!(base.unread(&alice, &alice)[0].id, m1);

    let pre_snap_j = Journal::read(&pre_snap_entry).unwrap();
    let g_pre = base.with_journal(&pre_snap_j).unwrap();
    assert_eq!(g_pre.unread(&alice, &alice).len(), 1);
    assert_eq!(g_pre.unread(&alice, &alice)[0].id, m1);

    // Append m2 to journal and overlay via with_journal.
    let m2 = s.send(NOW + 2, draft("alice", b"jrn-1")).unwrap().id;
    let journal_bytes = match s.save() {
        fora::Save::Entry(e) => {
            let b = e.bytes().to_vec();
            let _ = e.done();
            b
        }
        other => panic!("expected journal entry, got {other:?}"),
    };
    let j1 = Journal::read(&journal_bytes).unwrap();
    let g1 = base.with_journal(&j1).unwrap();
    assert_eq!(g1.unread(&alice, &alice).len(), 2);
    assert_eq!(
        g1.unread(&alice, &alice),
        Glance::new(board, &snap, &j1)
            .unwrap()
            .unread(&alice, &alice)
    );

    // Append retirement of m1 + send m3; calling g1.with_journal(&j2) replaces g1's overlay cleanly
    // instead of stacking, and calling g1.with_journal(&Journal::default()) reverts to snapshot-only.
    let _m3 = s
        .supersede(NOW + 3, m1, draft("alice", b"jrn-2"))
        .unwrap()
        .id;
    let mut journal_bytes2 = journal_bytes.clone();
    match s.save() {
        fora::Save::Entry(e) => {
            journal_bytes2.extend_from_slice(e.bytes());
            let _ = e.done();
        }
        other => panic!("expected journal entry, got {other:?}"),
    }
    let j2 = Journal::read(&journal_bytes2).unwrap();
    let g2 = g1.with_journal(&j2).unwrap();
    assert_eq!(g2.unread(&alice, &alice).len(), 2);
    assert!(g2.unread(&alice, &alice).iter().all(|u| u.id != m1));
    assert!(g2.unread(&alice, &alice).iter().any(|u| u.id == m2));
    assert_eq!(
        g2.unread(&alice, &alice),
        Glance::new(board, &snap, &j2)
            .unwrap()
            .unread(&alice, &alice)
    );
    let reverted = g2.with_journal(&Journal::default()).unwrap();
    assert_eq!(reverted.unread(&alice, &alice).len(), 1);
    assert_eq!(reverted.unread(&alice, &alice)[0].id, m1);

    // Journal from BoardId::ZERO fails closed against non-zero `board` with DecodeError::WrongBoard.
    let mut foreign = Station::new(BoardId::ZERO, 1.try_into().unwrap(), &limits).unwrap();
    let _ = foreign.snapshot().done();
    let _ = foreign.send(NOW, draft("alice", b"foreign")).unwrap();
    let foreign_entry = match foreign.save() {
        fora::Save::Entry(e) => {
            let b = e.bytes().to_vec();
            let _ = e.done();
            b
        }
        other => panic!("expected journal entry, got {other:?}"),
    };
    let foreign_journal = Journal::read(&foreign_entry).unwrap();
    assert_eq!(
        base.with_journal(&foreign_journal).unwrap_err(),
        fora::DecodeError::WrongBoard {
            expected: board,
            actual: BoardId::ZERO,
        }
    );
}

/// Exhaustively verifies `Station::beacon()` cache invalidation across every single mutating
/// method (`send`, `supersede`, `retire`, `label`, `unlabel`, `mark_read`, `mark_all_read`,
/// `forget_read`, `sweep`, `absorb`, and committed/aborted `batch`) against a freshly recovered
/// cold `Station`.
#[test]
fn station_beacon_cache_invalidates_across_every_mutator() {
    let limits = Limits::default();
    let mut s = station(1, limits);
    let mut peer = station(2, limits);
    let alice = address("alice");
    let pin = Label::new("pin").unwrap();
    let tag_topic = Subject::Topic(fora::Topic::new("news").unwrap());

    let verify_beacon_matches_cold = |st: &mut Station, step: &str| {
        let cached = st.beacon().expect(step).clone();
        assert_eq!(st.saved().expect(step).beacon(), cached, "{step} saved");
        let snap = st.board().snapshot();
        let mut cold =
            Station::recover(BoardId::ZERO, st.id(), &snap, &Journal::default(), &limits).unwrap();
        let _ = cold.snapshot().done();
        assert_eq!(cached, cold.saved().unwrap().beacon(), "{step} cold match");
    };

    // Initial empty beacon warmed.
    verify_beacon_matches_cold(&mut s, "initial");

    // 1. send
    let m1 = s.send(NOW + 1, draft("alice", b"m1")).unwrap().id;
    assert!(s.beacon().is_none(), "send must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "send");

    // 2. supersede
    let m2 = s.supersede(NOW + 2, m1, draft("alice", b"m2")).unwrap().id;
    assert!(s.beacon().is_none(), "supersede must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "supersede");

    // 3. label + no-op duplicate label
    s.label(&alice, &tag_topic, &pin).unwrap();
    assert!(s.beacon().is_none(), "label must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "label");
    s.label(&alice, &tag_topic, &pin).unwrap();
    assert!(s.beacon().is_some(), "duplicate label is a no-op");

    // 4. unlabel + no-op absent unlabel
    s.unlabel(&alice, &tag_topic, &pin).unwrap();
    assert!(s.beacon().is_none(), "unlabel must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "unlabel");
    s.unlabel(&alice, &tag_topic, &pin).unwrap();
    assert!(s.beacon().is_some(), "absent unlabel is a no-op");

    // 5. mark_read
    let m3 = s.send(NOW + 3, draft("alice", b"m3")).unwrap().id;
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "send m3");
    s.mark_read(&alice, &alice, [m2]).unwrap();
    assert!(s.beacon().is_none(), "mark_read must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "mark_read");

    // 6. mark_all_read
    s.mark_all_read(&alice, &alice).unwrap();
    assert!(s.beacon().is_none(), "mark_all_read must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "mark_all_read");

    // 7. forget_read + no-op forget_read
    s.forget_read(&alice, &alice).unwrap();
    assert!(s.beacon().is_none(), "forget_read must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "forget_read");
    s.forget_read(&alice, &alice).unwrap();
    assert!(s.beacon().is_some(), "absent forget_read is a no-op");

    // 8. sweep (no-op then active)
    assert_eq!(s.sweep(|_, _, _, _| false, |_, _, _| false).unwrap(), 0);
    assert!(s.beacon().is_some(), "no-op sweep preserves cache");
    s.label(&alice, &tag_topic, &pin).unwrap();
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "pre-sweep");
    assert_eq!(s.sweep(|_, _, _, _| true, |_, _, _| false).unwrap(), 1);
    assert!(s.beacon().is_none(), "active sweep must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "sweep");

    // 9. retire
    s.retire([m3]).unwrap();
    assert!(s.beacon().is_none(), "retire must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "retire");

    // 10. absorb (new delta invalidates, duplicate delta preserves cache)
    let peer_delta = post(&mut peer, NOW + 10, draft("alice", b"from-peer")).delta;
    let _ = s.absorb(NOW + 10, &peer_delta).unwrap();
    assert!(s.beacon().is_none(), "absorb must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "absorb");
    let _ = s.absorb(NOW + 10, &peer_delta).unwrap();
    assert!(s.beacon().is_some(), "duplicate absorb preserves cache");

    // 11. batch (aborted preserves cache, committed invalidates)
    {
        let mut batch = s.batch();
        let _ = batch.send(NOW + 20, draft("alice", b"aborted")).unwrap();
    }
    assert!(s.beacon().is_some(), "aborted batch preserves cache");
    {
        let mut batch = s.batch();
        let _ = batch.send(NOW + 21, draft("alice", b"committed")).unwrap();
        batch.commit();
    }
    assert!(s.beacon().is_none(), "committed batch must invalidate");
    let _ = save(&mut s);
    verify_beacon_matches_cold(&mut s, "committed batch");
}
