//! Several writes that stand together or not at all.

mod support;

use fora::{Batch, Label, Limit, Limits, MessageId, Query, Refusal, Station, Subject};
use prop::sample::Index;
use proptest::prelude::*;
use support::*;

/// What a station and a batch can both write.
#[derive(Clone, Debug)]
enum Write {
    Send(u8, u8),
    Retire(Index),
    Label(u8, Index),
    Unlabel(u8, Index),
    Read(u8, Index),
    ReadAll(u8, u8),
    Forget(u8, u8),
}

fn write() -> impl Strategy<Value = Write> {
    let pick = any::<Index>;
    prop_oneof![
        5 => (0..3u8, 0..40u8).prop_map(|(to, body)| Write::Send(to, body)),
        3 => pick().prop_map(Write::Retire),
        2 => (0..2u8, pick()).prop_map(|(owner, on)| Write::Label(owner, on)),
        1 => (0..2u8, pick()).prop_map(|(owner, on)| Write::Unlabel(owner, on)),
        2 => (0..2u8, pick()).prop_map(|(by, which)| Write::Read(by, which)),
        1 => (0..2u8, 0..3u8).prop_map(|(by, mailbox)| Write::ReadAll(by, mailbox)),
        1 => (0..2u8, 0..3u8).prop_map(|(by, mailbox)| Write::Forget(by, mailbox)),
    ]
}

/// Makes a write on a station or a batch, which have the same methods and no trait in common.
macro_rules! make {
    ($to:expr, $write:expr) => {{
        let live = ids($to.board(), Query::all());
        // Where nothing is live, an identity that nobody has seen, which is refused.
        let pick = |index: &Index| match live.len() {
            0 => "9:9".parse::<MessageId>().unwrap(),
            len => live[index.index(len)],
        };
        let pin = label(Label::PIN);
        match $write {
            Write::Send(to, body) => {
                let body = vec![*body; usize::from(*body)];
                let to = mailbox(*to);
                $to.send(NOW, draft(to.as_str(), &body)).map(drop)
            }
            Write::Retire(which) => $to.retire([pick(which)]),
            Write::Label(owner, on) => {
                $to.label(&reader(*owner), &Subject::Message(pick(on)), &pin)
            }
            Write::Unlabel(owner, on) => {
                $to.unlabel(&reader(*owner), &Subject::Message(pick(on)), &pin)
            }
            Write::Read(by, which) => {
                let id = pick(which);
                let held = $to.board().message(id).map(|message| message.to.clone());
                let mailbox = held.unwrap_or_else(|| mailbox(0));
                $to.mark_read(&reader(*by), &mailbox, [id])
            }
            Write::ReadAll(by, of) => $to.mark_all_read(&reader(*by), &mailbox(*of)),
            Write::Forget(by, of) => $to.forget_read(&reader(*by), &mailbox(*of)),
        }
    }};
}

/// Ceilings low enough that some writes are refused.
fn few() -> Limits {
    Limits {
        max_messages_per_box: 4,
        max_total_messages: 9,
        max_total_labels: 3,
        max_read_marks: 3,
        ..Limits::default()
    }
}

/// How the station stands when the batch begins.
#[derive(Clone, Copy, Debug)]
enum Before {
    Saved,
    Unsaved,
    /// Only a snapshot will do.
    Failed,
}

fn prepared(before: Before, writes: &[Write]) -> Station {
    let mut one = station(1, few());
    for write in writes {
        let _ = make!(one, write);
    }
    match before {
        Before::Saved => drop(save(&mut one)),
        Before::Unsaved => {}
        Before::Failed => {
            // Not `save`, since there may be nothing to save, and nothing cannot fail.
            drop(one.snapshot());
        }
    }
    one
}

proptest! {
    /// `==` on stations compares what is unsaved too, and whether a snapshot is due.
    #[test]
    fn a_batch_does_what_its_writes_do_or_nothing(
        before in prop::sample::select(vec![Before::Saved, Before::Unsaved, Before::Failed]),
        earlier in prop::collection::vec(write(), 0..20),
        writes in prop::collection::vec(write(), 0..20),
    ) {
        let [mut one, mut other, untouched] = [(); 3].map(|()| prepared(before, &earlier));
        prop_assert_eq!(&one, &untouched);

        let mut dropped = one.batch();
        for write in &writes {
            let _ = make!(dropped, write);
        }
        drop(dropped);
        prop_assert_eq!(&one, &untouched);

        let mut batch = one.batch();
        for write in &writes {
            prop_assert_eq!(make!(batch, write), make!(other, write));
            prop_assert_eq!(batch.board(), other.board());
        }
        batch.commit();
        prop_assert_eq!(&one, &other);
        let [ours, theirs] = [&mut one, &mut other].map(|one| one.snapshot().bytes().to_vec());
        prop_assert_eq!(ours, theirs);
    }
}

/// Puts one message in place of another, as a host would.
fn replace(one: &mut Station, old: MessageId, bodies: &[&[u8]]) -> Result<(), Refusal> {
    let mut batch: Batch<'_> = one.batch();
    batch.retire([old])?;
    for body in bodies {
        let _ = batch.send(NOW, draft("inbox", body))?;
    }
    batch.commit();
    Ok(())
}

#[test]
fn a_batch_given_up_halfway_leaves_nothing_to_save_or_tell() {
    let limits = Limits {
        max_messages_per_box: 1,
        ..Limits::default()
    };
    let (mut one, mut two) = (station(1, limits), station(2, limits));
    let old = post(&mut one, NOW, draft("inbox", b"old"));
    let _ = two.absorb(NOW, &old.delta).unwrap();
    // The second does not fit, after the old one went and the first came.
    let full = Refusal::Limit {
        limit: Limit::MessagesPerBox,
        max: 1,
    };
    assert_eq!(replace(&mut one, old.id, &[b"new", b"more"]), Err(full));
    assert!(one.board().message(old.id).is_some());
    assert!(is_all_saved(&mut one));

    // The identity of the message given up goes to the next one, which peers take like any other.
    replace(&mut one, old.id, &[b"instead"]).unwrap();
    let next = "1:2".parse().unwrap();
    assert_eq!(&*one.board().message(next).unwrap().body, b"instead");
    let _ = two.absorb(NOW, &save(&mut one)).unwrap();
    assert_eq!(shared(two.board()), shared(one.board()));
}

#[test]
fn what_a_batch_wrote_is_one_entry() {
    let mut one = station(1, Limits::default());
    let mut disk = Disk {
        snapshot: one.board().snapshot(),
        journal: Vec::new(),
        board: one.board().clone(),
    };
    let old = one.send(NOW, draft("inbox", b"old")).unwrap().id;
    let _ = disk.save(&mut one);
    let kept = disk.journal.len();
    replace(&mut one, old, &[b"new"]).unwrap();
    let _ = disk.save(&mut one);
    // Cut anywhere, it recovers what was there before.
    for cut in [kept, kept + 1, disk.journal.len() - 1] {
        let short = Disk {
            snapshot: disk.snapshot.clone(),
            journal: disk.journal[..cut].to_vec(),
            board: disk.board.clone(),
        };
        let recovered = short.recover(one.id()).unwrap();
        assert_eq!(ids(recovered.board(), Query::all()), [old]);
    }
    let recovered = disk.recover(one.id()).unwrap();
    assert_eq!(recovered.board(), one.board());
}

#[test]
fn sweep_retires_selected_labels_and_read_marks_atomically_and_preserves_noop_saved() {
    let limits = Limits::default();
    let (mut one, mut two) = (station(1, limits), station(2, limits));
    let alice = address("alice");
    let bob = address("bob");
    let pin = label("pin");
    let mute = label("mute");
    let t_old = topic("old");
    let t_keep = topic("keep");

    let msg = post(&mut one, NOW, draft("alice", b"hi"));
    let _ = two.absorb(NOW, &msg.delta).unwrap();

    // Both stations concurrently add the same topic label and read mark (2 causal supports each).
    one.label(&alice, &fora::Subject::Topic(t_old.clone()), &pin)
        .unwrap();
    one.label(&alice, &fora::Subject::Topic(t_keep.clone()), &mute)
        .unwrap();
    one.mark_all_read(&bob, &alice).unwrap();
    let d1 = save(&mut one);

    two.label(&alice, &fora::Subject::Topic(t_old.clone()), &pin)
        .unwrap();
    two.mark_all_read(&bob, &alice).unwrap();
    let d2 = save(&mut two);

    let _ = one.absorb(NOW, &d2).unwrap();
    let _ = save(&mut one);
    assert!(one.saved().is_some());
    assert_eq!(one.board().label_count(), 3);
    assert_eq!(one.board().read_mark_count(), 2);

    // No-op sweep returns 0 and leaves saved() intact.
    assert_eq!(one.sweep(|_, _, _, _| false, |_, _, _| false), Ok(0));
    assert!(one.saved().is_some());

    // Dropping a Batch::sweep changes nothing.
    {
        let mut batch = one.batch();
        assert_eq!(batch.sweep(|_, _, _, _| true, |_, _, _| true), Ok(5));
    }
    assert_eq!(one.board().label_count(), 3);
    assert_eq!(one.board().read_mark_count(), 2);
    assert!(one.saved().is_some());

    // Board::mailbox_len and Board::topic_len match the live counts and work inside sweep.
    let live_topic = one.board().message(msg.id).unwrap().topic.clone();
    assert_eq!(one.board().mailbox_len(&alice), 1);
    assert_eq!(one.board().mailbox_len(&bob), 0);
    assert_eq!(one.board().topic_len(&t_old), 0);
    assert_eq!(one.board().topic_len(&live_topic), 1);

    // Real sweep retires both concurrent supports of empty topic t_old and both read marks for bob = 4 records.
    let retired = one
        .sweep(
            |board, _, subject, _| matches!(subject, fora::Subject::Topic(t) if *t == t_old && board.topic_len(t) == 0),
            |board, reader, mailbox| *reader == bob && board.unread_count(reader, mailbox) < board.mailbox_len(mailbox),
        )
        .unwrap();
    assert_eq!(retired, 4);
    assert_eq!(one.board().label_count(), 1);
    assert_eq!(one.board().read_mark_count(), 0);
    assert!(one.saved().is_none());

    // After saving, peer two absorbs the sweep and converges identically.
    let swept = save(&mut one);
    let _ = two.absorb(NOW, &d1).unwrap();
    let _ = two.absorb(NOW, &swept).unwrap();
    assert_eq!(shared(one.board()), shared(two.board()));
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(32))]

    /// `Station::sweep` produces the exact same board as manual `Batch` unlabel + forget_read.
    #[test]
    fn sweep_matches_manual_batch_unlabel_and_forget_read(
        script in script(48),
        drop_label_mask: u8,
        drop_read_mask: u8,
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        let snap = fleet.stations[0].board().snapshot();
        let mut via_sweep = restore(9.try_into().unwrap(), &snap, &fleet.limits).unwrap();
        let mut via_batch = restore(9.try_into().unwrap(), &snap, &fleet.limits).unwrap();
        let _ = via_sweep.snapshot().done();
        let _ = via_batch.snapshot().done();

        let pick_label = |_: &fora::Board, owner: &fora::Address, subject: &fora::Subject, lbl: &fora::Label| {
            let h = owner.as_str().len()
                ^ lbl.as_str().len()
                ^ match subject {
                    fora::Subject::Message(id) => id.counter() as usize,
                    fora::Subject::Thread(id) => id.root().counter() as usize,
                    fora::Subject::Topic(t) => t.as_str().len(),
                    _ => 0,
                };
            (drop_label_mask >> (h % 8)) & 1 == 1
        };
        let pick_read = |_: &fora::Board, r: &fora::Address, m: &fora::Address| {
            let h = r.as_str().len() ^ (m.as_str().len() << 1);
            (drop_read_mask >> (h % 8)) & 1 == 1
        };

        let before = via_sweep.board().label_count() + via_sweep.board().read_mark_count();
        let count = via_sweep.sweep(pick_label, pick_read).unwrap();
        let after = via_sweep.board().label_count() + via_sweep.board().read_mark_count();
        proptest::prop_assert_eq!(count, before - after);

        let b = via_batch.board();
        let labels: Vec<_> = b
            .tagged_subjects()
            .filter(|(o, s, l)| pick_label(b, o, s, l))
            .map(|(o, s, l)| (o.clone(), s.clone(), l.clone()))
            .collect();
        let reads: Vec<_> = b
            .readers()
            .filter(|(r, m)| pick_read(b, r, m))
            .map(|(r, m)| (r.clone(), m.clone()))
            .collect();
        let mut batch = via_batch.batch();
        for (o, s, l) in &labels {
            batch.unlabel(o, s, l).unwrap();
        }
        for (r, m) in &reads {
            batch.forget_read(r, m).unwrap();
        }
        batch.commit();

        proptest::prop_assert_eq!(via_sweep.board(), via_batch.board());
        proptest::prop_assert_eq!(via_sweep.saved().is_some(), count == 0);
    }
}

#[test]
fn supersede_replaces_atomically_in_full_mailbox_and_fails_closed() {
    let limits = Limits {
        max_messages_per_box: 1,
        max_total_messages: 1,
        max_payload_bytes: 16,
        ..Limits::default()
    };
    let (mut one, mut two) = (station(1, limits), station(2, limits));
    let alice = address("alice");
    let pin = label("pin");

    let first = post(&mut one, NOW, draft("alice", b"hb-1"));
    let _ = two.absorb(NOW, &first.delta).unwrap();
    one.label(&alice, &Subject::Message(first.id), &pin)
        .unwrap();
    let lbl_delta = save(&mut one);
    let _ = two.absorb(NOW, &lbl_delta).unwrap();
    assert_eq!(one.board().label_count(), 1);
    assert!(one.saved().is_some());

    // Unknown prior fails closed and leaves saved() and prior intact.
    let unknown: MessageId = "9:9".parse().unwrap();
    assert_eq!(
        one.supersede(NOW + 1, unknown, draft("alice", b"hb-x")),
        Err(Refusal::Unknown(unknown))
    );
    assert!(one.saved().is_some());
    assert!(one.board().message(first.id).is_some());

    // Live non-message dot (label dot 1:2) also fails with Refusal::Unknown.
    let tag_dot: MessageId = "1:2".parse().unwrap();
    assert_eq!(
        one.supersede(NOW + 1, tag_dot, draft("alice", b"hb-x")),
        Err(Refusal::Unknown(tag_dot))
    );
    assert_eq!(one.board().label_count(), 1);

    // Refused replacement (payload > 16) fails closed and leaves prior + label live.
    assert_eq!(
        one.supersede(NOW + 1, first.id, draft("alice", &[b'x'; 17])),
        Err(Refusal::Limit {
            limit: Limit::PayloadBytes,
            max: 16,
        })
    );
    assert!(one.board().message(first.id).is_some());
    assert_eq!(one.board().label_count(), 1);
    assert!(one.saved().is_some());

    // Dropped Batch::supersede changes nothing.
    {
        let mut batch = one.batch();
        let _ = batch
            .supersede(NOW + 1, first.id, draft("alice", b"dropped"))
            .unwrap();
    }
    assert!(one.board().message(first.id).is_some());
    assert!(one.saved().is_some());

    // Atomic supersede succeeds inside a 1-slot full mailbox, drops Subject::Message label, and
    // emits one Delta whose Absorbed reports both arrived and retired on peer two.
    let second = one
        .supersede(NOW + 1, first.id, draft("alice", b"hb-2"))
        .unwrap();
    assert!(one.board().message(first.id).is_none());
    assert_eq!(
        one.board().message(second.id).unwrap().body.as_ref(),
        b"hb-2"
    );
    assert_eq!(one.board().label_count(), 0);
    let delta = save(&mut one);
    let absorbed = two.absorb(NOW + 1, &delta).unwrap();
    assert_eq!(absorbed.arrived, vec![second.id]);
    assert_eq!(absorbed.retired, vec![first.id]);
    assert_eq!(shared(one.board()), shared(two.board()));

    // Superseding an already-retired id is idempotent (behaves like send when room permits).
    let mut batch = one.batch();
    batch.retire([second.id]).unwrap();
    let third = batch
        .supersede(NOW + 2, first.id, draft("alice", b"hb-3"))
        .unwrap();
    batch.commit();
    assert_eq!(
        one.board().message(third.id).unwrap().body.as_ref(),
        b"hb-3"
    );
}
