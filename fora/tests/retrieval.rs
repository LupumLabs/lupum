//! Queries: equal to a naive filter over the model, and stable under paging.

mod support;

use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use fora::{Board, Cursor, Kairos, Limits, Message, MessageId, Query, Reply, ThreadId};
use proptest::prelude::*;
use support::*;

/// A generated filter and the plain predicate it should equal.
#[derive(Clone, Debug)]
struct Wanted {
    to: Option<u8>,
    from: Option<u8>,
    thread: Option<prop::sample::Index>,
    parent: Option<prop::sample::Index>,
    reader: Option<(u8, bool)>,
    window: (Option<u16>, Option<u16>),
    newest_first: bool,
    page: NonZeroUsize,
}

fn wanted() -> impl Strategy<Value = Wanted> {
    let pick = || prop::option::weighted(0.2, any::<prop::sample::Index>());
    (
        prop::option::of(0..3u8),
        prop::option::weighted(0.2, 0..2u8),
        pick(),
        pick(),
        prop::option::of((0..2u8, any::<bool>())),
        (
            prop::option::weighted(0.3, 0..40u16),
            prop::option::weighted(0.3, 0..40u16),
        ),
        any::<bool>(),
        (1..6usize).prop_map(|n| NonZeroUsize::new(n).unwrap()),
    )
        .prop_map(
            |(to, from, thread, parent, reader, window, newest_first, page)| Wanted {
                to,
                from,
                thread,
                parent,
                reader,
                window,
                newest_first,
                page,
            },
        )
}

fn stamp(logical: u16) -> Kairos {
    Kairos::new(NOW, logical, 0, 0u16)
}

impl Wanted {
    fn query(&self, sent: &[(MessageId, &Message)]) -> Query {
        let id = |pick: prop::sample::Index| pick.get(sent).0;
        let mut query = Query::all().limit(self.page);
        if let Some(to) = self.to {
            query = query.to(mailbox(to));
        }
        if let Some(from) = self.from {
            query = query.from(reader(from));
        }
        if !sent.is_empty() {
            if let Some(pick) = self.thread {
                query = query.thread(ThreadId::new(id(pick)));
            }
            if let Some(pick) = self.parent {
                query = query.replies_to(id(pick));
            }
        }
        match self.reader {
            Some((by, true)) => query = query.read_by(reader(by)),
            Some((by, false)) => query = query.unread_by(reader(by)),
            None => {}
        }
        if let Some(at) = self.window.0 {
            query = query.since(stamp(at));
        }
        if let Some(at) = self.window.1 {
            query = query.until(stamp(at));
        }
        if self.newest_first {
            query.newest_first()
        } else {
            query
        }
    }

    fn naive(
        &self,
        sent: &[(MessageId, &Message)],
        live: &BTreeSet<MessageId>,
        read: &BTreeSet<(fora::Address, MessageId)>,
    ) -> Vec<MessageId> {
        let thread = |id: MessageId, m: &Message| m.reply.map_or(ThreadId::new(id), |r| r.thread);
        let mut hits: Vec<_> = sent
            .iter()
            .filter(|(id, _)| live.contains(id))
            .filter(|(_, m)| self.to.is_none_or(|to| m.to == mailbox(to)))
            .filter(|(_, m)| self.from.is_none_or(|from| m.from == reader(from)))
            .filter(|(id, m)| {
                self.thread
                    .is_none_or(|p| thread(*id, m).root() == p.get(sent).0)
            })
            .filter(|(_, m)| {
                self.parent
                    .is_none_or(|p| m.reply.is_some_and(|r| r.parent == p.get(sent).0))
            })
            .filter(|(id, _)| {
                self.reader
                    .is_none_or(|(by, want)| read.contains(&(reader(by), *id)) == want)
            })
            .filter(|(_, m)| self.window.0.is_none_or(|at| m.stamp >= stamp(at)))
            .filter(|(_, m)| self.window.1.is_none_or(|at| m.stamp < stamp(at)))
            .map(|(id, m)| (m.stamp, *id))
            .collect();
        hits.sort_unstable();
        if self.newest_first {
            hits.reverse();
        }
        hits.into_iter().map(|(_, id)| id).collect()
    }
}

/// Follows cursors to the end, through their text form, as a CLI would.
fn pages(board: &Board, query: &Query, limit: usize) -> (Vec<MessageId>, Vec<String>) {
    let (mut found, mut cursors, mut next) = (Vec::new(), Vec::new(), query.clone());
    loop {
        let page = board.query(&next);
        assert!(page.entries.len() <= limit);
        found.extend(page.entries.iter().map(|entry| entry.id));
        let Some(cursor) = page.next else {
            return (found, cursors);
        };
        assert_eq!(page.entries.len(), limit, "a short page is the last page");
        let text = cursor.to_string();
        assert_eq!(text.parse::<Cursor>(), Ok(cursor));
        next = query.clone().after(cursor);
        cursors.push(text);
        assert!(cursors.len() <= board.len(), "paging does not advance");
    }
}

proptest! {
    #[test]
    fn queries_equal_a_naive_filter_on_every_replica(
        script in script(60),
        wanted in prop::collection::vec(wanted(), 1..6),
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        let (mut forward, mut backward) = (station(8, fleet.limits), station(9, fleet.limits));
        for frame in &fleet.log {
            let _ = forward.absorb(NOW, &decode(frame, &fleet.limits)).unwrap();
        }
        // The other way round, and one of them twice.
        for frame in fleet.log.iter().rev().chain(fleet.log.first()) {
            let _ = backward.absorb(NOW, &decode(frame, &fleet.limits)).unwrap();
        }
        let sent: Vec<_> = fleet.sent.iter().map(|(&id, m)| (id, m)).collect();
        let live = fleet.sent.keys().copied().filter(|id| !fleet.retired.contains(id)).collect();
        for wanted in wanted {
            if sent.is_empty() && (wanted.thread.is_some() || wanted.parent.is_some()) {
                continue;
            }
            let query = wanted.query(&sent);
            let here = pages(forward.board(), &query, wanted.page.get());
            prop_assert_eq!(&here.0, &wanted.naive(&sent, &live, &fleet.read));
            prop_assert_eq!(here, pages(backward.board(), &query, wanted.page.get()));
        }
    }
}

#[test]
fn a_label_covers_its_message_thread_or_topic() {
    let (me, pin, mute) = (address("me"), label("pin"), label("mute"));
    let mut a = station(1, Limits::default());
    let root = a.send(NOW, draft("me", b"root")).unwrap();
    let reply = Some(Reply {
        thread: ThreadId::new(root.id),
        parent: root.id,
    });
    let _ = a
        .label(&me, &fora::Subject::Thread(ThreadId::new(root.id)), &mute)
        .unwrap();
    let _ = a
        .label(&me, &fora::Subject::Message(root.id), &pin)
        .unwrap();
    // The thread was labelled first; a later reply is still covered.
    let child = a
        .send(
            NOW,
            fora::Draft {
                reply,
                ..draft("me", b"child")
            },
        )
        .unwrap();
    let other = a
        .send(
            NOW,
            fora::Draft {
                topic: topic("ops"),
                ..draft("me", b"x")
            },
        )
        .unwrap();

    let inbox = || Query::mailbox(me.clone());
    let board = a.board();
    assert_eq!(
        ids(board, &inbox().labelled(me.clone(), mute.clone())),
        [root.id, child.id]
    );
    assert_eq!(
        ids(board, &inbox().labelled(me.clone(), pin.clone())),
        [root.id]
    );
    assert_eq!(
        ids(board, &inbox().unlabelled(me.clone(), mute.clone())),
        [other.id]
    );
    assert_eq!(
        ids(
            board,
            &inbox()
                .labelled(me.clone(), mute.clone())
                .unlabelled(me.clone(), pin)
        ),
        [child.id]
    );
    // Labels are private to their owner.
    assert!(ids(board, &inbox().labelled(address("you"), mute)).is_empty());

    let _ = a
        .label(&me, &fora::Subject::Topic(topic("ops")), &label("archive"))
        .unwrap();
    let later = a
        .send(
            NOW,
            fora::Draft {
                topic: topic("ops"),
                ..draft("me", b"y")
            },
        )
        .unwrap();
    assert_eq!(
        ids(a.board(), &inbox().labelled(me.clone(), label("archive"))),
        [other.id, later.id]
    );
    assert_eq!(
        ids(a.board(), &inbox().topic(topic("ops"))),
        [other.id, later.id]
    );
}

/// Following by cursor alone would miss this; following by what was seen does not.
#[test]
fn a_late_arrival_with_an_old_stamp_is_still_news() {
    let limits = Limits::default();
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let late = a.send(NOW, draft("inbox", b"slow")).unwrap();
    let _ = b.send(NOW + 50, draft("inbox", b"fast")).unwrap();
    let seen = b.board().seen().clone();
    let tail = b
        .board()
        .query(&Query::all())
        .entries
        .last()
        .copied()
        .map(|e| e.id);

    let absorbed = b.absorb(NOW, &late.delta).unwrap();
    assert_eq!(absorbed.arrived, [late.id]);
    assert_ne!(tail, Some(late.id));
    assert_eq!(ids(b.board(), &Query::all().unseen_by(seen)), [late.id]);
}

#[test]
fn a_cursor_outside_the_window_is_harmless() {
    let mut a = station(1, Limits::default());
    for body in 0..4u8 {
        let _ = a.send(NOW, draft("inbox", &[body])).unwrap();
    }
    let one = NonZeroUsize::MIN;
    let first = a.board().query(&Query::all().limit(one)).next.unwrap();
    let last = a
        .board()
        .query(&Query::all().newest_first().limit(one))
        .next
        .unwrap();
    let horizon = a.board().horizon();
    for query in [
        Query::all().since(horizon).after(first),
        Query::all().until(horizon).after(last),
        Query::all().since(horizon).until(horizon),
        Query::all().newest_first().since(horizon).after(first),
    ] {
        let _ = a.board().query(&query);
        let _ = a.board().query(&query.clone().newest_first());
    }
    assert_eq!(
        ids(a.board(), &Query::all().since(horizon).after(first)).len(),
        1
    );
    assert!(ids(a.board(), &Query::all().since(horizon).until(horizon)).is_empty());

    // That is the stamp of the last message: a window takes in its start, and not its end.
    let all = ids(a.board(), &Query::all());
    let within = |query: &Query| ids(a.board(), query);
    assert_eq!(within(&Query::all().since(horizon)), all[3..]);
    assert_eq!(within(&Query::all().until(horizon)), all[..3]);
    // A cursor later than the end does not move it.
    let end = a.board().message(all[2]).unwrap().stamp;
    let back = Query::all().newest_first().until(end).after(last);
    assert_eq!(within(&back), [all[1], all[0]]);
    // A full last page promises no other.
    let whole = Query::all().limit(NonZeroUsize::new(4).unwrap());
    assert_eq!(a.board().query(&whole).next, None);
}
