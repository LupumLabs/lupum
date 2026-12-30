//! Queries: equal to a naive filter over the model, and stable under paging.

mod support;

use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use fora::{
    Address, Board, Cursor, Label, Limits, Message, MessageId, Query, Reply, Subject, ThreadId,
};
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
    /// Owner, label, and whether it is wanted.
    labels: Vec<(u8, u8, bool)>,
    window: (Option<u64>, Option<u64>),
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
        prop::collection::vec((0..2u8, 0..2u8, prop::bool::weighted(0.7)), 0..3),
        (
            prop::option::weighted(0.3, NOW - 1..NOW + 8),
            prop::option::weighted(0.3, NOW - 1..NOW + 8),
        ),
        any::<bool>(),
        (1..6usize).prop_map(|n| NonZeroUsize::new(n).unwrap()),
    )
        .prop_map(
            |(to, from, thread, parent, reader, labels, window, newest_first, page)| Wanted {
                to,
                from,
                thread,
                parent,
                reader,
                labels,
                window,
                newest_first,
                page,
            },
        )
}

impl Wanted {
    fn query(&self, sent: &[(MessageId, &Message)]) -> Query {
        let id = |pick: prop::sample::Index| pick.get(sent).0;
        let mut query = Query::all();
        if let Some(to) = self.to {
            query = query.to(&mailbox(to));
        }
        if let Some(from) = self.from {
            query = query.from(&reader(from));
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
            Some((by, true)) => query = query.read_by(&reader(by)),
            Some((by, false)) => query = query.unread_by(&reader(by)),
            None => {}
        }
        for &(owner, label, is_wanted) in &self.labels {
            let (owner, label) = (reader(owner), label_of(label));
            query = if is_wanted {
                query.labeled(&owner, &label)
            } else {
                query.unlabeled(&owner, &label)
            };
        }
        if let Some(at) = self.window.0 {
            query = query.since(at);
        }
        if let Some(at) = self.window.1 {
            query = query.until(at);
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
        read: &BTreeSet<(Address, MessageId)>,
        tags: &[(Address, Subject, Label)],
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
            .filter(|(id, m)| {
                let covers = |subject: &Subject| match subject {
                    Subject::Message(one) => one == id,
                    Subject::Thread(of) => *of == thread(*id, m),
                    Subject::Topic(topic) => *topic == m.topic,
                    other => panic!("teach the test about {other:?}"),
                };
                self.labels.iter().all(|&(owner, label, is_wanted)| {
                    let (owner, label) = (reader(owner), label_of(label));
                    let mut tags = tags.iter();
                    is_wanted == tags.any(|(by, on, is)| *by == owner && *is == label && covers(on))
                })
            })
            .filter(|(_, m)| self.window.0.is_none_or(|at| m.stamp.physical() >= at))
            .filter(|(_, m)| self.window.1.is_none_or(|at| m.stamp.physical() < at))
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
fn pages(board: &Board, query: &Query, most: NonZeroUsize) -> (Vec<MessageId>, Vec<String>) {
    let (mut found, mut cursors, mut next) = (Vec::new(), Vec::new(), query.clone());
    loop {
        let page = board.page(next, most);
        assert!(page.entries.len() <= most.get());
        found.extend(page.entries.iter().map(|entry| entry.id));
        let Some(cursor) = page.next else {
            assert_eq!(found, ids(board, query.clone()));
            return (found, cursors);
        };
        assert_eq!(
            page.entries.len(),
            most.get(),
            "a short page is the last page"
        );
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
            let here = pages(forward.board(), &query, wanted.page);
            prop_assert_eq!(&here.0, &wanted.naive(&sent, &live, &fleet.read, &tags(forward.board())));
            prop_assert_eq!(here, pages(backward.board(), &query, wanted.page));
        }
    }
}

/// A query walks the shortest list that it names, and holds what it finds there to all the rest.
#[test]
fn every_filter_holds_in_a_list_that_another_filter_chose() {
    let mut a = station(1, Limits::default());
    let root = a.send(NOW, draft("many", b"root")).unwrap().id;
    let answer = |to| fora::Draft {
        from: address("someone"),
        topic: topic("rare"),
        reply: Some(Reply {
            thread: ThreadId::new(root),
            parent: root,
        }),
        ..draft(to, b"answer")
    };
    let wanted = a.send(NOW, answer("few")).unwrap().id;
    let _ = a.send(NOW, draft("few", b"other")).unwrap();
    for _ in 0..5 {
        let _ = a.send(NOW, answer("many")).unwrap();
    }
    let few = Query::mailbox(&address("few"));
    for query in [
        few.clone().from(&address("someone")),
        few.clone().topic(&topic("rare")),
        few.clone().thread(ThreadId::new(root)),
        few.replies_to(root),
    ] {
        assert_eq!(ids(a.board(), query), [wanted]);
    }
}

/// Where few of many messages bear a label, a listing starts from these. It has to equal a scan: here,
/// all that a scan for the others leaves out.
#[test]
fn the_few_that_bear_a_label_are_listed_as_a_scan_would() {
    let mut a = station(1, Limits::default());
    let me = reader(0);
    let pin = label("pin");
    let mut sent: Vec<MessageId> = Vec::new();
    for n in 0..100 {
        // One topic has 5, 45 and 85, and one thread 5 and 50.
        let topic = topic(if n % 40 == 5 { "rare" } else { "usual" });
        let reply = (n == 50).then(|| Reply {
            thread: ThreadId::new(sent[5]),
            parent: sent[5],
        });
        let draft = fora::Draft {
            topic,
            reply,
            ..draft("inbox", b"hi")
        };
        sent.push(a.send(NOW + n, draft).unwrap().id);
    }
    // Two of them bear it in two ways.
    for subject in [
        Subject::Message(sent[50]),
        Subject::Message(sent[20]),
        Subject::Thread(ThreadId::new(sent[5])),
        Subject::Topic(topic("rare")),
    ] {
        a.label(&me, &subject, &pin).unwrap();
    }
    let board = a.board();
    let borne = [5, 20, 45, 50, 85].map(|n: usize| sent[n]);
    assert_eq!(ids(board, Query::all().labeled(&me, &pin)), borne);
    // As many as nobody labeled.
    assert_eq!(ids(board, Query::all().labeled(&reader(1), &pin)), []);

    let cursor = |n| {
        board
            .page(Query::all(), NonZeroUsize::new(n).unwrap())
            .next
            .unwrap()
    };
    for query in [
        Query::all(),
        Query::all().since(NOW + 20).until(NOW + 50),
        Query::all().since(NOW + 21).until(NOW + 51),
        Query::all().since(NOW + 60).until(NOW + 40),
        Query::all().after(cursor(21)),
        Query::all().after(cursor(51)).newest_first(),
        Query::all().newest_first(),
        Query::mailbox(&address("inbox")).topic(&topic("usual")),
    ] {
        let others = ids(board, query.clone().unlabeled(&me, &pin));
        let mut scanned = ids(board, query.clone());
        scanned.retain(|id| !others.contains(id));
        let (listed, _) = pages(
            board,
            &query.labeled(&me, &pin),
            NonZeroUsize::new(2).unwrap(),
        );
        assert_eq!(listed, scanned);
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
    a.label(&me, &fora::Subject::Thread(ThreadId::new(root.id)), &mute)
        .unwrap();
    a.label(&me, &fora::Subject::Message(root.id), &pin)
        .unwrap();
    // The thread was labeled first; a later reply is still covered.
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

    let inbox = || Query::mailbox(&me);
    let board = a.board();
    assert_eq!(ids(board, inbox().labeled(&me, &mute)), [root.id, child.id]);
    assert_eq!(ids(board, inbox().labeled(&me, &pin)), [root.id]);
    assert_eq!(ids(board, inbox().unlabeled(&me, &mute)), [other.id]);
    assert_eq!(
        ids(board, inbox().labeled(&me, &mute).unlabeled(&me, &pin)),
        [child.id]
    );
    // Labels are private to their owner.
    assert!(ids(board, inbox().labeled(&address("you"), &mute)).is_empty());

    a.label(&me, &fora::Subject::Topic(topic("ops")), &label("archive"))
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
        ids(a.board(), inbox().labeled(&me, &label("archive"))),
        [other.id, later.id]
    );
    assert_eq!(
        ids(a.board(), inbox().topic(&topic("ops"))),
        [other.id, later.id]
    );
}

/// Following by cursor alone would miss this; following by what was seen does not.
#[test]
fn a_late_arrival_with_an_old_stamp_is_still_news() {
    let limits = Limits::default();
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let late = post(&mut a, NOW, draft("inbox", b"slow"));
    let _ = b.send(NOW + 50, draft("inbox", b"fast")).unwrap();
    let seen = b.board().seen().clone();
    let tail = ids(b.board(), Query::all()).last().copied();

    let absorbed = b.absorb(NOW, &late.delta).unwrap();
    assert_eq!(absorbed.arrived, [late.id]);
    assert_ne!(tail, Some(late.id));
    assert_eq!(ids(b.board(), Query::all().unseen_by(seen)), [late.id]);
}

#[test]
fn a_cursor_outside_the_window_is_harmless() {
    let mut a = station(1, Limits::default());
    for n in 0..4 {
        let _ = a.send(NOW + n, draft("inbox", b"")).unwrap();
    }
    let (board, one) = (a.board(), NonZeroUsize::MIN);
    let first = board.page(Query::all(), one).next.unwrap();
    let last = board.page(Query::all().newest_first(), one).next.unwrap();
    let end = board.horizon().physical();
    for query in [
        Query::all().since(end).after(first),
        Query::all().until(end).after(last),
        Query::all().since(end).until(end),
        Query::all().newest_first().since(end).after(first),
    ] {
        let _ = ids(board, query.clone());
        let _ = ids(board, query.newest_first());
    }
    let within = |query| ids(board, query);
    assert_eq!(within(Query::all().since(end).after(first)).len(), 1);
    assert_eq!(within(Query::all().since(end).until(end)), []);

    // That is the time of the last message: a window takes in its start, and not its end.
    let all = within(Query::all());
    assert_eq!(within(Query::all().since(end)), all[3..]);
    assert_eq!(within(Query::all().until(end)), all[..3]);
    // A cursor later than the end does not move it.
    let back = Query::all().newest_first().until(end - 1).after(last);
    assert_eq!(within(back), [all[1], all[0]]);
    // A full last page promises no other.
    let whole = NonZeroUsize::new(4).unwrap();
    assert_eq!(board.page(Query::all(), whole).next, None);
}

/// A burst has one time, and stamps that differ in their logical part. No window can split it, not even
/// at the ends of time.
#[test]
fn a_window_takes_all_that_one_time_has_or_nothing_of_it() {
    let limits = Limits {
        max_lead: u64::MAX,
        ..Limits::default()
    };
    for time in [0, NOW, u64::MAX - 1] {
        let (mut a, mut b) = (station(1, limits), station(u32::MAX, limits));
        for _ in 0..3 {
            let _ = a.send(time, draft("inbox", b"")).unwrap();
            let _ = b.send(time, draft("inbox", b"")).unwrap();
        }
        repair(&mut a, &mut b);
        let within = |query| ids(a.board(), query).len();
        let at = a.board().horizon().physical();
        assert_eq!(at, time);
        assert_eq!(within(Query::all().since(at)), 6);
        assert_eq!(within(Query::all().until(at)), 0);
        assert_eq!(within(Query::all().since(at + 1)), 0);
        assert_eq!(within(Query::all().until(at + 1)), 6);
    }
}

/// A page is cut only where one is asked for.
#[test]
fn a_query_lists_all_there_is() {
    let mut a = station(1, Limits::default());
    for _ in 0..200 {
        let _ = a.send(NOW, draft("inbox", b"")).unwrap();
    }
    assert_eq!(a.board().query(Query::all()).count(), 200);
}

#[test]
fn removing_labels_and_read_marks_prunes_empty_nested_index_maps() {
    let limits = Limits::default();
    let mut s = station(1, limits);
    let alice = address("alice");
    let inbox = address("inbox");
    let pin = label("pin");
    let m = s.send(NOW, draft("inbox", b"msg")).unwrap().id;
    s.label(&alice, &Subject::Message(m), &pin).unwrap();
    s.mark_read(&alice, &inbox, [m]).unwrap();
    s.unlabel(&alice, &Subject::Message(m), &pin).unwrap();
    s.forget_read(&alice, &inbox).unwrap();
    let snap = s.board().snapshot();
    let restored = fora::Board::restore(fora::BoardId::ZERO, &snap, &limits).unwrap();
    assert_eq!(
        &restored,
        s.board(),
        "Board equality must hold after removing the last label/read mark of an owner/reader"
    );
}
