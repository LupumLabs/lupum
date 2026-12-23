//! Algebra: replicas agree, and agree with a plain model.

mod support;

use std::collections::BTreeSet;
use std::num::NonZeroUsize;

use fora::{
    Address, Board, Delta, Glance, Journal, Limit, Limits, MessageId, Preview, Query, Refusal,
    RestoreError, Station, Unread,
};
use proptest::prelude::*;
use support::*;

fn observe(id: u32, limits: Limits, frames: &[Vec<u8>]) -> Station {
    let mut observer = station(id, limits);
    for frame in frames {
        let _ = observer.absorb(NOW, &decode(frame, &limits)).unwrap();
    }
    observer
}

fn all(board: &Board) -> BTreeSet<MessageId> {
    ids(board, &Query::all().limit(NonZeroUsize::MAX))
        .into_iter()
        .collect()
}

/// Holds a glance to its board, whoever asks about whichever mailbox.
fn same_unread(
    board: &Board,
    max_items: usize,
    max_head_bytes: usize,
    glance: impl Fn(&Address, &Address) -> (Unread, Vec<Preview>),
) -> Result<(), TestCaseError> {
    for (who, to) in (0..2).flat_map(|r| (0..3).map(move |m| (reader(r), mailbox(m)))) {
        let (unread, previews) = glance(&who, &to);
        prop_assert_eq!(unread.count, board.unread(&who, &to));
        let all = Query::mailbox(to).unread_by(who).newest_first();
        let entries = board.query(&all.limit(NonZeroUsize::MAX)).entries;
        let topics: BTreeSet<_> = entries.iter().map(|e| e.message.topic.clone()).collect();
        prop_assert_eq!(unread.topics, topics);
        prop_assert_eq!(previews.len(), entries.len().min(max_items));
        for (preview, entry) in previews.iter().zip(entries) {
            let message = entry.message;
            prop_assert_eq!(
                (preview.id, preview.stamp, &preview.from, &preview.topic),
                (entry.id, message.stamp, &message.from, &message.topic)
            );
            let head = message.body.len().min(max_head_bytes);
            prop_assert_eq!(&preview.head[..], &message.body[..head]);
        }
    }
    Ok(())
}

/// Every frame shipped in one world, and every answer to a beacon at its end.
fn said(script: &[(usize, Op)]) -> Vec<Vec<u8>> {
    let fleet = Fleet::run(Limits::default(), script);
    let mut said = Vec::new();
    for (from, to) in (0..9).map(|n| (&fleet.stations[n / 3], &fleet.stations[n % 3])) {
        let owed = from.board().owed(&to.board().beacon());
        said.extend(owed.frames(&fleet.limits));
    }
    said.extend(fleet.log);
    said
}

/// A station's journal, and its board after every entry, the empty board first.
struct Kept {
    journal: Vec<Vec<u8>>,
    boards: Vec<Board>,
}

impl Kept {
    fn new(station: &Station) -> Self {
        Self {
            journal: Vec::new(),
            boards: vec![station.board().clone()],
        }
    }

    fn note(&mut self, delta: &Delta, station: &Station) {
        self.journal.push(Journal::entry(delta));
        self.boards.push(station.board().clone());
    }

    /// Recovers from every `stride`th board, and from every `stride`th prefix. A glance at the same
    /// bytes sees the same mail.
    fn check(&self, station: &Station, stride: usize) -> Result<(), TestCaseError> {
        let recovers = |from: &Board, entries: &[Vec<u8>], board: &Board| {
            let (snapshot, bytes) = (from.snapshot(), entries.concat());
            let journal = Journal::read(&bytes).unwrap();
            let back = Station::recover(station.id(), *from.limits(), &snapshot, &journal);
            prop_assert_eq!(back.as_ref().map(Station::board), Ok(board));
            let glance = Glance::new(&snapshot, &journal).unwrap();
            for most in [2, usize::MAX] {
                same_unread(board, most, most, |who, to| {
                    let (unread, previews) = glance.recent(who, to, most, most);
                    assert_eq!(unread, glance.unread(who, to));
                    (unread, previews)
                })?;
            }
            Ok(())
        };
        for (at, board) in self.boards.iter().enumerate().step_by(stride) {
            let (held, since) = self.journal.split_at(at);
            recovers(&self.boards[0], held, board)?;
            recovers(board, held, board)?;
            recovers(board, since, station.board())?;
            recovers(board, &self.journal, station.board())?;
            recovers(station.board(), held, station.board())?;
        }
        Ok(())
    }
}

proptest! {
    /// Commutative, associative, idempotent: any order, any duplication, one board.
    #[test]
    fn any_delivery_converges_on_the_model(
        script in script(60),
        keys in prop::collection::vec(any::<u16>(), 120),
        extra in prop::collection::vec(any::<prop::sample::Index>(), 0..12),
    ) {
        let mut fleet = Fleet::run(Limits::default(), &script);
        let forward = observe(8, fleet.limits, &fleet.log);
        let mut order: Vec<usize> = (0..fleet.log.len()).collect();
        order.sort_by_key(|&at| keys[at % keys.len()]);
        let mut shuffled: Vec<_> = order.iter().map(|&at| fleet.log[at].clone()).collect();
        if !fleet.log.is_empty() {
            shuffled.extend(extra.iter().map(|pick| pick.get(&fleet.log).clone()));
        }
        let scrambled = observe(9, fleet.limits, &shuffled);
        prop_assert_eq!(forward.board(), scrambled.board());

        for station in &mut fleet.stations {
            for frame in &fleet.log {
                let _ = station.absorb(NOW, &decode(frame, &fleet.limits)).unwrap();
            }
            prop_assert_eq!(station.board(), forward.board());
        }

        // Live is exactly sent less retired: nothing resurrects, no concurrent send is lost.
        let board = forward.board();
        let sent: BTreeSet<_> = fleet.sent.keys().copied().collect();
        prop_assert_eq!(all(board), &sent - &fleet.retired);
        for id in all(board) {
            prop_assert_eq!(board.message(id), Some(&fleet.sent[&id]));
        }
        // No label outlives its message, whoever had seen it.
        for &id in &fleet.retired {
            for by in [reader(0), reader(1)] {
                prop_assert_eq!(board.labels(&by, &fora::Subject::Message(id)).count(), 0);
            }
        }
        // Unread is exactly what no one ever marked read for that reader.
        for by in [reader(0), reader(1)] {
            for to in (0..3).map(mailbox) {
                let expected = all(board)
                    .into_iter()
                    .filter(|id| fleet.sent[id].to == to && !fleet.read.contains(&(by.clone(), *id)));
                prop_assert_eq!(board.unread(&by, &to), expected.count());
            }
        }
        // A reply never sorts before its parent.
        let listed = ids(board, &Query::all().limit(NonZeroUsize::MAX));
        for (at, id) in listed.iter().enumerate() {
            if let Some(reply) = fleet.sent[id].reply {
                prop_assert!(!listed[at..].contains(&reply.parent));
            }
        }
    }

    /// Beacon, owed, absorb: one round trip brings a replica up to its peer, whatever was lost.
    #[test]
    fn one_round_trip_repairs_any_loss(script in script(60)) {
        let fleet = Fleet::run(Limits::default(), &script);
        let [mut a, mut b, _] = <[Station; 3]>::try_from(fleet.stations).unwrap();

        repair(&mut a, &b);
        prop_assert!(b.board().owed(&a.board().beacon()).is_empty() || b.board().lags(&a.board().beacon()));
        prop_assert!(!a.board().lags(&b.board().beacon()) || !a.board().owed(&b.board().beacon()).is_empty());
        repair(&mut b, &a);
        prop_assert_eq!(shared(a.board()), shared(b.board()));

        // Converged peers have nothing to say.
        for (x, y) in [(&a, &b), (&b, &a)] {
            prop_assert!(x.board().owed(&y.board().beacon()).is_empty());
            prop_assert!(!x.board().lags(&y.board().beacon()));
        }
    }

    /// A delta is the join of its atoms, and of its frames, in any order.
    #[test]
    fn a_delta_splits_into_independent_parts(script in script(60), body in 0..40usize) {
        // The least frame these ceilings allow, so that splitting happens.
        let mut limits = Limits { max_stations: 8, max_payload_bytes: 40 + body, ..Limits::default() };
        limits.max_frame_bytes = 1;
        limits.max_frame_bytes = Station::new(1.try_into().unwrap(), limits).unwrap_err().required;

        let fleet = Fleet::run(Limits { max_frame_bytes: 16_384, ..limits }, &script);
        let source = observe(8, fleet.limits, &fleet.log);
        let whole: Delta = source.board().owed(&station(9, limits).board().beacon());

        let mut by_atom = station(9, limits);
        for atom in whole.atoms() {
            let _ = by_atom.absorb(NOW, &atom).unwrap();
        }
        prop_assert_eq!(shared(by_atom.board()), shared(source.board()));

        let frames = whole.frames(&limits);
        prop_assert!(frames.iter().all(|frame| frame.len() <= limits.max_frame_bytes));
        let mut reversed = station(9, limits);
        for frame in frames.iter().rev() {
            let _ = reversed.absorb(NOW, &decode(frame, &limits)).unwrap();
        }
        prop_assert_eq!(shared(reversed.board()), shared(source.board()));
    }

    /// Batching deltas first, in any groups, comes to the same board. Answers to old beacons are
    /// among them, which say that a record is live without repeating it.
    #[test]
    fn joined_deltas_do_what_each_would(
        script in script(60),
        groups in prop::collection::vec(0..4usize, 60),
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        let log = fleet.log.iter().map(|frame| decode(frame, &fleet.limits));
        let answers = fleet.stations.iter().flat_map(|from| {
            let asked = fleet.stations.iter().map(|to| to.board().beacon());
            asked.map(|beacon| from.board().owed(&beacon))
        });
        // The last group is lost, so what is only withheld stays unknown.
        let mut batches = vec![Vec::new(); 4];
        for (at, delta) in log.chain(answers).enumerate() {
            batches[groups[at % groups.len()]].push(delta);
        }
        let (mut each, mut joined) = (station(8, fleet.limits), station(8, fleet.limits));
        for batch in batches.into_iter().take(3) {
            for delta in &batch {
                let _ = each.absorb(NOW, delta).unwrap();
            }
            let whole = Delta::join(batch.clone()).unwrap();
            prop_assert_eq!(&Delta::join(batch.into_iter().rev()).unwrap(), &whole);
            for frame in whole.frames(&fleet.limits) {
                let _ = joined.absorb(NOW, &decode(&frame, &fleet.limits)).unwrap();
            }
            prop_assert_eq!(each.board(), joined.board());
        }
    }

    /// The counts are what the ceilings count, and a host can find and drop all of it by name.
    #[test]
    fn whatever_a_ceiling_counts_can_be_found_and_dropped(script in script(60)) {
        let mut fleet = Fleet::run(Limits::default(), &script);
        for station in &mut fleet.stations {
            let board = station.board();
            let snapshot = board.snapshot();
            let (labels, marks) = (board.label_count(), board.read_mark_count());
            let exact = Limits { max_total_labels: labels, max_read_marks: marks, ..fleet.limits };
            prop_assert_eq!(Board::restore(exact, &snapshot).map(|b| b.len()), Ok(board.len()));
            let full = |limit, max| Err(RestoreError::Refused(Refusal::Limit { limit, max }));
            if let Some(max) = labels.checked_sub(1) {
                let tight = Limits { max_total_labels: max, ..fleet.limits };
                prop_assert_eq!(Board::restore(tight, &snapshot), full(Limit::TotalLabels, max));
            }
            if let Some(max) = marks.checked_sub(1) {
                let tight = Limits { max_read_marks: max, ..fleet.limits };
                prop_assert_eq!(Board::restore(tight, &snapshot), full(Limit::ReadMarks, max));
            }

            let nine = 9.try_into().unwrap();
            let mut peer = Station::restore(nine, fleet.limits, &snapshot).unwrap();
            let tags = tags(board);
            for (owner, subject, label) in &tags {
                prop_assert!(board.labels(owner, subject).any(|held| held == label));
            }
            let readers: Vec<_> = board.readers().map(|(r, m)| (r.clone(), m.clone())).collect();
            let mut dropped = vec![station.retire(all(station.board())).unwrap()];
            for (reader, mailbox) in &readers {
                dropped.push(station.forget_read(reader, mailbox).unwrap());
                prop_assert!(!dropped.last().unwrap().is_empty());
            }
            for (owner, subject, label) in &tags {
                dropped.push(station.unlabel(owner, subject, label).unwrap());
            }
            let nothing = Limits {
                max_boxes: 0,
                max_total_messages: 0,
                max_total_labels: 0,
                max_read_marks: 0,
                ..fleet.limits
            };
            let swept = station.board();
            prop_assert_eq!((swept.label_count(), swept.read_mark_count()), (0, 0));
            prop_assert!(Board::restore(nothing, &swept.snapshot()).is_ok());
            let _ = peer.absorb(NOW, &Delta::join(dropped).unwrap()).unwrap();
            prop_assert_eq!(shared(peer.board()), shared(swept));
        }
    }

    /// Restoring rebuilds every index, so equality covers them all.
    #[test]
    fn a_snapshot_restores_the_same_board(script in script(60)) {
        let fleet = Fleet::run(Limits::default(), &script);
        for station in &fleet.stations {
            let bytes = station.board().snapshot();
            let board = Board::restore(fleet.limits, &bytes).unwrap();
            prop_assert_eq!(&board, station.board());
            prop_assert_eq!(board.snapshot(), bytes);
        }
    }

    /// Own writes and news alike, and every kind of record. Entries older than the snapshot change
    /// nothing, so the two need not say where they meet.
    #[test]
    fn a_snapshot_and_a_journal_recover_every_board_a_station_had(script in script(60)) {
        let mut fleet = Fleet::new(Limits::default());
        let mut kept: Vec<_> = fleet.stations.iter().map(Kept::new).collect();
        for (at, op) in &script {
            let shipped = fleet.log.len();
            fleet.step(*at, op).unwrap();
            let entry = match op {
                Op::Deliver(pick) if shipped > 0 => Some(pick.get(&fleet.log)),
                _ => fleet.log.get(shipped),
            };
            if let Some(entry) = entry {
                kept[*at].note(&decode(entry, &fleet.limits), &fleet.stations[*at]);
            }
        }
        for (kept, station) in kept.iter().zip(&fleet.stations) {
            kept.check(station, 1)?;
        }
    }

    /// Two worlds minted the same identities for different writes. A station hears both, with
    /// answers that were meant for others, and has room for little of it.
    #[test]
    fn a_journal_of_whatever_was_absorbed_replays_over_any_later_snapshot(
        worlds in prop::collection::vec(script(40), 2),
        keys in prop::collection::vec(any::<u16>(), 120),
    ) {
        let heard: Vec<_> = worlds.iter().flat_map(|script| said(script)).collect();
        let mut order: Vec<usize> = (0..heard.len()).collect();
        order.sort_by_key(|&at| keys[at % keys.len()]);

        let limits = Limits {
            max_total_messages: 6,
            max_total_labels: 2,
            max_read_marks: 2,
            max_context_exceptions: 6,
            ..Limits::default()
        };
        let mut nine = station(9, limits);
        let mut kept = Kept::new(&nine);
        for at in order {
            let delta = decode(&heard[at], &limits);
            if nine.absorb(NOW, &delta).is_ok() {
                kept.note(&delta, &nine);
            } else {
                for atom in delta.atoms() {
                    if nine.absorb(NOW, &atom).is_ok() {
                        kept.note(&atom, &nine);
                    }
                }
            }
            let wrote = match at % 6 {
                0 => nine.send(NOW, draft("owner", b"nine")).map(|sent| sent.delta),
                1 => nine.mark_all_read(&reader(1), &mailbox(1)),
                2 => nine.retire(all(nine.board()).first().copied()),
                _ => continue,
            };
            if let Ok(delta) = wrote {
                kept.note(&delta, &nine);
            }
        }
        kept.check(&nine, 1 + kept.journal.len() / 8)?;
    }

    #[test]
    fn a_glance_at_a_snapshot_agrees_with_its_board(
        script in script(60),
        max_items in 1..6usize,
        max_head_bytes in 0..4usize,
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        for station in &fleet.stations {
            let bytes = station.board().snapshot();
            same_unread(station.board(), max_items, max_head_bytes, |who, to| {
                let (unread, previews) =
                    Unread::peek_recent(&bytes, who, to, max_items, max_head_bytes).unwrap();
                assert_eq!(unread, Unread::peek(&bytes, who, to).unwrap());
                (unread, previews)
            })?;
        }
    }

    /// Entries repeat, come late, and are missing. A twin world mints the same identities, and what
    /// clashes is left out, since no journal holds what its station refused.
    #[test]
    fn a_glance_agrees_with_whatever_recovers(
        worlds in prop::collection::vec(script(40), 1..3),
        split in any::<prop::sample::Index>(),
        picks in prop::collection::vec(any::<[prop::sample::Index; 2]>(), 0..80),
        most in prop_oneof![0..3usize, Just(usize::MAX)],
    ) {
        let early = &worlds[0][..split.index(worlds[0].len() + 1)];
        let early = Fleet::run(Limits::default(), early);
        let snapshot = early.stations[split.index(3)].board().snapshot();
        let said: Vec<_> = worlds.iter().map(|script| said(script)).collect();
        let picked = picks.iter().map(|[world, pick]| (world.get(&said), pick));
        let all: Vec<_> = picked
            .filter(|(said, _)| !said.is_empty())
            .map(|(said, pick)| pick.get(said))
            .collect();
        // A label put back again and again adds up where the removals between are missing.
        let limits = Limits { max_labels_per_message: 40, ..early.limits };
        let nine = 9.try_into().unwrap();
        let mut live = Station::restore(nine, limits, &snapshot).unwrap();
        let mut held = all.clone();
        held.retain(|entry| live.absorb(NOW, &decode(entry, &limits)).is_ok());
        prop_assert!(worlds.len() > 1 || held == all);

        let back = Station::recover(nine, limits, &snapshot, &held).unwrap();
        prop_assert_eq!(&back, &live);
        let glance = Glance::new(&snapshot, &held).unwrap();
        same_unread(back.board(), most, most, |who, to| glance.recent(who, to, most, most))?;
        // It does not vet, but it does answer.
        let _ = Glance::new(&snapshot, &all).unwrap().recent(&reader(0), &mailbox(0), most, most);
    }
}

/// The host cleans what it shows, so a cut inside a character is not its business here.
#[test]
fn a_head_is_the_raw_start_of_a_body() {
    let mut one = station(1, Limits::default());
    let body = "a\u{e9}\u{1f600}".as_bytes();
    let sent = one.send(NOW, draft("inbox", body)).unwrap();
    let snapshot = one.board().snapshot();
    let empty = station(1, Limits::default()).board().snapshot();
    let (who, to) = (address("owner"), address("inbox"));
    let glances = [
        Glance::new(&snapshot, &Journal::default()).unwrap(),
        Glance::new(&empty, sent.delta.frames(&Limits::default())).unwrap(),
    ];
    let whole = b"a\xc3\xa9\xf0\x9f\x98\x80";
    for (most, head) in [
        (0, &b""[..]),
        (1, b"a"),
        (2, b"a\xc3"),
        (5, b"a\xc3\xa9\xf0\x9f"),
        (7, whole),
        (8, whole),
        (usize::MAX, whole),
    ] {
        let peeked = Unread::peek_recent(&snapshot, &who, &to, 1, most).unwrap();
        assert_eq!((peeked.0.count, &peeked.1[0].head[..]), (1, head));
        for glance in &glances {
            assert_eq!(glance.recent(&who, &to, 1, most), peeked);
        }
    }
}
