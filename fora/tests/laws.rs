//! Algebra: replicas agree, and agree with a plain model.

mod support;

use std::collections::BTreeSet;
use std::num::NonZeroU32;

use fora::{
    Board, BoardId, Delta, Dot, Glance, Journal, Limit, Limits, MessageId, Query, Refusal,
    RestoreError, Station,
};
use proptest::prelude::*;
use support::*;

fn all(board: &Board) -> BTreeSet<MessageId> {
    ids(board, Query::all()).into_iter().collect()
}

/// Holds a glance to its board, whoever asks about whichever mailbox.
fn same_unread(board: &Board, glance: &Glance<'_>) -> Result<(), TestCaseError> {
    for r in 0..2 {
        let who = reader(r);
        let expected_counts: std::collections::BTreeMap<_, _> = board
            .mailboxes()
            .filter_map(|(mb, _)| {
                let count = std::num::NonZeroUsize::new(board.unread_count(&who, mb))?;
                Some((mb.clone(), count))
            })
            .collect();
        prop_assert_eq!(glance.unread_counts(&who), expected_counts);
    }
    for (who, to) in (0..2).flat_map(|r| (0..3).map(move |m| (reader(r), mailbox(m)))) {
        let unread = glance.unread(&who, &to);
        prop_assert_eq!(unread.len(), board.unread_count(&who, &to));
        let summary = glance.unread_newest(&who, &to);
        match (summary, unread.first()) {
            (None, None) => {}
            (Some((count, newest)), Some(first)) => {
                prop_assert_eq!(count.get(), unread.len());
                prop_assert_eq!(&newest, first);
            }
            (other, first) => prop_assert!(
                false,
                "unread_newest {other:?} disagreed with unread {first:?}"
            ),
        }
        let entries: Vec<_> = board
            .query(Query::mailbox(&to).unread_by(&who).newest_first())
            .collect();
        prop_assert_eq!(unread.len(), entries.len());
        for (unread, entry) in unread.iter().zip(&entries) {
            let message = entry.message;
            prop_assert_eq!(
                (
                    unread.id,
                    unread.stamp,
                    &unread.to,
                    &unread.from,
                    &unread.topic,
                    unread.kind,
                    unread.reply,
                    unread.in_reply_to(),
                    unread.body
                ),
                (
                    entry.id,
                    message.stamp,
                    &message.to,
                    &message.from,
                    &message.topic,
                    message.kind,
                    message.reply,
                    message.in_reply_to(),
                    &*message.body
                )
            );
        }
        for (t, _) in board.topics() {
            let by_topic = glance.unread_in_topic(&who, &to, t);
            let expected_ids: Vec<_> = board
                .query(Query::mailbox(&to).unread_by(&who).topic(t).newest_first())
                .map(|e| e.id)
                .collect();
            let got_ids: Vec<_> = by_topic.iter().map(|u| u.id).collect();
            prop_assert_eq!(got_ids, expected_ids);
            match (
                glance.unread_newest_in_topic(&who, &to, t),
                by_topic.first(),
            ) {
                (None, None) => {}
                (Some((c, n)), Some(f)) => {
                    prop_assert_eq!(c.get(), by_topic.len());
                    prop_assert_eq!(&n, f);
                }
                (other, f) => prop_assert!(false, "unread_newest_in_topic {other:?} vs {f:?}"),
            }
        }
        let threads: BTreeSet<_> = entries.iter().map(|e| e.thread()).collect();
        for th in threads {
            let by_thread = glance.unread_in_thread(&who, &to, th);
            let expected_ids: Vec<_> = board
                .query(
                    Query::mailbox(&to)
                        .unread_by(&who)
                        .thread(th)
                        .newest_first(),
                )
                .map(|e| e.id)
                .collect();
            let got_ids: Vec<_> = by_thread.iter().map(|u| u.id).collect();
            prop_assert_eq!(got_ids, expected_ids);
            match (
                glance.unread_newest_in_thread(&who, &to, th),
                by_thread.first(),
            ) {
                (None, None) => {}
                (Some((c, n)), Some(f)) => {
                    prop_assert_eq!(c.get(), by_thread.len());
                    prop_assert_eq!(&n, f);
                }
                (other, f) => prop_assert!(false, "unread_newest_in_thread {other:?} vs {f:?}"),
            }
        }
    }
    for (t, _) in board.topics() {
        let all_topic: Vec<_> = board.query(Query::all().topic(t).newest_first()).collect();
        for limit in [0usize, 1, 2, 5, usize::MAX] {
            let tail = glance.topic_tail(t, limit);
            let want = &all_topic[..all_topic.len().min(limit)];
            prop_assert_eq!(tail.len(), want.len());
            for (got, entry) in tail.iter().zip(want) {
                let message = entry.message;
                prop_assert_eq!(
                    (
                        got.id,
                        got.stamp,
                        &got.to,
                        &got.from,
                        &got.topic,
                        got.kind,
                        got.reply,
                        got.in_reply_to(),
                        got.body
                    ),
                    (
                        entry.id,
                        message.stamp,
                        &message.to,
                        &message.from,
                        &message.topic,
                        message.kind,
                        message.reply,
                        message.in_reply_to(),
                        &*message.body
                    )
                );
            }
        }
    }
    Ok(())
}

/// Every frame shipped in one world, and every answer to a beacon at its end.
fn said(script: &[(usize, Op)]) -> Vec<Vec<u8>> {
    let fleet = Fleet::run(Limits::default(), script);
    let mut said = Vec::new();
    for (from, to) in (0..9).map(|n| (&fleet.stations[n / 3], &fleet.stations[n % 3])) {
        let beacon = to.saved().unwrap().beacon();
        let owed = from.saved().unwrap().owed(&beacon).unwrap();
        said.extend(owed.frames(&fleet.limits));
    }
    said.extend(fleet.log);
    said
}

/// The entries of a station's journal, and the board that the disk held after each, the empty board
/// first.
struct Kept {
    journal: Vec<Vec<u8>>,
    boards: Vec<Board>,
}

impl Kept {
    fn new(disk: &Disk) -> Self {
        Self {
            journal: Vec::new(),
            boards: vec![disk.board.clone()],
        }
    }

    /// Takes in what the last save added.
    fn note(&mut self, disk: &Disk) {
        let known = self.journal.iter().map(Vec::len).sum();
        self.journal.push(disk.journal[known..].to_vec());
        self.boards.push(disk.board.clone());
    }

    /// Recovers from every `stride`th board, and from every `stride`th prefix, behind which the next
    /// entry was cut short. A glance at the same bytes sees the same mail, and refuses a snapshot
    /// that lost a bit for the same reason. Only a changed version is no damage.
    fn check(
        &self,
        id: NonZeroU32,
        stride: usize,
        [cut, hit]: [prop::sample::Index; 2],
    ) -> Result<(), TestCaseError> {
        let recovers = |from: &Board, entries: &[Vec<u8>], board: &Board| {
            let (mut snapshot, mut bytes) = (from.snapshot(), entries.concat());
            let next = self.journal.get(entries.len()).or(self.journal.last());
            // Where nothing was unsaved there is no entry.
            if let Some(next) = next.filter(|next| !next.is_empty()) {
                bytes.extend(&next[..cut.index(next.len())]);
            }
            let journal = Journal::read(&bytes).unwrap();
            let whole = entries.iter().filter(|entry| !entry.is_empty());
            prop_assert_eq!(journal.into_iter().count(), whole.count());
            let recover = |snapshot: &[u8]| {
                Station::recover(BoardId::ZERO, id, snapshot, &journal, from.limits())
            };
            let back = recover(&snapshot);
            prop_assert_eq!(back.as_ref().map(Station::board), Ok(board));
            let glance = Glance::new(BoardId::ZERO, &snapshot, &journal).unwrap();
            same_unread(board, &glance)?;
            drop(glance);
            let hit = hit.index(8 * snapshot.len());
            snapshot[hit / 8] ^= 1 << (hit % 8);
            let error = Glance::new(BoardId::ZERO, &snapshot, &journal).unwrap_err();
            prop_assert_eq!(error.is_damage(), hit / 8 != 4);
            prop_assert_eq!(recover(&snapshot), Err(RestoreError::Decode(error)));
            Ok(())
        };
        let last = self.boards.last().unwrap();
        for (at, board) in self.boards.iter().enumerate().step_by(stride) {
            let (held, since) = self.journal.split_at(at);
            recovers(&self.boards[0], held, board)?;
            recovers(board, held, board)?;
            recovers(board, since, last)?;
            recovers(board, &self.journal, last)?;
            recovers(last, held, last)?;
        }
        Ok(())
    }
}

/// What a board knows of a message.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Fate {
    Unheard,
    Live,
    Retired,
}
use Fate::{Live, Retired, Unheard};

/// What two boards know of the messages of each station.
fn mail() -> impl Strategy<Value = Vec<Vec<(Fate, Fate)>>> {
    let fate = || prop_oneof![1 => Just(Unheard), 3 => Just(Live), 1 => Just(Retired)];
    let of = |stations, writes| {
        let writes = prop::collection::vec((fate(), fate()), writes);
        prop::collection::vec(writes, stations)
    };
    prop_oneof![of(0..12, 0..40), of(200..400, 1..3), of(1..3, 200..600)]
}

/// Boards that agree say the same, however each came there, and owe each other nothing.
fn same(a: &mut Station, b: &mut Station) -> Result<(), TestCaseError> {
    prop_assert_eq!(shared(a.board()), shared(b.board()));
    let beacons = [saved(a).beacon(), saved(b).beacon()];
    prop_assert_eq!(&beacons[0], &beacons[1]);
    for station in [a, b] {
        prop_assert!(saved(station).owed(&beacons[0]).unwrap().is_empty());
        prop_assert!(!station.board().is_behind(&beacons[0]).unwrap());
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    /// One round trip each way brings two boards together that know hundreds of stations, or a few with
    /// hundreds of gaps, under frames from the least that the limits allow to the default.
    #[test]
    fn one_round_trip_repairs_any_loss_among_many_stations(
        mail in mail(),
        step in prop_oneof![Just(1), Just(0x9e37_79b1_u32)],
        room in 0..=8_192usize,
    ) {
        let default = Limits::default();
        let least = tight(Limits { max_payload_bytes: 1, ..default });
        let max_frame_bytes = room.clamp(least.max_frame_bytes, default.max_frame_bytes);
        let limits = Limits { max_frame_bytes, ..least };
        let mut boards = [station(u32::MAX, limits), station(u32::MAX - 1, limits)];
        let mut sent = Vec::new();
        for (n, fates) in (1..).zip(&mail) {
            // An odd step takes no two to one, and none to zero.
            let mut writer = station(step.wrapping_mul(n), limits);
            for (fate, inbox) in fates.iter().zip((0..8).cycle()) {
                let mail = post(&mut writer, NOW, draft(&format!("inbox:{inbox}"), b"x"));
                for (board, fate) in boards.iter_mut().zip([fate.0, fate.1]) {
                    if fate != Unheard {
                        let _ = board.absorb(NOW, &mail.delta).unwrap();
                    }
                }
                sent.push((mail.id, [fate.0, fate.1]));
            }
        }
        for (at, board) in boards.iter_mut().enumerate() {
            let read = sent.iter().filter(|(_, fates)| fates[at] == Retired);
            board.retire(read.map(|(id, _)| *id)).unwrap();
        }
        let [mut a, mut b] = boards;
        repair(&mut a, &mut b);
        // It now knows all that either did.
        for (id, fates) in &sent {
            let is_live = fates.contains(&Live) && !fates.contains(&Retired);
            prop_assert_eq!(a.board().message(*id).is_some(), is_live);
            let is_seen = *fates != [Unheard; 2];
            prop_assert_eq!(a.board().seen().contains(id.dot()), is_seen);
        }
        repair(&mut b, &mut a);
        same(&mut a, &mut b)?;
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
                prop_assert_eq!(board.unread_count(&by, &to), expected.count());
            }
            // One that is gone was read by nobody, whatever a mark still names.
            for (&id, message) in &fleet.sent {
                let is_read = fleet.read.contains(&(by.clone(), id)) && !fleet.retired.contains(&id);
                prop_assert_eq!(board.has_read(&by, id), is_read, "{:?}", message);
            }
        }
        // A reply never sorts before its parent.
        let listed = ids(board, Query::all());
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

        repair(&mut a, &mut b);
        let _ = (save(&mut a), save(&mut b));
        let (from_a, from_b) = (a.saved().unwrap(), b.saved().unwrap());
        let beacons = [from_a.beacon(), from_b.beacon()];
        prop_assert!(
            from_b.owed(&beacons[0]).unwrap().is_empty()
                || b.board().is_behind(&beacons[0]).unwrap()
        );
        prop_assert!(
            !a.board().is_behind(&beacons[1]).unwrap()
                || !from_a.owed(&beacons[1]).unwrap().is_empty()
        );
        repair(&mut b, &mut a);
        same(&mut a, &mut b)?;
    }

    /// A delta is the join of its atoms, and of its frames, in any order.
    #[test]
    fn a_delta_splits_into_independent_parts(
        script in script(60),
        body in 0..40usize,
        most in 1..4usize,
        from in prop::option::of((1..4u32, 1..20u64)),
    ) {
        let limits = Limits { max_stations: 8, max_payload_bytes: 40 + body, ..Limits::default() };
        let limits = tight(limits);
        let fleet = Fleet::run(Limits { max_frame_bytes: 16_384, ..limits }, &script);
        let mut source = observe(8, fleet.limits, &fleet.log);
        let nothing = saved(&mut station(9, limits)).beacon();
        let whole: Delta = saved(&mut source).owed(&nothing).unwrap();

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

        // Rounds that go on from each other say the same frames from the start.
        let round = |from| whole.frames_from(from, most.try_into().unwrap(), &limits);
        let (mut said, mut next) = (Vec::new(), None);
        for _ in 0..frames.len().div_ceil(most) {
            let (some, then) = round(next);
            prop_assert!(some.len() <= most);
            said.extend(some);
            next = then;
        }
        prop_assert!(said.starts_with(&frames));

        // From any dot, their first frame begins there or at the next there is. Twice round the end
        // passes every dot.
        let mut from = from.and_then(|(station, counter)| Dot::from_parts(station, counter).ok());
        let (mut turn, mut ends) = (Vec::new(), 0);
        while ends < 2 {
            let (some, next) = round(from);
            if let Some(frame) = some.first() {
                let mut heard = station(9, limits);
                let _ = heard.absorb(NOW, &decode(frame, &limits)).unwrap();
                let dots = || {
                    source.board().seen().runs().flat_map(|run| {
                        let counters = run.first().counter()..=run.last().counter();
                        counters.map(move |n| Dot::from_parts(run.station(), n).unwrap())
                    })
                };
                let start = dots().filter(|dot| Some(*dot) >= from).min().or(dots().min());
                prop_assert!(heard.board().seen().contains(start.unwrap()));
            }
            let some: Vec<_> = some.iter().map(|frame| decode(frame, &limits)).collect();
            if next.is_none() {
                prop_assert_eq!(&Delta::join(BoardId::ZERO, some.clone()).unwrap(), &whole);
            }
            turn.extend(some);
            ends += usize::from(next <= from);
            from = next;
        }
        prop_assert_eq!(Delta::join(BoardId::ZERO, turn).unwrap(), whole);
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
            let asked = fleet.stations.iter().map(|to| to.saved().unwrap().beacon());
            asked.map(|beacon| from.saved().unwrap().owed(&beacon).unwrap())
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
            let whole = Delta::join(BoardId::ZERO, batch.clone()).unwrap();
            prop_assert_eq!(
                &Delta::join(BoardId::ZERO, batch.into_iter().rev()).unwrap(),
                &whole
            );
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
            prop_assert_eq!(
                Board::restore(BoardId::ZERO, &snapshot, &exact).map(|b| b.len()),
                Ok(board.len())
            );
            let full = |limit, max| Err(RestoreError::Refused(Refusal::Limit { limit, max }));
            if let Some(max) = labels.checked_sub(1) {
                let tight = Limits { max_total_labels: max, ..fleet.limits };
                prop_assert_eq!(
                    Board::restore(BoardId::ZERO, &snapshot, &tight),
                    full(Limit::TotalLabels, max)
                );
            }
            if let Some(max) = marks.checked_sub(1) {
                let tight = Limits { max_read_marks: max, ..fleet.limits };
                prop_assert_eq!(
                    Board::restore(BoardId::ZERO, &snapshot, &tight),
                    full(Limit::ReadMarks, max)
                );
            }

            let nine = 9.try_into().unwrap();
            let mut peer = restore(nine, &snapshot, &fleet.limits).unwrap();
            let tags = tags(board);
            for (owner, subject, label) in &tags {
                prop_assert!(board.labels(owner, subject).any(|held| held == label));
            }
            let readers: Vec<_> = board.readers().map(|(r, m)| (r.clone(), m.clone())).collect();
            let mut dropped = vec![news_of(station, |it| it.retire(all(it.board())))];
            for (reader, mailbox) in &readers {
                dropped.push(news_of(station, |it| it.forget_read(reader, mailbox)));
                prop_assert!(!dropped.last().unwrap().is_empty());
            }
            for (owner, subject, label) in &tags {
                dropped.push(news_of(station, |it| it.unlabel(owner, subject, label)));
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
            prop_assert!(Board::restore(BoardId::ZERO, &swept.snapshot(), &nothing).is_ok());
            let _ = peer
                .absorb(NOW, &Delta::join(BoardId::ZERO, dropped).unwrap())
                .unwrap();
            prop_assert_eq!(shared(peer.board()), shared(swept));
        }
    }

    /// Restoring rebuilds every index, so equality covers them all.
    #[test]
    fn a_snapshot_restores_the_same_board(script in script(60)) {
        let fleet = Fleet::run(Limits::default(), &script);
        for station in &fleet.stations {
            let bytes = station.board().snapshot();
            let board = Board::restore(BoardId::ZERO, &bytes, &fleet.limits).unwrap();
            prop_assert_eq!(&board, station.board());
            prop_assert_eq!(board.snapshot(), bytes);
        }
    }

    /// Own writes and news alike, and every kind of record. Entries older than the snapshot change
    /// nothing, so the two need not say where they meet.
    #[test]
    fn a_snapshot_and_a_journal_recover_every_board_a_station_had(
        script in script(60),
        harm in any::<[prop::sample::Index; 2]>(),
    ) {
        let mut fleet = Fleet::new(Limits::default());
        let mut kept: Vec<_> = fleet.disks.iter().map(Kept::new).collect();
        for (at, op) in &script {
            fleet.act(*at, op).unwrap();
            fleet.save(*at);
            kept[*at].note(&fleet.disks[*at]);
        }
        for (kept, station) in kept.iter().zip(&fleet.stations) {
            kept.check(station.id(), 1, harm)?;
        }
    }

    /// Two worlds minted the same identities for different writes. A station hears both, with
    /// answers that were meant for others, and has room for little of it. What it salvages of a delta
    /// makes one entry, or one for each part.
    #[test]
    fn a_journal_of_whatever_was_absorbed_replays_over_any_later_snapshot(
        worlds in prop::collection::vec(script(40), 2),
        keys in prop::collection::vec(any::<u16>(), 120),
        harm in any::<[prop::sample::Index; 2]>(),
    ) {
        let heard: Vec<_> = worlds.iter().flat_map(|script| said(script)).collect();
        let mut order: Vec<usize> = (0..heard.len()).collect();
        order.sort_by_key(|&at| keys[at % keys.len()]);

        let limits = Limits {
            max_total_messages: 6,
            max_total_labels: 2,
            max_read_marks: 2,
            max_gaps: 6,
            ..Limits::default()
        };
        let mut nine = Station::new(BoardId::ZERO, 9.try_into().unwrap(), &limits).unwrap();
        let mut disk = Disk::new(&mut nine);
        let mut kept = Kept::new(&disk);
        let mut note = |nine: &mut Station| {
            let _ = disk.save(nine);
            kept.note(&disk);
        };
        for at in order {
            let delta = decode(&heard[at], &limits);
            if nine.absorb(NOW, &delta).is_err() {
                for atom in delta.atoms() {
                    if nine.absorb(NOW, &atom).is_ok() && at % 2 == 0 {
                        note(&mut nine);
                    }
                }
            }
            note(&mut nine);
            let wrote = match at % 6 {
                0 => nine.send(NOW, draft("owner", b"nine")).map(drop),
                1 => nine.mark_all_read(&reader(1), &mailbox(1)),
                2 => nine.retire(all(nine.board()).first().copied()),
                _ => continue,
            };
            if wrote.is_ok() {
                note(&mut nine);
            }
        }
        kept.check(nine.id(), 1 + kept.journal.len() / 8, harm)?;
    }

    #[test]
    fn a_glance_at_a_snapshot_agrees_with_its_board(script in script(60)) {
        let fleet = Fleet::run(Limits::default(), &script);
        for station in &fleet.stations {
            let bytes = station.board().snapshot();
            same_unread(
                station.board(),
                &Glance::new(BoardId::ZERO, &bytes, &Journal::default()).unwrap(),
            )?;
        }
    }

    /// Entries repeat, come late, and are missing. A twin world mints the same identities, and what
    /// clashes is left out, since no journal holds what its station refused.
    #[test]
    fn a_glance_agrees_with_whatever_recovers(
        worlds in prop::collection::vec(script(40), 1..3),
        split in any::<prop::sample::Index>(),
        picks in prop::collection::vec(any::<[prop::sample::Index; 2]>(), 0..80),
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
        let mut live = restore(nine, &snapshot, &limits).unwrap();
        let mut held = all.clone();
        held.retain(|entry| live.absorb(NOW, &decode(entry, &limits)).is_ok());
        prop_assert!(worlds.len() > 1 || held == all);

        let [held, all] = [held, all].map(journal_of);
        let [held, all] = [&held, &all].map(|bytes| Journal::read(bytes).unwrap());
        let back = Station::recover(BoardId::ZERO, nine, &snapshot, &held, &limits).unwrap();
        prop_assert_eq!(back.board(), live.board());
        same_unread(back.board(), &Glance::new(BoardId::ZERO, &snapshot, &held).unwrap())?;
        // It does not vet, but it does answer.
        let _ = Glance::new(BoardId::ZERO, &snapshot, &all)
            .unwrap()
            .unread(&reader(0), &mailbox(0));
    }
}

/// It is lent out of the files, so what a glance finds can outlive the glance.
#[test]
fn an_unread_body_is_lent_whole_from_the_snapshot_or_the_journal() {
    let mut one = station(1, Limits::default());
    let empty = one.board().snapshot();
    let body = "a\u{e9}\u{1f600}".as_bytes();
    let sent = post(&mut one, NOW, draft("inbox", body));
    let (full, entry) = (one.board().snapshot(), entry(&sent.delta));
    let (who, to) = (address("owner"), address("inbox"));
    for (snapshot, journal) in [(&full, &Vec::new()), (&empty, &entry)] {
        let unread = Glance::new(BoardId::ZERO, snapshot, &Journal::read(journal).unwrap())
            .unwrap()
            .unread(&who, &to);
        let [unread] = &unread[..] else {
            panic!("expected one message, not {unread:?}");
        };
        assert_eq!((unread.id, unread.body), (sent.id, body));
        let files = [snapshot, journal].map(|file| file.as_ptr_range());
        assert!(
            files
                .iter()
                .any(|file| file.contains(&unread.body.as_ptr()))
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Explicit semilattice laws for `Delta::join` (commutativity, associativity, idempotence,
    /// identity) across multi-hop sends, replies, labels, retirements, read marks, and forget_read,
    /// plus symmetric `Refusal::Conflict` handling and retirement-overrides-conflict.
    #[test]
    fn delta_join_obeys_semilattice_and_conflict_laws(
        script in script(48),
        cuts in prop::collection::vec(any::<prop::sample::Index>(), 2..=2),
    ) {
        let fleet = Fleet::run(Limits::default(), &script);
        let deltas: Vec<Delta> = fleet
            .log
            .iter()
            .map(|frame| decode(frame, &fleet.limits))
            .collect();
        if deltas.len() < 3 {
            return Ok(());
        }
        let i = cuts[0].index(deltas.len() - 1).max(1);
        let j = cuts[1].index(deltas.len()).max(i);
        let a = Delta::join(BoardId::ZERO, deltas[..i].to_vec()).unwrap();
        let b = Delta::join(BoardId::ZERO, deltas[i..j].to_vec()).unwrap();
        let c = Delta::join(BoardId::ZERO, deltas[j..].to_vec()).unwrap();

        // Identity and idempotence.
        prop_assert_eq!(
            &Delta::join(BoardId::ZERO, [a.clone(), Delta::empty(BoardId::ZERO)]).unwrap(),
            &a
        );
        prop_assert_eq!(&Delta::join(BoardId::ZERO, [a.clone(), a.clone()]).unwrap(), &a);

        // Commutativity.
        let ab = Delta::join(BoardId::ZERO, [a.clone(), b.clone()]).unwrap();
        let ba = Delta::join(BoardId::ZERO, [b.clone(), a.clone()]).unwrap();
        prop_assert_eq!(&ab, &ba);

        // Associativity: (a ⊔ b) ⊔ c == a ⊔ (b ⊔ c) == c ⊔ b ⊔ a.
        let left = Delta::join(BoardId::ZERO, [ab, c.clone()]).unwrap();
        let bc = Delta::join(BoardId::ZERO, [b.clone(), c.clone()]).unwrap();
        let right = Delta::join(BoardId::ZERO, [a.clone(), bc]).unwrap();
        let rev = Delta::join(BoardId::ZERO, [c, b, a]).unwrap();
        prop_assert_eq!(&left, &right);
        prop_assert_eq!(&left, &rev);

        // Conflict symmetry and retirement-overrides-conflict on a twin write under the same dot.
        let limits = fleet.limits;
        let mut t1 = station(7, limits);
        let mut t2 = station(7, limits);
        let m1 = post(&mut t1, NOW, draft("owner", b"alpha"));
        let m2 = post(&mut t2, NOW, draft("owner", b"beta"));
        prop_assert_eq!(m1.id, m2.id);
        let r_ab = Delta::join(BoardId::ZERO, [m1.delta.clone(), m2.delta.clone()]);
        let r_ba = Delta::join(BoardId::ZERO, [m2.delta.clone(), m1.delta.clone()]);
        prop_assert_eq!(r_ab, Err(Refusal::Conflict(m1.id.dot())));
        prop_assert_eq!(r_ba, Err(Refusal::Conflict(m1.id.dot())));

        t1.retire([m1.id]).unwrap();
        let gone = save(&mut t1);
        let resolved_1 =
            Delta::join(BoardId::ZERO, [m1.delta.clone(), m2.delta.clone(), gone.clone()])
                .unwrap();
        let resolved_2 = Delta::join(BoardId::ZERO, [gone, m2.delta, m1.delta]).unwrap();
        prop_assert_eq!(&resolved_1, &resolved_2);
        let mut observer = station(8, limits);
        let _ = observer.absorb(NOW, &resolved_1).unwrap();
        prop_assert!(observer.board().message(m1.id).is_none());
        prop_assert!(observer.board().seen().contains(m1.id.dot()));
    }
}

/// Partition-heal with compacted journals, partial budgeted beacon syncs, and a clock-skewed peer:
/// horizons are strictly monotonic, honest partitions converge bit-identically despite ahead-of-lead
/// frames from a skewed peer, and `Glance::new` matches `Station::recover` at every intermediate state.
#[test]
fn partition_heal_preserves_horizon_monotonicity_clock_isolation_and_glance_equivalence() {
    let limits = Limits {
        max_frame_bytes: 768,
        max_payload_bytes: 256,
        ..Limits::default()
    };
    let mut honest = [1u32, 2, 3, 4]
        .map(|id| Station::new(BoardId::ZERO, id.try_into().unwrap(), &limits).unwrap());
    let mut disks = honest.each_mut().map(Disk::new);
    let mut skewed = station(5, limits);
    let _ = save(&mut skewed);

    let mut last_horizons = honest.each_ref().map(|s| s.board().horizon());
    let check_state = |honest: &[Station; 4], disks: &[Disk; 4], last: &mut [_; 4]| {
        for i in 0..4 {
            let h = honest[i].board().horizon();
            assert!(h >= last[i], "horizon regressed on station {}", i + 1);
            last[i] = h;
            let journal = Journal::read(&disks[i].journal).unwrap();
            let rec = Station::recover(
                BoardId::ZERO,
                honest[i].id(),
                &disks[i].snapshot,
                &journal,
                &limits,
            )
            .unwrap();
            assert_eq!(rec.board(), &disks[i].board);
            let glance = Glance::new(BoardId::ZERO, &disks[i].snapshot, &journal).unwrap();
            same_unread(rec.board(), &glance).unwrap();
            // Also check Board::restore on the raw snapshot matches Glance with empty journal.
            let snap_board = Board::restore(BoardId::ZERO, &disks[i].snapshot, &limits).unwrap();
            let snap_glance =
                Glance::new(BoardId::ZERO, &disks[i].snapshot, &Journal::default()).unwrap();
            same_unread(&snap_board, &snap_glance).unwrap();
        }
    };

    // Phase 1: Two isolated partitions {1,2} and {3,4} write, label, mark read, forget read, and retire.
    for round in 0..4u64 {
        let t = NOW + round * 1_000;
        let m_left = honest[0]
            .send(t, draft("inbox:0", format!("left-{round}").as_bytes()))
            .unwrap();
        let m_right = honest[2]
            .send(t, draft("inbox:1", format!("right-{round}").as_bytes()))
            .unwrap();
        if round % 2 == 0 {
            honest[0].mark_all_read(&reader(0), &mailbox(0)).unwrap();
            honest[2]
                .label(
                    &reader(1),
                    &fora::Subject::Message(m_right.id),
                    &label("pin"),
                )
                .unwrap();
        } else {
            honest[0].forget_read(&reader(0), &mailbox(0)).unwrap();
            honest[0].retire([m_left.id]).unwrap();
        }
        // Compact station 1 midway; keep journal growing on station 3.
        let d0 = if round == 2 {
            disks[0].compact(&mut honest[0])
        } else {
            disks[0].save(&mut honest[0])
        };
        let d2 = disks[2].save(&mut honest[2]);
        let _ = honest[1].absorb(t, &d0).unwrap();
        let _ = honest[3].absorb(t, &d2).unwrap();
        let _ = disks[1].save(&mut honest[1]);
        let _ = disks[3].save(&mut honest[3]);
        check_state(&honest, &disks, &mut last_horizons);
    }

    // Phase 2: Skewed peer 5 sends far-ahead mail and backward-clock mail.
    let far_ahead = NOW + 10 * limits.max_lead;
    let _ = skewed
        .send(far_ahead, draft("inbox:0", b"too-far-ahead"))
        .unwrap();
    let _ = skewed.send(0, draft("inbox:0", b"after-backward")).unwrap();
    let skewed_delta = save(&mut skewed);
    for station in &mut honest {
        let before = station.board().clone();
        assert!(matches!(
            station.absorb(NOW + 5_000, &skewed_delta),
            Err(Refusal::Ahead { .. })
        ));
        assert_eq!(station.board(), &before);
    }

    // Phase 3: Partition heals via partial budgeted beacon sync (1 frame per round).
    let mut cursors = [[None; 4]; 4];
    for _ in 0..20 {
        for from in 0..4 {
            for to in 0..4 {
                if from == to {
                    continue;
                }
                let beacon = honest[to].saved().unwrap().beacon();
                let owed = honest[from].saved().unwrap().owed(&beacon).unwrap();
                let (frames, next) =
                    owed.frames_from(cursors[from][to], 1.try_into().unwrap(), &limits);
                cursors[from][to] = next;
                for frame in frames {
                    let delta = decode(&frame, &limits);
                    let _ = honest[to].absorb(NOW + 10_000, &delta).unwrap();
                }
                let _ = disks[to].save(&mut honest[to]);
            }
        }
        check_state(&honest, &disks, &mut last_horizons);
        if honest.windows(2).all(|p| p[0].board() == p[1].board()) {
            break;
        }
    }
    assert!(
        honest.windows(2).all(|p| p[0].board() == p[1].board()),
        "honest partition failed to converge under budgeted beacon sync"
    );

    // Phase 4: Once honest clocks catch up to far_ahead, peer 5 converges with honest fleet too.
    for i in 0..4 {
        let _ = honest[i].absorb(far_ahead, &skewed_delta).unwrap();
        let _ = disks[i].save(&mut honest[i]);
    }
    let beacon = skewed.saved().unwrap().beacon();
    let owed = honest[0].saved().unwrap().owed(&beacon).unwrap();
    let _ = skewed.absorb(far_ahead, &owed).unwrap();
    assert_eq!(shared(skewed.board()), shared(honest[0].board()));
    check_state(&honest, &disks, &mut last_horizons);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// `Absorbed` reports exact arrived/retired messages and affected mailboxes, topics, and
    /// readers in sorted deduplicated order, and is empty on duplicate absorption.
    #[test]
    fn absorbed_effects_match_board_diff(script in script(48)) {
        let fleet = Fleet::run(Limits::default(), &script);
        let mut observer = station(9, fleet.limits);
        for frame in &fleet.log {
            let delta = decode(frame, &fleet.limits);
            let before = observer.board().clone();
            let got = observer.absorb(NOW, &delta).unwrap();
            // Re-absorbing the same delta changes nothing and returns empty Absorbed.
            prop_assert_eq!(observer.absorb(NOW, &delta).unwrap(), fora::Absorbed::default());
            let after = observer.board();

            // Canonical sorted and deduplicated order.
            prop_assert!(got.arrived.windows(2).all(|w| w[0] < w[1]));
            prop_assert!(got.retired.windows(2).all(|w| w[0] < w[1]));
            prop_assert!(got.mailboxes.windows(2).all(|w| w[0] < w[1]));
            prop_assert!(got.topics.windows(2).all(|w| w[0] < w[1]));
            prop_assert!(got.readers.windows(2).all(|w| w[0] < w[1]));

            let before_msgs: BTreeSet<MessageId> = all(&before).into_iter().collect();
            let after_msgs: BTreeSet<MessageId> = all(after).into_iter().collect();
            let exp_arrived: Vec<MessageId> = after_msgs.difference(&before_msgs).copied().collect();
            let exp_retired: Vec<MessageId> = before_msgs.difference(&after_msgs).copied().collect();
            prop_assert_eq!(&got.arrived, &exp_arrived);
            prop_assert_eq!(&got.retired, &exp_retired);

            // Every message mailbox/topic diff must appear in mailboxes/topics.
            for &id in &got.arrived {
                let msg = after.message(id).unwrap();
                prop_assert!(got.mailboxes.contains(&msg.to));
                prop_assert!(got.topics.contains(&msg.topic));
            }
            for &id in &got.retired {
                let msg = before.message(id).unwrap();
                prop_assert!(got.mailboxes.contains(&msg.to));
                prop_assert!(got.topics.contains(&msg.topic));
            }

            // Every reader/mailbox whose unread set changed must wake via mailboxes or readers.
            for r in 0..2 {
                let who = reader(r);
                for m in 0..2 {
                    let to = mailbox(m);
                    let u_before: Vec<_> = before
                        .query(Query::mailbox(&to).unread_by(&who))
                        .map(|e| e.id)
                        .collect();
                    let u_after: Vec<_> = after
                        .query(Query::mailbox(&to).unread_by(&who))
                        .map(|e| e.id)
                        .collect();
                    if u_before != u_after {
                        prop_assert!(
                            got.mailboxes.contains(&to) || got.readers.contains(&who),
                            "unread changed for ({who}, {to}) without wake in {got:?}"
                        );
                    }
                }
            }
        }
    }

    /// `Saved::owed_authored` emits only the local station's dots and converges with a full-relay
    /// hub in either sync order (`edge -> hub` first or `hub -> edge` first).
    #[test]
    fn owed_authored_only_emits_own_station_and_converges_in_either_order(
        prefix in script(24),
        hub_tail in script(12),
        edge_tail in script(12),
    ) {
        let limits = Limits::default();
        let fleet = Fleet::run(limits, &prefix);
        let mut hub = station(10, limits);
        let mut edge = station(20, limits);
        for frame in &fleet.log {
            let delta = decode(frame, &limits);
            let _ = hub.absorb(NOW, &delta).unwrap();
            let _ = edge.absorb(NOW, &delta).unwrap();
        }
        let _ = save(&mut hub);
        let _ = save(&mut edge);

        // Diverge hub (station 10) and edge (station 20) independently.
        for (i, (_, op)) in hub_tail.iter().enumerate() {
            if let Op::Send { to, topic, body, .. } = op {
                let _ = hub.send(
                    NOW + i as u64,
                    fora::Draft {
                        to: mailbox(*to),
                        from: address("hub"),
                        topic: fora::Topic::new(&format!("t{topic}")).unwrap(),
                        kind: 0,
                        reply: None,
                        body: vec![*body],
                    },
                );
            }
        }
        let hub_live = all(hub.board());
        if let Some(&first) = hub_live.first() {
            let _ = hub.retire([first]);
        }
        let _ = save(&mut hub);

        for (i, (_, op)) in edge_tail.iter().enumerate() {
            if let Op::Send { to, topic, body, .. } = op {
                let _ = edge.send(
                    NOW + 100 + i as u64,
                    fora::Draft {
                        to: mailbox(*to),
                        from: address("edge"),
                        topic: fora::Topic::new(&format!("t{topic}")).unwrap(),
                        kind: 0,
                        reply: None,
                        body: vec![*body],
                    },
                );
            }
        }
        let _ = save(&mut edge);

        // Edge answers hub FIRST via owed_authored: every claim must belong strictly to station 20.
        let hub_beacon = hub.saved().unwrap().beacon();
        let authored = edge.saved().unwrap().owed_authored(&hub_beacon).unwrap();
        for (id, _) in authored.messages() {
            prop_assert_eq!(id.station().get(), 20);
        }
        for (dot, _, _, _) in authored.labels() {
            prop_assert_eq!(dot.station(), 20);
        }
        for (dot, _, _) in authored.read_marks() {
            prop_assert_eq!(dot.station(), 20);
        }
        for dot in authored.withheld_dots() {
            prop_assert_eq!(dot.station(), 20);
        }
        for run in authored.retired_runs() {
            prop_assert_eq!(run.station(), 20);
        }

        let _ = hub.absorb(NOW + 200, &authored).unwrap();
        let _ = save(&mut hub);
        let edge_beacon = edge.saved().unwrap().beacon();
        let from_hub = hub.saved().unwrap().owed(&edge_beacon).unwrap();
        let _ = edge.absorb(NOW + 200, &from_hub).unwrap();
        let _ = save(&mut edge);
        prop_assert_eq!(shared(hub.board()), shared(edge.board()));
    }

    /// `Board::reseed` onto a fresh `BoardId` preserves live message order/content, read counts,
    /// and horizon while leaving zero retired `DotRuns` residue.
    #[test]
    fn reseed_preserves_live_semantics_and_leaves_zero_retired_residue(script in script(40)) {
        let limits = Limits::default();
        let fleet = Fleet::run(limits, &script);
        let old = fleet.stations[0].board();
        let next_board = BoardId::from_bytes([0x42; 16]);
        let mut rolled = old
            .reseed(next_board, 99.try_into().unwrap(), &limits)
            .unwrap();
        let _ = rolled.snapshot().done();
        let nb = rolled.board();

        prop_assert_eq!(nb.board_id(), next_board);
        prop_assert!(nb.horizon() >= old.horizon());
        prop_assert!(nb.seen().run_count() <= 1);
        prop_assert!(nb.seen().station_count() <= 1);
        let live_records = (nb.len() + nb.label_count() + nb.read_mark_count()) as u64;
        prop_assert_eq!(
            nb.seen().runs().map(|r| r.width()).sum::<u64>(),
            live_records
        );

        let old_msgs: Vec<_> = old.query(Query::all()).collect();
        let new_msgs: Vec<_> = nb.query(Query::all()).collect();
        prop_assert_eq!(old_msgs.len(), new_msgs.len());
        for (o, n) in old_msgs.iter().zip(new_msgs.iter()) {
            prop_assert_eq!(n.message.stamp.station_id(), 99);
            prop_assert!(n.message.stamp.physical() >= o.message.stamp.physical());
            prop_assert_eq!(&o.message.to, &n.message.to);
            prop_assert_eq!(&o.message.from, &n.message.from);
            prop_assert_eq!(&o.message.topic, &n.message.topic);
            prop_assert_eq!(o.message.kind, n.message.kind);
            prop_assert_eq!(&o.message.body, &n.message.body);
            for r in 0..2 {
                let who = reader(r);
                prop_assert_eq!(old.has_read(&who, o.id), nb.has_read(&who, n.id));
            }
        }
        for r in 0..2 {
            let who = reader(r);
            for m in 0..2 {
                let to = mailbox(m);
                prop_assert_eq!(old.unread_count(&who, &to), nb.unread_count(&who, &to));
            }
        }
        // Snapshot round-trips through both Board::restore and Glance::new cleanly.
        let snap = nb.snapshot();
        let restored = fora::Board::restore(next_board, &snap, &limits).unwrap();
        prop_assert_eq!(&restored, nb);
        let glance = fora::Glance::new(next_board, &snap, &Journal::default()).unwrap();
        for r in 0..2 {
            let who = reader(r);
            for m in 0..2 {
                let to = mailbox(m);
                prop_assert_eq!(
                    glance.unread(&who, &to).len(),
                    nb.unread_count(&who, &to)
                );
            }
        }
    }

    /// Differential oracle: `Glance::new(snap, jrn)`, `Glance::new(snap, empty).with_journal(jrn)`,
    /// and `Station::recover(snap, jrn).board()` agree bit-for-bit across randomized multi-reader,
    /// `supersede`, `sweep`, label, and read-mark schedules.
    #[test]
    fn glance_new_with_journal_and_recover_agree_bit_for_bit(
        prefix in script(20),
        tail in script(24),
        do_supersede in any::<bool>(),
        do_sweep in any::<bool>(),
    ) {
        let limits = Limits::default();
        let fleet_pre = Fleet::run(limits, &prefix);
        let mut st = station(10, limits);
        for frame in &fleet_pre.log {
            let d = decode(frame, &limits);
            let _ = st.absorb(NOW, &d).unwrap();
        }
        let _ = st.snapshot().done();
        let snap = st.board().snapshot();
        let base_glance = fora::Glance::new(BoardId::ZERO, &snap, &Journal::default()).unwrap();

        // Record subsequent operations into a multi-entry journal over `snap`.
        let mut journal_bytes = Vec::new();
        let mut record_save = |st: &mut Station| match st.save() {
            fora::Save::Nothing => {}
            fora::Save::Entry(e) => {
                journal_bytes.extend_from_slice(e.bytes());
                let _ = e.done();
            }
            fora::Save::Snapshot(s) => {
                let _ = s.done();
            }
        };

        let fleet_tail = Fleet::run(limits, &tail);
        for frame in &fleet_tail.log {
            let d = decode(frame, &limits);
            if st.absorb(NOW + 100, &d).is_ok() {
                record_save(&mut st);
            }
        }
        // Apply an actual supersede targeting `first` and optional sweep into the journal.
        if do_supersede
            && let Some(first) = all(st.board()).into_iter().next()
        {
            let _ = st.supersede(
                NOW + 201,
                first,
                fora::Draft::new(
                    mailbox(0),
                    address("sup"),
                    topic("t0"),
                    b"superseded-body",
                ),
            );
            record_save(&mut st);
        }
        if do_sweep {
            let _ = st.sweep(|_, _, _, _| true, |_, _, _| false);
            record_save(&mut st);
        }

        let journal = Journal::read(&journal_bytes).unwrap();
        let g_direct = fora::Glance::new(BoardId::ZERO, &snap, &journal).unwrap();
        let g_reuse = base_glance.with_journal(&journal).unwrap();
        // Calling with_journal on an already-overlaid Glance must replace, not stack.
        let g_replaced = g_reuse.with_journal(&journal).unwrap();
        let recovered = Station::recover(
            BoardId::ZERO,
            10.try_into().unwrap(),
            &snap,
            &journal,
            &limits,
        )
        .unwrap();
        let board = recovered.board();

        for r in 0..2 {
            let who = reader(r);
            let exp_counts = g_direct.unread_counts(&who);
            prop_assert_eq!(&g_reuse.unread_counts(&who), &exp_counts);
            prop_assert_eq!(&g_replaced.unread_counts(&who), &exp_counts);
            for m in 0..2 {
                let to = mailbox(m);
                let expected_unread = board.unread_count(&who, &to);
                prop_assert_eq!(
                    exp_counts.get(&to).map_or(0, |n| n.get()),
                    expected_unread
                );
                let u_direct = g_direct.unread(&who, &to);
                let u_reuse = g_reuse.unread(&who, &to);
                let u_replaced = g_replaced.unread(&who, &to);
                prop_assert_eq!(&u_reuse, &u_direct);
                prop_assert_eq!(&u_replaced, &u_direct);
                prop_assert_eq!(u_direct.len(), expected_unread);

                let n_direct = g_direct.unread_newest(&who, &to);
                prop_assert_eq!(&g_reuse.unread_newest(&who, &to), &n_direct);
                prop_assert_eq!(&g_replaced.unread_newest(&who, &to), &n_direct);
                prop_assert_eq!(
                    n_direct.as_ref().map(|(c, u)| (c.get(), u.id)),
                    u_direct.first().map(|u| (u_direct.len(), u.id))
                );
            }
        }
        for t_idx in 0..2 {
            let t = topic(&format!("t{t_idx}"));
            for limit in [0usize, 1, 3, 50] {
                let tail_direct = g_direct.topic_tail(&t, limit);
                prop_assert_eq!(&g_reuse.topic_tail(&t, limit), &tail_direct);
                prop_assert_eq!(&g_replaced.topic_tail(&t, limit), &tail_direct);
                let board_tail: Vec<MessageId> = board
                    .query(Query::all().topic(&t).newest_first())
                    .take(limit)
                    .map(|e| e.id)
                    .collect();
                let glance_ids: Vec<MessageId> = tail_direct.iter().map(|u| u.id).collect();
                prop_assert_eq!(glance_ids, board_tail);
            }
        }
    }
}

#[test]
fn absorbed_reports_read_mark_and_topic_label_effects_without_message_changes() {
    let limits = Limits::default();
    let mut writer = station(1, limits);
    let mut observer = station(2, limits);
    let alice = address("alice");
    let bob = address("bob");
    let news = topic("news");
    let pin = label("pin");

    let sent = post(&mut writer, NOW, draft("alice", b"hello"));
    let got_send = observer.absorb(NOW, &sent.delta).unwrap();
    assert_eq!(got_send.arrived, vec![sent.id]);
    assert!(got_send.retired.is_empty());
    assert_eq!(got_send.mailboxes, vec![alice.clone()]);
    assert_eq!(got_send.topics, vec![topic("t")]);
    assert!(got_send.readers.is_empty());

    // Read-mark-only delta wakes mailbox and reader while arrived/retired stay empty.
    writer.mark_all_read(&bob, &alice).unwrap();
    let read_delta = save(&mut writer);
    let got_read = observer.absorb(NOW, &read_delta).unwrap();
    assert!(got_read.arrived.is_empty() && got_read.retired.is_empty());
    assert_eq!(got_read.mailboxes, vec![alice.clone()]);
    assert_eq!(got_read.readers, vec![bob.clone()]);
    assert!(got_read.topics.is_empty());

    // Topic-label-only delta wakes topics only; message-label-only delta leaves all lists empty.
    writer
        .label(&bob, &fora::Subject::Topic(news.clone()), &pin)
        .unwrap();
    let topic_tag_delta = save(&mut writer);
    let got_topic = observer.absorb(NOW, &topic_tag_delta).unwrap();
    assert!(got_topic.arrived.is_empty() && got_topic.retired.is_empty());
    assert!(got_topic.mailboxes.is_empty() && got_topic.readers.is_empty());
    assert_eq!(got_topic.topics, vec![news]);

    writer
        .label(&bob, &fora::Subject::Message(sent.id), &pin)
        .unwrap();
    let msg_tag_delta = save(&mut writer);
    let got_msg_tag = observer.absorb(NOW, &msg_tag_delta).unwrap();
    assert_eq!(got_msg_tag, fora::Absorbed::default());
}

#[test]
fn concurrent_and_out_of_order_supersede_converges_and_blocks_resurrection() {
    let limits = Limits::default();
    let (mut a, mut b) = (station(1, limits), station(2, limits));
    let prior = post(
        &mut a,
        NOW,
        fora::Draft::new(address("hub"), address("a"), topic("hb"), b"v0").with_kind(2),
    );
    let _ = b.absorb(NOW, &prior.delta).unwrap();

    // Concurrent supersede of the same prior message by stations 1 and 2.
    let rep_a = a
        .supersede(
            NOW + 1,
            prior.id,
            fora::Draft::new(address("hub"), address("a"), topic("hb"), b"v1-a").with_kind(2),
        )
        .unwrap();
    let d_a = save(&mut a);
    let rep_b = b
        .supersede(
            NOW + 2,
            prior.id,
            fora::Draft::new(address("hub"), address("b"), topic("hb"), b"v1-b").with_kind(3),
        )
        .unwrap();
    let d_b = save(&mut b);

    // Every delivery permutation (including supersede arriving BEFORE prior, plus late replay of
    // prior) must converge identically: prior stays retired and both concurrent replacements live.
    let deltas = [&prior.delta, &d_a, &d_b];
    let perms = [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let mut expected = None;
    for perm in perms {
        let mut c = station(3, limits);
        for &idx in &perm {
            let _ = c.absorb(NOW + 10, deltas[idx]).unwrap();
        }
        // Replaying prior after supersede must be a no-op and never resurrect prior.
        let replay = c.absorb(NOW + 11, &prior.delta).unwrap();
        assert!(replay.arrived.is_empty());
        assert!(replay.retired.is_empty());
        assert!(c.board().message(prior.id).is_none());
        assert_eq!(c.board().message(rep_a.id).unwrap().kind, 2);
        assert_eq!(c.board().message(rep_b.id).unwrap().kind, 3);
        let state = shared(c.board());
        match &expected {
            None => expected = Some(state),
            Some(want) => assert_eq!(&state, want, "permutation {perm:?} diverged"),
        }
    }
}
