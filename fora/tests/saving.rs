//! What a disk does to a station, and what may leave the station meanwhile.

mod support;

use std::mem;

use fora::{
    Absorbed, Beacon, Delta, DotRuns, Draft, Journal, Label, Limits, MessageId, Query, Refusal,
    Save, Station, Subject,
};
use prop::sample::Index;
use proptest::prelude::*;
use support::*;

const STATIONS: usize = 3;

/// What becomes of the bytes of one save.
#[derive(Clone, Debug)]
enum Fate {
    Done,
    /// None of them arrive.
    Lost,
    /// An entry is cut there. A snapshot takes its place, but the journal is not emptied.
    Half(Index),
    /// All of them arrive, and the station hears that they did not.
    Untold,
}

#[derive(Clone, Debug)]
enum Event {
    Act(usize, Op),
    /// A snapshot, or an entry if that will do. What fails is dropped, or not even that.
    Save {
        at: usize,
        is_whole: bool,
        fate: Fate,
        is_forgotten: bool,
    },
    /// A beacon, and an answer to an old one of anybody's.
    Speak(usize, Index),
    Crash(usize),
}

fn event() -> impl Strategy<Value = Event> {
    let at = || 0..STATIONS;
    let fate = prop_oneof![
        5 => Just(Fate::Done),
        1 => Just(Fate::Lost),
        2 => any::<Index>().prop_map(Fate::Half),
        1 => Just(Fate::Untold),
    ];
    let save = (at(), prop::bool::weighted(0.2), fate, any::<bool>());
    prop_oneof![
        10 => (at(), op()).prop_map(|(at, op)| Event::Act(at, op)),
        6 => save.prop_map(|(at, is_whole, fate, is_forgotten)| Event::Save {
            at,
            is_whole,
            fate,
            is_forgotten,
        }),
        2 => (at(), any::<Index>()).prop_map(|(at, asked)| Event::Speak(at, asked)),
        1 => at().prop_map(Event::Crash),
    ]
}

/// The disks of the fleet have what arrived, and the board that this recovers to.
struct World {
    fleet: Fleet,
    /// Whether every save since the last snapshot is known to be done.
    is_sound: [bool; STATIONS],
    /// Whether the disk took a save that the station takes for failed.
    is_ahead: [bool; STATIONS],
    /// Whether a crash took that chance to tell. Then only a beacon brings out what the disk holds.
    is_mute: [bool; STATIONS],
    /// Whether it wrote nothing since it last had news to tell.
    is_quiet: [bool; STATIONS],
    /// Who said each frame of the log.
    by: Vec<usize>,
    /// Every beacon that left, an empty board's first, and who had seen what when it did.
    beacons: Vec<(usize, DotRuns, Beacon)>,
}

impl World {
    fn new() -> Self {
        let fleet = Fleet::of(STATIONS as u32, Limits::default());
        let nothing = fleet.stations[0].saved().unwrap().beacon();
        Self {
            fleet,
            is_sound: [true; STATIONS],
            is_ahead: [false; STATIONS],
            is_mute: [false; STATIONS],
            is_quiet: [true; STATIONS],
            by: Vec::new(),
            beacons: vec![(0, DotRuns::new(), nothing)],
        }
    }

    fn ship(&mut self, at: usize, delta: &Delta) {
        self.fleet.log.extend(delta.frames(&self.fleet.limits));
        self.by.resize(self.fleet.log.len(), at);
    }

    fn act(&mut self, at: usize, op: &Op) {
        self.fleet.act(at, op).unwrap();
        self.is_quiet[at] &= matches!(op, Op::Deliver(_));
    }

    fn save(&mut self, at: usize, is_whole: bool, fate: &Fate, is_forgotten: bool) {
        let (station, disk) = (&mut self.fleet.stations[at], &mut self.fleet.disks[at]);
        let board = station.board().clone();
        let (is_sound, is_saved) = (self.is_sound[at], station.saved().is_some());
        let (saving, is_entry) = match station.save() {
            Save::Nothing => {
                assert!(is_sound && is_saved && shared(&board) == shared(&disk.board));
                if !is_whole {
                    return;
                }
                (station.snapshot(), false)
            }
            Save::Entry(entry) => {
                assert!(is_sound && !is_saved);
                if is_whole {
                    (entry.into_snapshot(), false)
                } else {
                    (entry, true)
                }
            }
            Save::Snapshot(whole) => {
                assert!(!is_sound && !is_saved);
                (whole, false)
            }
        };
        let bytes = saving.bytes();
        assert!(is_entry || bytes == board.snapshot());
        let is_all = match (fate, is_entry) {
            (Fate::Lost, _) => false,
            (Fate::Half(cut), true) => {
                disk.journal.extend(&bytes[..cut.index(bytes.len())]);
                false
            }
            (_, true) => {
                disk.journal.extend(bytes);
                true
            }
            (_, false) => {
                disk.snapshot = bytes.to_vec();
                if !matches!(fate, Fate::Half(_)) {
                    disk.journal.clear();
                }
                true
            }
        };
        if is_all {
            disk.board = board;
        }
        let is_done = matches!(fate, Fate::Done);
        self.is_sound[at] = is_done;
        self.is_ahead[at] = !is_done && (is_all || self.is_ahead[at]);
        if is_done {
            let news = saving.done();
            assert!(news.is_empty() || !self.is_quiet[at]);
            self.is_quiet[at] = true;
            let said = observe(9, self.fleet.limits, &news.frames(&self.fleet.limits));
            let messages = ids(said.board(), Query::all());
            assert!(
                messages
                    .iter()
                    .all(|id| id.station().get() as usize == at + 1)
            );
            self.ship(at, &news);
        } else if is_forgotten {
            mem::forget(saving);
        }
    }

    /// Only a station that has saved all it holds has anything to say.
    fn speak(&mut self, at: usize, asked: &Index) {
        let station = &self.fleet.stations[at];
        let is_saved = shared(station.board()) == shared(&self.fleet.disks[at].board);
        let saved = station.saved();
        assert_eq!(saved.is_some(), self.is_sound[at] && is_saved);
        if let Some(saved) = saved {
            let owed = saved.owed(&asked.get(&self.beacons).2).unwrap();
            let seen = station.board().seen().clone();
            self.beacons.push((at, seen, saved.beacon()));
            self.ship(at, &owed);
        }
    }

    fn crash(&mut self, at: usize) {
        let fleet = &mut self.fleet;
        let id = fleet.stations[at].id();
        let mut back = fleet.disks[at].recover(id).unwrap();
        assert_eq!(back.board(), &fleet.disks[at].board);

        // Whatever left is known. A frame that named more would be refused, or change something.
        let known = shared(back.board());
        for (by, frame) in self.by.iter().zip(&fleet.log) {
            if *by == at {
                let _ = back.absorb(NOW, &decode(frame, &fleet.limits)).unwrap();
            }
        }
        assert_eq!(shared(back.board()), known);
        // A beacon stands for all that its board had seen, by name or by print.
        for (by, seen, _) in &self.beacons {
            assert!(*by != at || back.board().seen().covers(seen));
        }
        // So an identity can be minted again only if nobody ever heard of it.
        let seen = |station: &Station, dot| station.board().seen().contains(dot);
        fleet.sent.retain(|sent, _| {
            let is_kept = sent.station() != id || seen(&back, sent.dot());
            let mut others = (0..STATIONS).filter(|other| *other != at);
            assert!(is_kept || others.all(|other| !seen(&fleet.stations[other], sent.dot())));
            is_kept
        });
        // The fresh one again: what it was shown above may have taught it a later time.
        fleet.stations[at] = fleet.disks[at].recover(id).unwrap();
        self.is_sound[at] = false;
        self.is_quiet[at] = true;
        self.is_mute[at] |= mem::take(&mut self.is_ahead[at]);
    }
}

proptest! {
    /// Nothing that left is ever forgotten, and nothing that stands is never told.
    #[test]
    fn whatever_left_a_station_is_on_its_disk(events in prop::collection::vec(event(), 0..80)) {
        let mut world = World::new();
        for event in &events {
            match event {
                Event::Act(at, op) => world.act(*at, op),
                Event::Save { at, is_whole, fate, is_forgotten } => {
                    world.save(*at, *is_whole, fate, *is_forgotten);
                }
                Event::Speak(at, asked) => world.speak(*at, asked),
                Event::Crash(at) => world.crash(*at),
            }
        }
        for at in 0..STATIONS {
            world.save(at, false, &Fate::Done, false);
            world.crash(at);
            world.save(at, true, &Fate::Done, false);
        }
        // Two writes under one identity would clash here.
        let mut all = observe(9, world.fleet.limits, &world.fleet.log);
        let heard = shared(all.board());
        let nothing = &world.beacons[0].2;
        for (station, is_mute) in world.fleet.stations.iter().zip(world.is_mute) {
            if !is_mute {
                let _ = all
                    .absorb(NOW, &station.saved().unwrap().owed(nothing).unwrap())
                    .unwrap();
                prop_assert_eq!(&shared(all.board()), &heard);
            }
        }
    }
}

fn mail() -> Draft {
    draft("inbox", b"mail")
}

fn opened() -> [Station; 3] {
    let (id, limits) = (1.try_into().unwrap(), Limits::default());
    let whole = station(1, limits).board().snapshot();
    [
        Station::new(fora::BoardId::ZERO, id, &limits).unwrap(),
        restore(id, &whole, &limits).unwrap(),
        Station::recover(
            fora::BoardId::ZERO,
            id,
            &whole,
            &Journal::default(),
            &limits,
        )
        .unwrap(),
    ]
}

/// Its files, if it has any, may never have been synced.
#[test]
fn a_station_just_opened_saves_a_snapshot_before_all_else() {
    for mut one in opened() {
        assert!(is_whole_due(&mut one));
        let _ = one.send(NOW, mail()).unwrap();
        assert!(is_whole_due(&mut one));
        let whole = one.board().snapshot();
        assert_eq!(one.snapshot().bytes(), whole);
        assert!(is_whole_due(&mut one));
        // What it wrote before that is news too.
        assert!(!save(&mut one).is_empty());
        assert!(is_all_saved(&mut one));
    }
}

#[test]
fn after_a_save_that_was_not_done_only_a_snapshot_will_do() {
    let give_up: [fn(&mut Station); 6] = [
        |one| drop(due(one)),
        |one| mem::forget(due(one)),
        |one| drop(due(one).into_snapshot()),
        |one| mem::forget(due(one).into_snapshot()),
        |one| drop(one.snapshot()),
        |one| mem::forget(one.snapshot()),
    ];
    for give_up in give_up {
        let mut one = station(1, Limits::default());
        let _ = one.send(NOW, mail()).unwrap();
        give_up(&mut one);
        for _ in 0..2 {
            assert!(is_whole_due(&mut one));
        }
        assert!(!save(&mut one).is_empty());
        assert!(is_all_saved(&mut one));
    }
}

#[test]
fn nothing_is_said_while_anything_is_unsaved() {
    let (mut one, mut two) = (station(1, Limits::default()), station(2, Limits::default()));
    let sent = post(&mut two, NOW, mail());
    let ack = news_of(&mut two, |two| two.retire([sent.id]));
    let mut unsaved = |act: &dyn Fn(&mut Station)| {
        assert!(one.saved().is_some());
        act(&mut one);
        let is_unsaved = one.saved().is_none();
        match one.save() {
            Save::Nothing => assert!(!is_unsaved),
            Save::Entry(entry) => assert!(is_unsaved && !entry.bytes().is_empty()),
            Save::Snapshot(_) => panic!("no save had failed"),
        }
        let _ = save(&mut one);
        is_unsaved
    };
    let hear = |one: &mut Station, delta| drop(one.absorb(NOW, delta).unwrap());
    let (me, inbox, pin) = (address("me"), address("inbox"), label(Label::PIN));
    let on = Subject::Message(sent.id);
    let sends = |one: &mut Station| assert!(one.send(NOW, mail()).is_ok());
    assert!(unsaved(&sends));
    assert!(unsaved(&|one| hear(one, &sent.delta)));
    assert!(unsaved(&|one| one.label(&me, &on, &pin).unwrap()));
    assert!(unsaved(&|one| one.mark_all_read(&me, &inbox).unwrap()));
    assert!(unsaved(&|one| hear(one, &ack)));
    assert!(unsaved(&|one| one.forget_read(&me, &inbox).unwrap()));
    // A replay, a write that says nothing new, and a refusal change nothing.
    assert!(!unsaved(&|one| hear(one, &sent.delta)));
    assert!(!unsaved(&|one| one.retire([sent.id]).unwrap()));
    assert!(!unsaved(&|one| {
        let never = "2:9".parse().unwrap();
        assert_eq!(one.retire([never]), Err(Refusal::Unknown(never)));
    }));
}

/// A full mailbox refuses only once the whole change is worked out.
#[test]
fn a_refusal_leaves_nothing_unsaved() {
    let limits = Limits {
        max_messages_per_box: 1,
        ..Limits::default()
    };
    let (mut one, mut two) = (station(1, limits), station(2, limits));
    let _ = post(&mut one, NOW, mail());
    let other = post(&mut two, NOW, mail());
    assert!(one.send(NOW, mail()).is_err());
    assert!(one.absorb(NOW, &other.delta).is_err());
    assert!(is_all_saved(&mut one));
}

/// Its peers relay what they heard when a beacon asks for it.
#[test]
fn a_station_that_only_heard_has_no_news() {
    let (mut one, mut two) = (station(1, Limits::default()), station(2, Limits::default()));
    let own = post(&mut one, NOW, mail());
    let _ = two.absorb(NOW, &own.delta).unwrap();
    let sent = post(&mut two, NOW, mail());
    let ack = news_of(&mut two, |two| two.retire([own.id]));
    for heard in [&sent.delta, &ack] {
        let _ = one.absorb(NOW, heard).unwrap();
    }
    // That is gone already, so this changes nothing.
    one.retire([own.id]).unwrap();
    assert!(due(&mut one).into_snapshot().done().is_empty());
}

#[test]
fn news_is_what_a_station_changed_and_not_what_it_heard() {
    let (mut one, mut two) = (station(1, Limits::default()), station(2, Limits::default()));
    let gone = post(&mut two, NOW, mail());
    let own = post(&mut one, NOW, mail());
    let _ = one.absorb(NOW, &gone.delta).unwrap();
    let _ = two.absorb(NOW, &own.delta).unwrap();
    assert!(save(&mut one).is_empty());

    // All in one save: it hears a message, a label, and a removal, and retires and sends.
    let kept = post(&mut two, NOW, mail());
    let (me, on, pin) = (address("me"), Subject::Message(kept.id), label(Label::PIN));
    let pinned = news_of(&mut two, |two| two.label(&me, &on, &pin));
    let ack = news_of(&mut two, |two| two.retire([own.id]));
    for heard in [&kept.delta, &pinned, &ack] {
        let _ = one.absorb(NOW, heard).unwrap();
    }
    one.retire([gone.id]).unwrap();
    let sent = one.send(NOW, mail()).unwrap();
    let mut three = station(3, Limits::default());
    let _ = three.absorb(NOW, &save(&mut one)).unwrap();
    assert_eq!(ids(three.board(), Query::all()), [sent.id]);
    let told = DotRuns::from_iter([gone.id.dot(), sent.id.dot()]);
    assert_eq!(three.board().seen(), &told);
}

/// A read mark goes when a new one takes its place. Whoever hears of the one and not of the other
/// has mail that was read and is not any more.
#[test]
fn news_does_not_undo_what_others_read() {
    let [mut one, mut two, mut three] = [1, 2, 3].map(|id| station(id, Limits::default()));
    let (me, inbox) = (address("me"), address("inbox"));
    let [first, second] = [(); 2].map(|()| post(&mut two, NOW, mail()));
    let marked = news_of(&mut two, |two| two.mark_read(&me, &inbox, [first.id]));
    for heard in [&first.delta, &second.delta, &marked] {
        let _ = one.absorb(NOW, heard).unwrap();
        let _ = three.absorb(NOW, heard).unwrap();
    }
    assert!(save(&mut one).is_empty());

    // The longer mark reaches one station of the two, which then writes something itself.
    let longer = news_of(&mut two, |two| two.mark_read(&me, &inbox, [second.id]));
    let _ = one.absorb(NOW, &longer).unwrap();
    let _ = one.send(NOW, mail()).unwrap();
    let _ = three.absorb(NOW, &save(&mut one)).unwrap();
    let read = Query::all().read_by(&me);
    assert_eq!(ids(three.board(), read), [first.id]);
}

/// While nothing is saved, two stations retire a mailbox by turns, and what one of them retired is in
/// more pieces than it keeps.
#[test]
fn news_with_too_many_removals_leaves_them_to_the_next_answer() {
    let limits = Limits {
        max_messages_per_box: 3_000,
        max_read_runs: 3_000,
        ..Limits::default()
    };
    let [mut one, mut two, mut three] = [1, 2, 3].map(|id| station(id, limits));
    let old: Vec<_> = (0..2_200).map(|_| post(&mut two, NOW, mail())).collect();
    for post in &old {
        let _ = one.absorb(NOW, &post.delta).unwrap();
        let _ = three.absorb(NOW, &post.delta).unwrap();
    }
    assert!(save(&mut one).is_empty());
    let sent = one.send(NOW, mail()).unwrap();
    for pair in old.chunks(2) {
        one.retire([pair[0].id]).unwrap();
        let ack = news_of(&mut two, |two| two.retire([pair[1].id]));
        let _ = one.absorb(NOW, &ack).unwrap();
    }
    let _ = three.absorb(NOW, &save(&mut one)).unwrap();
    assert!(three.board().message(sent.id).is_some());
    assert!(three.board().message(old[0].id).is_some());

    repair(&mut three, &mut one);
    assert_eq!(ids(three.board(), Query::all()), [sent.id]);
    assert_eq!(shared(three.board()), shared(one.board()));
}

/// It speaks from the time of the whole board, like a repair. What a peer cannot take yet of a
/// removal, it still takes of a record.
#[test]
fn news_from_a_late_board_waits_but_for_its_records() {
    let (mut one, mut two) = (station(1, Limits::default()), station(2, Limits::default()));
    let gone = post(&mut one, NOW, mail());
    let late = NOW + Limits::default().max_lead + 1;
    let _ = post(&mut one, late, mail());
    let news = news_of(&mut one, |one| {
        one.retire([gone.id])?;
        one.label(
            &address("me"),
            &Subject::Topic(topic("t")),
            &label(Label::PIN),
        )
    });
    let is_early = |heard| matches!(heard, Err(Refusal::Ahead { .. }));
    assert!(is_early(two.absorb(NOW, &news)));
    let taken = news.atoms().filter(|atom| two.absorb(NOW, atom).is_ok());
    assert_eq!((taken.count(), two.board().label_count()), (1, 1));
    assert!(is_early(two.absorb(NOW, &news)));
    assert!(two.absorb(late, &news).is_ok());
}

/// Its peers would drop them anyway, but one that never heard of a label would be left with a gap.
#[test]
fn news_of_a_retirement_names_the_labels_that_went_with_it() {
    let (mut one, mut two) = (station(1, Limits::default()), station(2, Limits::default()));
    let sent = post(&mut one, NOW, mail());
    let _ = two.absorb(NOW, &sent.delta).unwrap();
    let (me, on, pin) = (address("me"), Subject::Message(sent.id), label(Label::PIN));
    let _lost = news_of(&mut one, |one| one.label(&me, &on, &pin));
    let ack = news_of(&mut one, |one| one.retire([sent.id]));
    let _ = two.absorb(NOW, &ack).unwrap();
    assert_eq!(shared(two.board()), shared(one.board()));
}

#[test]
fn news_held_back_by_a_failed_save_leaves_with_the_next_that_works() {
    let mut one = station(1, Limits::default());
    let first = one.send(NOW, mail()).unwrap();
    drop(one.save());
    let second = one.send(NOW, mail()).unwrap();
    drop(one.snapshot());
    let mut two = station(2, Limits::default());
    let _ = two.absorb(NOW, &one.snapshot().done()).unwrap();
    assert_eq!(ids(two.board(), Query::all()), [first.id, second.id]);
    // And only once.
    assert!(one.snapshot().done().is_empty());
}

/// The bytes that a station would write now. It then goes on as if they had arrived.
fn entry_of(station: &mut Station) -> Vec<u8> {
    let entry = due(station);
    let bytes = entry.bytes().to_vec();
    let _ = entry.done();
    bytes
}

#[test]
fn a_message_sent_and_retired_between_saves_costs_one_span() {
    let mut one = station(1, Limits::default());
    let mut passing = |count| {
        for _ in 0..count {
            let sent = one.send(NOW, draft("inbox", &[7; 4_000])).unwrap();
            one.retire([sent.id]).unwrap();
        }
        entry_of(&mut one).len()
    };
    assert!(passing(1) < 80);
    assert!(passing(200) < 80);
}

/// Nothing is not a save, so asking twice cannot leave a snapshot due.
#[test]
fn where_nothing_is_unsaved_there_is_no_save_to_drop() {
    let mut one = station(1, Limits::default());
    for _ in 0..2 {
        assert!(is_all_saved(&mut one) && is_all_saved(&mut one));
        let _ = post(&mut one, NOW, mail());
    }
}

/// A host that asks for no more than what is due recovers from any one failure by itself.
#[test]
fn a_host_that_only_asks_what_to_save_saves_again_after_a_failure() {
    let mut one = station(1, Limits::default());
    let mut disk = Disk {
        snapshot: one.board().snapshot(),
        journal: Vec::new(),
        board: one.board().clone(),
    };
    for is_failing in [false, true, false, false] {
        let _ = one.send(NOW, mail()).unwrap();
        if is_failing {
            drop(one.save());
        } else {
            let _ = disk.save(&mut one);
        }
    }
    assert_eq!(disk.recover(one.id()).unwrap().board(), one.board());
}

/// Either borrows a board full of mail, and a host may log it.
#[test]
fn what_is_printed_of_a_save_holds_no_mail() {
    let mut one = station(1, Limits::default());
    let _ = one.send(NOW, mail()).unwrap();
    let saving = due(&mut one);
    let len = saving.bytes().len();
    assert_eq!(
        format!("{saving:?}"),
        format!("Saving {{ len: {len}, .. }}")
    );
    let _ = saving.done();
    assert_eq!(format!("{:?}", saved(&mut one)), "Saved { .. }");
}

/// What is gone has the horizon of whoever says so, which can be later than all that is known here.
#[test]
fn an_entry_takes_along_a_later_time_that_was_heard_before() {
    let (mut one, mut two) = (station(1, Limits::default()), station(2, Limits::default()));
    let mut disk = Disk {
        snapshot: one.board().snapshot(),
        journal: Vec::new(),
        board: one.board().clone(),
    };
    let first = post(&mut two, NOW, mail());
    let ack = news_of(&mut two, |two| two.retire([first.id]));
    let _ = one.absorb(NOW, &ack).unwrap();
    let _ = disk.save(&mut one);
    let nothing = saved(&mut station(3, Limits::default())).beacon();
    let late = post(&mut two, NOW + 9, mail());
    let known = saved(&mut two)
        .owed(&nothing)
        .unwrap()
        .atoms()
        .next()
        .unwrap();
    assert_eq!(one.absorb(NOW, &known), Ok(Absorbed::default()));
    assert_eq!(one.board().horizon(), late.stamp);
    assert!(one.saved().is_some());

    // Forgotten in a crash, it was the time of no message that is on this board.
    let back = disk.recover(one.id()).unwrap();
    assert_eq!(shared(back.board()), shared(one.board()));
    assert_eq!(back.board().horizon(), first.stamp);
    let next = one.send(NOW, mail()).unwrap();
    assert!(next.stamp > late.stamp);
    let _ = disk.save(&mut one);
    assert_eq!(disk.recover(one.id()).unwrap().board(), one.board());
}

/// What no save would take is given up by starting again. Nobody has heard of it.
#[test]
fn a_write_that_never_reached_the_disk_can_be_given_up() {
    let mut one = station(1, Limits::default());
    let before = one.board().snapshot();
    let lost = one.send(NOW, mail()).unwrap();
    drop(one.save());
    let mut back = restore(one.id(), &before, &Limits::default()).unwrap();
    let next: MessageId = back.send(NOW, mail()).unwrap().id;
    assert_eq!(next, lost.id);
    assert!(back.saved().is_none() && !back.snapshot().done().is_empty());
}
