//! Three to five stations on a bad network: loss, duplication, reordering, partitions, stations
//! down for a while, and answers cut to a few small frames a round.

mod support;

use std::collections::BTreeSet;
use std::iter::repeat_with;
use std::num::NonZeroUsize;
use std::ops::Range;

use fora::{Beacon, Board, Dot, Label, Limit, Limits, MessageId, Query, Refusal, Saved, Subject};
use prop::sample::Index;
use proptest::prelude::*;
use support::*;

const MOST_STATIONS: usize = 5;
const MOST_EVENTS: usize = 120;

/// Stations are named modulo how many there are.
#[derive(Clone, Debug)]
enum Event {
    /// An operation whose delta reaches a peer or not, by bit.
    Act(usize, Op, u8),
    /// Some frames in answer to a beacon of the first station, or to an old one of anybody's, from
    /// the station so many further on. Each arrives or not, by bit.
    Answer(usize, usize, Option<Index>, u8),
    /// From now on these links are down, and no others.
    Cut(u16),
    /// Lose memory, and miss everything until the next start.
    Stop(usize),
    Start(usize),
    /// Replace the snapshot, and empty the journal.
    Compact(usize),
}

/// The bit of the link between two stations.
fn link(a: usize, b: usize) -> u16 {
    let (a, b) = (a.min(b), a.max(b));
    1 << (b * (b - 1) / 2 + a)
}

/// Every link from one side to the other. Stations take sides by bit.
fn between(sides: usize) -> u16 {
    let pairs = (0..MOST_STATIONS).flat_map(|b| (0..b).map(move |a| (a, b)));
    let apart = pairs.filter(|(a, b)| (sides >> a ^ sides >> b) & 1 == 1);
    apart.fold(0, |cut, (a, b)| cut | link(a, b))
}

fn event() -> impl Strategy<Value = Event> {
    let old = prop::option::weighted(0.2, any::<Index>());
    let arrive = prop_oneof![Just(!0), any::<u8>()];
    let at = || 0..MOST_STATIONS;
    let cut = prop_oneof![Just(0), (0..32usize).prop_map(between), any::<u16>()];
    prop_oneof![
        24 => (at(), op(), any::<u8>()).prop_map(|(at, op, bits)| Event::Act(at, op, bits)),
        8 => (at(), at(), old, arrive)
            .prop_map(|(to, gap, old, bits)| Event::Answer(to, gap, old, bits)),
        2 => cut.prop_map(Event::Cut),
        1 => at().prop_map(Event::Stop),
        2 => at().prop_map(Event::Start),
        1 => at().prop_map(Event::Compact),
    ]
}

/// What a station's host keeps for it, apart from its disk.
struct Host {
    is_up: bool,
    /// Where the next answer to each peer starts. Any dot will do, even one from before a crash.
    next: [Option<Dot>; MOST_STATIONS],
    /// Whether it heard a delta in part, or from one who had. It may know then that a read mark is
    /// gone, and not what came in its place.
    is_torn: bool,
    /// The same of the board on its disk.
    was_torn: bool,
}

/// A frame of the log.
struct Shipped {
    by: usize,
    /// All that one operation wrote.
    is_whole: bool,
}

struct World {
    fleet: Fleet,
    hosts: Vec<Host>,
    /// One for each frame of the log.
    shipped: Vec<Shipped>,
    /// Beacons of the past, an empty board's first.
    beacons: Vec<Beacon>,
    cut: u16,
    /// Frames in an answer.
    most: NonZeroUsize,
}

/// The live messages, by who has read them.
fn read(board: &Board) -> BTreeSet<(u8, MessageId)> {
    let of = |who| {
        let read = Query::all().read_by(&reader(who));
        ids(board, read).into_iter().map(move |id| (who, id))
    };
    (0..2).flat_map(of).collect()
}

impl World {
    fn new(stations: usize, most: NonZeroUsize) -> Self {
        let limits = Limits {
            max_stations: MOST_STATIONS,
            max_payload_bytes: 40,
            max_messages_per_box: 1_024,
            // Labels from many stations can meet on one message.
            max_labels_per_message: MOST_EVENTS,
            ..Limits::default()
        };
        let fleet = Fleet::of(stations as u32, tight(limits));
        let host = || Host {
            is_up: true,
            next: [None; MOST_STATIONS],
            is_torn: false,
            was_torn: false,
        };
        let hosts = repeat_with(host).take(stations).collect();
        let beacons = vec![fleet.stations[0].saved().unwrap().beacon()];
        Self {
            fleet,
            hosts,
            shipped: Vec::new(),
            beacons,
            cut: 0,
            most,
        }
    }

    fn board(&self, at: usize) -> &Board {
        self.fleet.stations[at].board()
    }

    /// What a station says. It has to have saved.
    fn saved(&self, at: usize) -> Saved<'_> {
        self.fleet.stations[at].saved().unwrap()
    }

    fn is_linked(&self, a: usize, b: usize) -> bool {
        self.hosts[a].is_up && self.hosts[b].is_up && self.cut & link(a, b) == 0
    }

    /// Hands over frames of the log, new or old, if there is a way. What was read stays read where
    /// all came whole.
    fn deliver(&mut self, frames: Range<usize>, to: usize, is_whole: bool) {
        let from = self.shipped[frames.start].by;
        // A frame may outlive its sender.
        if !self.hosts[to].is_up || from != to && self.cut & link(from, to) != 0 {
            return;
        }
        let known = read(self.board(to));
        for frame in &self.fleet.log[frames] {
            let delta = decode(frame, &self.fleet.limits);
            let _ = self.fleet.stations[to].absorb(NOW, &delta).unwrap();
            // A write made now sorts after all that was seen here, retired or not.
            let board = self.fleet.stations[to].board();
            let is_seen = |id: &MessageId| board.seen().contains(id.dot());
            let mut seen = self.fleet.sent.iter().filter(|(id, _)| is_seen(id));
            assert!(seen.all(|(_, message)| message.stamp <= board.horizon()));
        }
        self.hosts[to].is_torn |= !is_whole;
        let (board, read) = (self.board(to), read(self.board(to)));
        let stays = |at: &(u8, MessageId)| read.contains(at) || board.message(at.1).is_none();
        assert!(self.hosts[to].is_torn || known.iter().all(stays));
    }

    fn act(&mut self, at: usize, op: &Op, bits: u8) {
        let begun = self.shipped.len();
        if let Op::Deliver(pick) = op {
            if begun > 0 {
                let frame = pick.index(begun);
                self.deliver(frame..frame + 1, at, self.shipped[frame].is_whole);
            }
        } else if self.hosts[at].is_up {
            match self.fleet.act(at, op) {
                // A read mark over mail past many gaps can be too long for so small a frame.
                Err(Refusal::Limit {
                    limit: Limit::FrameBytes,
                    ..
                }) => return,
                step => step.unwrap(),
            }
            self.save(at, false);
            let frames = begun..self.shipped.len();
            self.beacons.push(self.saved(at).beacon());
            if !frames.is_empty() {
                let peers = (0..self.hosts.len()).filter(|peer| *peer != at);
                let told = peers.filter(|peer| bits >> peer & 1 == 1);
                told.for_each(|peer| self.deliver(frames.clone(), peer, true));
            }
        }
    }

    fn answer(&mut self, to: usize, from: usize, old: Option<Index>, bits: u8) {
        if self.is_linked(from, to) {
            self.save(to, false);
            self.save(from, false);
            let new = self.saved(to).beacon();
            let asked = old.as_ref().map_or(&new, |old| old.get(&self.beacons));
            let owed = self.saved(from).owed(asked).unwrap();
            let next = self.hosts[from].next[to];
            let (frames, next) = owed.frames_from(next, self.most, &self.fleet.limits);
            self.hosts[from].next[to] = next;
            let begun = self.shipped.len();
            self.fleet.log.extend(frames);
            let frames = begun..self.fleet.log.len();
            self.shipped.extend(frames.clone().map(|_| Shipped {
                by: from,
                is_whole: false,
            }));
            // An old beacon may be someone else's.
            let is_all = old.is_none() && next.is_none();
            if is_all && bits.trailing_ones() as usize >= frames.len() && !frames.is_empty() {
                self.deliver(frames, to, !self.hosts[from].is_torn);
            } else {
                let arrived = frames.filter(|frame| bits >> (frame - begun) & 1 == 1);
                arrived.for_each(|frame| self.deliver(frame..frame + 1, to, false));
            }
        }
    }

    /// Adds what is new to the journal, or puts a snapshot in place of all. Then what was written here
    /// may be shipped.
    fn save(&mut self, at: usize, is_whole: bool) {
        let host = &mut self.hosts[at];
        if host.is_up {
            host.was_torn = host.is_torn;
            let begun = self.fleet.log.len();
            if is_whole {
                self.fleet.compact(at);
            } else {
                self.fleet.save(at);
            }
            let frames = self.fleet.log.len() - begun;
            self.shipped.extend((0..frames).map(|_| Shipped {
                by: at,
                is_whole: frames == 1,
            }));
        }
    }

    /// The disk gives back the very board it was given.
    fn start(&mut self, at: usize) {
        let host = &mut self.hosts[at];
        if !host.is_up {
            let (station, disk) = (&mut self.fleet.stations[at], &self.fleet.disks[at]);
            let back = disk.recover(station.id()).unwrap();
            assert_eq!(back.board(), &disk.board);
            *station = back;
            (host.is_up, host.is_torn) = (true, host.was_torn);
        }
    }

    /// After one last crash each hears only its neighbours in a row, a round from each in a beat,
    /// and all is well before long. Then nobody has anything to say.
    fn agree(&mut self) {
        let stations = self.hosts.len();
        for at in 0..stations {
            self.hosts[at].is_up = false;
            self.start(at);
        }
        self.cut = (1..stations).fold(!0, |cut, at| cut & !link(at - 1, at));
        let pairs = (0..stations).flat_map(|to| (0..stations).map(move |from| (to, from)));
        let pairs: Vec<_> = pairs.filter(|(to, from)| to.abs_diff(*from) == 1).collect();

        // A frame says at least one dot, so an answer goes round in this many rounds. By then a
        // neighbour has all that was here when it began.
        let minted = self.fleet.stations.iter().map(|station| {
            let own = station.id().get();
            let latest = station.board().seen().latest(own);
            latest.map_or(0, |dot| dot.counter() as usize)
        });
        let turn = minted.sum::<usize>().div_ceil(self.most.get());
        let mut beats = 0;
        loop {
            (0..stations).for_each(|at| self.save(at, false));
            let is_silent = pairs.iter().all(|&(to, from)| {
                let beacon = self.saved(to).beacon();
                self.saved(from).owed(&beacon).unwrap().is_empty()
                    && !self.board(from).is_behind(&beacon).unwrap()
            });
            if is_silent {
                break;
            }
            assert!(
                beats < (stations - 1) * turn,
                "{beats} beats, {turn} rounds in a turn"
            );
            beats += 1;
            pairs
                .iter()
                .for_each(|&(to, from)| self.answer(to, from, None, !0));
        }

        let Fleet {
            sent,
            retired,
            read: marked,
            ..
        } = &self.fleet;
        let left = sent.len() - retired.len();
        let marked = (0..2).flat_map(|who| {
            let of = marked.iter().filter(move |(by, _)| *by == reader(who));
            of.map(move |(_, id)| (who, *id))
        });
        let marked: BTreeSet<_> = marked.filter(|(_, id)| !retired.contains(id)).collect();
        for at in 0..stations {
            let board = self.board(at);
            assert_eq!(shared(board), shared(self.board(0)));
            assert_eq!((board.len(), read(board)), (left, marked.clone()));
        }
    }
}

/// Who hears each of the first messages. At times there are so many that a beacon cannot list the gaps.
fn old_mail() -> impl Strategy<Value = Vec<u8>> {
    let heard = |count| prop::collection::vec(any::<u8>(), count);
    prop_oneof![15 => heard(0..80), 1 => heard(300..400)]
}

proptest! {
    #[test]
    fn a_bad_network_only_delays_agreement(
        stations in 3..=MOST_STATIONS,
        old in old_mail(),
        most in 1..=3usize,
        events in prop::collection::vec(event(), 0..MOST_EVENTS),
    ) {
        let mut world = World::new(stations, most.try_into().unwrap());
        // Answers about it take several frames.
        let send = Op::Send { to: 0, topic: 0, reply: None, body: 0 };
        old.iter().for_each(|bits| world.act(0, &send, *bits));
        for event in &events {
            match event {
                Event::Act(at, op, bits) => world.act(at % stations, op, *bits),
                Event::Answer(to, gap, old, bits) => {
                    let to = to % stations;
                    let from = (to + 1 + gap % (stations - 1)) % stations;
                    world.answer(to, from, *old, *bits);
                }
                Event::Cut(links) => world.cut = *links,
                Event::Stop(at) => world.hosts[at % stations].is_up = false,
                Event::Start(at) => world.start(at % stations),
                Event::Compact(at) => world.save(at % stations, true),
            }
        }
        world.agree();
    }
}

/// Each label was within the default ceiling where it was made. All of them together are not.
#[test]
fn labels_that_every_station_made_meet_on_one_message() {
    const NAMES: [&str; 2] = [Label::PIN, Label::MUTE];
    let mut world = World::new(MOST_STATIONS, NonZeroUsize::MIN);
    let send = Op::Send {
        to: 0,
        topic: 0,
        reply: None,
        body: 0,
    };
    world.act(0, &send, !0);
    let mail = Subject::Message(*world.fleet.sent.keys().next().unwrap());
    for at in 0..MOST_STATIONS {
        for owner in 0..2 {
            for name in NAMES {
                let station = &mut world.fleet.stations[at];
                station.label(&reader(owner), &mail, &label(name)).unwrap();
                assert!(station.saved().is_none());
            }
        }
        world.save(at, true);
    }
    world.agree();
    let made = 2 * NAMES.len() * MOST_STATIONS;
    assert_eq!(world.board(0).label_count(), made);
    assert!(made > Limits::default().max_labels_per_message);
}

/// It says nothing then, and all else goes on.
#[test]
fn a_read_mark_too_long_for_a_frame_is_refused() {
    let mut world = World::new(3, NonZeroUsize::MIN);
    let send = Op::Send {
        to: 0,
        topic: 0,
        reply: None,
        body: 0,
    };
    (0..200).for_each(|n| world.act(0, &send, (n % 2) << 1));
    let refused = world.fleet.stations[1].mark_all_read(&reader(0), &mailbox(0));
    assert!(matches!(
        refused,
        Err(Refusal::Limit {
            limit: Limit::FrameBytes,
            ..
        })
    ));
    let shipped = world.shipped.len();
    world.act(
        1,
        &Op::ReadAll {
            reader: 0,
            mailbox: 0,
        },
        !0,
    );
    assert_eq!(
        (world.shipped.len(), world.board(1).read_mark_count()),
        (shipped, 0)
    );
    world.agree();
}
