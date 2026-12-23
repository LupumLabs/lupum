//! A fleet on a bad network: loss, duplication, reordering, crashes, and tight ceilings.

mod support;

use fora::{Limits, Station};
use proptest::prelude::*;
use support::*;

#[derive(Clone, Debug)]
enum Event {
    /// An operation whose frames each reach a peer or not, by bit.
    Act(usize, Op, u8),
    /// One beacon round between two stations.
    Repair(usize, usize),
    /// Answer an old beacon, and deliver the answer to anyone.
    Answer {
        from: usize,
        to: usize,
        beacon: prop::sample::Index,
    },
    /// Lose memory; come back from what was persisted.
    Crash(usize),
}

fn event() -> impl Strategy<Value = Event> {
    prop_oneof![
        12 => (0..3usize, op(), any::<u8>()).prop_map(|(at, op, bits)| Event::Act(at, op, bits)),
        1 => (0..3usize, 1..3usize).prop_map(|(to, gap)| Event::Repair(to, (to + gap) % 3)),
        2 => (0..3usize, 1..3usize, any::<prop::sample::Index>()).prop_map(|(from, gap, beacon)| {
            Event::Answer { from, to: (from + gap) % 3, beacon }
        }),
        1 => (0..3usize).prop_map(Event::Crash),
    ]
}

/// Persist, then ship.
fn act(fleet: &mut Fleet, disk: &mut [Vec<u8>], at: usize, op: &Op, bits: u8) {
    let shipped = fleet.log.len();
    fleet.step(at, op).unwrap();
    disk[at] = fleet.stations[at].board().snapshot();
    for frame in &fleet.log[shipped..] {
        for peer in (0..3).filter(|peer| *peer != at && bits >> peer & 1 == 1) {
            let delta = decode(frame, &fleet.limits);
            let _ = fleet.stations[peer].absorb(NOW, &delta).unwrap();
        }
    }
}

proptest! {
    #[test]
    fn a_bad_network_only_delays_agreement(events in prop::collection::vec(event(), 0..90)) {
        let mut fleet = Fleet::new(Limits::default());
        let mut disk: Vec<_> = fleet.stations.iter().map(|s| s.board().snapshot()).collect();
        let mut beacons = vec![fleet.stations[0].board().beacon()];
        for event in &events {
            match event {
                Event::Act(at, op, bits) => {
                    act(&mut fleet, &mut disk, *at, op, *bits);
                    beacons.push(fleet.stations[*at].board().beacon());
                }
                Event::Answer { from, to, beacon } => {
                    let owed = fleet.stations[*from].board().owed(beacon.get(&beacons));
                    let _ = fleet.stations[*to].absorb(NOW, &owed).unwrap();
                }
                Event::Repair(to, from) => {
                    let [to, from] = fleet.stations.get_disjoint_mut([*to, *from]).unwrap();
                    repair(to, from);
                }
                Event::Crash(at) => {
                    let id = fleet.stations[*at].id();
                    fleet.stations[*at] = Station::restore(id, fleet.limits, &disk[*at]).unwrap();
                }
            }
        }
        // Up the chain and back down: every station has then heard from every other.
        for (to, from) in [(1, 0), (2, 1), (1, 2), (0, 1)] {
            let [to, from] = fleet.stations.get_disjoint_mut([to, from]).unwrap();
            repair(to, from);
        }
        let board = shared(fleet.stations[0].board());
        for station in &fleet.stations {
            prop_assert_eq!(&shared(station.board()), &board);
        }
        prop_assert_eq!(fleet.stations[0].board().len(), fleet.sent.len() - fleet.retired.len());
    }
}
