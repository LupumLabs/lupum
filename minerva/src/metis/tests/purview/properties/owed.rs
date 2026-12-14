extern crate alloc;

use alloc::vec::Vec;

use super::{REPLICAS, arb_ops, run, station_of};
use proptest::prelude::*;

proptest! {
    /// `owed` is exactly `state.delta_for(row)` for the peer's row.
    #[test]
    fn prop_owed_is_delta_for_against_the_row(ops in arb_ops()) {
        let transcript = run(&ops);
        let roster: Vec<u32> = (0..REPLICAS).map(station_of).collect();
        for state in &transcript.live {
            for tracker in &transcript.trackers {
                for &peer in &roster {
                    let owed = tracker.owed(state, peer).expect("peer is on the roster");
                    let row = tracker.of(peer).expect("peer is on the roster");
                    let expected = state.delta_for(row);
                    prop_assert_eq!(owed, expected);
                }
            }
        }
    }

    /// THE targeting theorem: for run-reached states, replica `owner` builds
    /// the delta it owes `peer` off *its own tracker's* row for `peer`, and
    /// merging that delta into `peer`'s true state reaches exactly what merging
    /// `owner`'s full state would, for every ordered roster pair. Over-shipping
    /// (a lagging row) is harmless. This fixture keeps rows as lower bounds by
    /// vouching only each simulated sender's live state.
    #[test]
    fn prop_owed_delta_converges_like_the_full_state(ops in arb_ops()) {
        let transcript = run(&ops);
        for owner in 0..REPLICAS {
            let state = &transcript.live[owner];
            let tracker = &transcript.trackers[owner];
            for (peer_replica, peer_true) in transcript.live.iter().enumerate() {
                let peer = station_of(peer_replica);
                let owed = tracker.owed(state, peer).expect("peer is on the roster");
                let via_owed = peer_true.merge(&owed);
                let via_full = peer_true.merge(state);
                prop_assert_eq!(&via_owed, &via_full);
            }
        }
    }

    /// For this generated run, every row stays below the simulated peer's live
    /// context. The fixture vouches only that peer's state, so this protects the
    /// caller discipline without claiming that `Received` validates arbitrary
    /// source attributions.
    #[test]
    fn prop_received_rows_stay_lower_bounds(ops in arb_ops()) {
        let transcript = run(&ops);
        for owner in 0..REPLICAS {
            let tracker = &transcript.trackers[owner];
            for (peer_replica, peer_true) in transcript.live.iter().enumerate() {
                let peer = station_of(peer_replica);
                let row = tracker.of(peer).expect("peer is on the roster");
                let peer_true = peer_true.context();
                // The row never claims a dot the peer does not truly hold: the
                // row merged into the peer's true context is exactly that context
                // (the row is absorbed, adding nothing new).
                let rejoin = peer_true.merge(row);
                prop_assert_eq!(&rejoin, peer_true);
            }
        }
    }
}
