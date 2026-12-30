//! Rank-law preservation and proof-target readiness property tests.
//!
//! Independently verifies the three rank-law invariants stated in `src/text/run.rs`
//! across arbitrary multi-station edits, deletions, prepends, splits, joins,
//! out-of-order deliveries, `changes_since`, and `Snapshot` / `Change` wire
//! round-trips:
//! 1. Ticks start at 1 and leave no gap across all woven elements (`1..=max_tick`).
//! 2. Every station's dots form a complete prefix `1..=high_water` with strictly
//!    rising ticks (`tick(s, c) < tick(s, c + 1)`) and `c <= tick(s, c)`.
//! 3. Origin-anchored elements have `tick == 1`, and dot-anchored elements have
//!    their anchor present in the history with `tick(anchor) < tick(element)`.

use std::collections::{BTreeMap, BTreeSet};

use minerva::kairos::Kairos;
use minerva::metis::{Anchor, Dot};
use proptest::prelude::*;
use proptest::sample::Index;
use rhapsode::text::{Change, Claim, DocumentId, Snapshot, TextLimits};
use rhapsode::{Text, Writer};

const DOC: DocumentId = DocumentId(0x5241_4e4b);

fn decode_tick(dot: Dot, rank: Kairos) -> u64 {
    let raw = (u128::from(rank.physical()) << 16) | u128::from(rank.logical());
    let tick = u64::try_from(raw).expect("assigned tick fits u64");
    assert!(tick >= 1, "assigned tick must be one-based for {dot:?}");
    assert_eq!(
        rank,
        Kairos::new(tick >> 16, tick as u16, dot.station(), 0u16),
        "rank does not match canonical rank_at encoding for {dot:?}"
    );
    tick
}

/// Independently verifies every rank-law and visibility invariant on `snapshot`.
fn assert_rank_law(snapshot: &Snapshot) {
    let seq = snapshot.sequence();
    let woven = seq.woven();
    let mut ticks_by_dot: BTreeMap<Dot, u64> = BTreeMap::new();
    let mut anchors_by_dot: BTreeMap<Dot, Anchor> = BTreeMap::new();
    let mut seen_ticks: BTreeSet<u64> = BTreeSet::new();

    for row in woven.stations() {
        let station = row.station();
        let high = row.high_water();
        assert!(
            high >= 1,
            "woven station {station} must have nonzero high water"
        );
        let mut prev_tick = 0u64;
        for counter in 1..=high {
            let dot = Dot::from_parts(station, counter).unwrap();
            let locus = seq
                .locus(dot)
                .unwrap_or_else(|| panic!("missing locus for woven prefix dot {dot:?}"));
            let tick = decode_tick(dot, locus.rank);
            assert!(
                tick >= counter,
                "tick {tick} fell below station counter {counter} for {dot:?}"
            );
            assert!(
                tick > prev_tick,
                "ticks failed to rise strictly along station {station}: {prev_tick} -> {tick}"
            );
            prev_tick = tick;
            ticks_by_dot.insert(dot, tick);
            anchors_by_dot.insert(dot, locus.anchor);
            seen_ticks.insert(tick);
        }
    }

    assert_eq!(
        ticks_by_dot.len(),
        seq.skeleton_len(),
        "woven prefix count must equal skeleton_len"
    );

    // Law 1: ticks start at 1 and leave no gap across the complete history.
    if ticks_by_dot.is_empty() {
        assert!(seen_ticks.is_empty());
    } else {
        let min_tick = *seen_ticks.first().unwrap();
        let max_tick = *seen_ticks.last().unwrap();
        assert_eq!(min_tick, 1, "ticks must start at 1");
        assert_eq!(
            seen_ticks.len() as u64,
            max_tick,
            "gap in ticks: expected 1..={max_tick}, saw {} distinct ticks",
            seen_ticks.len()
        );
    }

    // Law 3: origin elements have tick 1; dot-anchored elements strictly exceed their anchor's tick.
    for (&dot, &anchor) in &anchors_by_dot {
        let tick = ticks_by_dot[&dot];
        match anchor.dot() {
            None => assert_eq!(tick, 1, "origin-anchored {dot:?} had tick {tick} != 1"),
            Some(raw_anchor) => {
                let anchor_dot = Dot::try_from(raw_anchor).expect("anchor dot is one-based");
                let anchor_tick = *ticks_by_dot
                    .get(&anchor_dot)
                    .unwrap_or_else(|| panic!("anchor {anchor_dot:?} of {dot:?} missing"));
                assert!(
                    anchor_tick < tick,
                    "anchor {anchor_dot:?} tick {anchor_tick} not < dependent {dot:?} tick {tick}"
                );
            }
        }
    }

    // Visibility consistency: `characters` keys equal `sequence.order()`.
    let visible_order: BTreeSet<Dot> = seq.order().into_iter().collect();
    let char_keys: BTreeSet<Dot> = snapshot.characters().keys().copied().collect();
    assert_eq!(
        visible_order, char_keys,
        "visible dots and characters diverged"
    );
}

#[derive(Clone, Debug)]
enum Op {
    Replace {
        peer: usize,
        start: Index,
        width: usize,
        text: String,
    },
    Prepend {
        peer: usize,
        text: String,
    },
    DeleteAll {
        peer: usize,
    },
    Sync {
        src: usize,
        dst: usize,
        via_wire: bool,
    },
    DeliverOld {
        src: usize,
        dst: usize,
        slot: Index,
    },
    RestoreRoundTrip {
        peer: usize,
    },
}

fn op_strategy(peers: usize) -> impl Strategy<Value = Op> {
    let text_strat = prop_oneof![
        Just(String::new()),
        "[a-d]{1,4}",
        Just(String::from("🦀")),
        Just(String::from("é中")),
    ];
    prop_oneof![
        4 => (0..peers, any::<Index>(), 0..5usize, text_strat.clone()).prop_map(
            |(peer, start, width, text)| Op::Replace { peer, start, width, text }
        ),
        2 => (0..peers, text_strat).prop_map(|(peer, text)| Op::Prepend { peer, text }),
        1 => (0..peers).prop_map(|peer| Op::DeleteAll { peer }),
        3 => (0..peers, 0..peers, any::<bool>()).prop_map(|(src, dst, via_wire)| Op::Sync {
            src,
            dst,
            via_wire,
        }),
        2 => (0..peers, 0..peers, any::<Index>()).prop_map(|(src, dst, slot)| Op::DeliverOld {
            src,
            dst,
            slot,
        }),
        1 => (0..peers).prop_map(|peer| Op::RestoreRoundTrip { peer }),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// Verifies that every local edit, prepend, full deletion, out-of-order/stale change
    /// delivery, sync exchange, and snapshot restore preserves the full rank law on every
    /// peer and converges to identical snapshots and text across all peers.
    #[test]
    fn multi_station_histories_preserve_rank_law_and_converge(
        ops in prop::collection::vec(op_strategy(4), 1..60),
    ) {
        let limits = TextLimits::default();
        // Include station 0 explicitly because its rank weaving bypasses `LocalClock`.
        let stations = [0u32, 1, 2, 7];
        let mut peers: Vec<Text> = stations
            .into_iter()
            .map(|s| Text::new(DOC, Writer::assume_exclusive(s), limits))
            .collect();
        let mut saved_changes: Vec<Vec<Vec<u8>>> = vec![Vec::new(); peers.len()];

        for op in ops {
            match op {
                Op::Replace { peer, start, width, text } => {
                    let len = peers[peer].len();
                    let s = start.index(len + 1);
                    let e = (s + width).min(len);
                    let chg = peers[peer].replace(s..e, &text).unwrap();
                    saved_changes[peer].push(chg.to_bytes().unwrap());
                    assert_rank_law(peers[peer].snapshot());
                }
                Op::Prepend { peer, text } => {
                    let chg = peers[peer].insert(0, &text).unwrap();
                    saved_changes[peer].push(chg.to_bytes().unwrap());
                    assert_rank_law(peers[peer].snapshot());
                }
                Op::DeleteAll { peer } => {
                    let len = peers[peer].len();
                    if len > 0 {
                        let chg = peers[peer].delete(0..len).unwrap();
                        saved_changes[peer].push(chg.to_bytes().unwrap());
                    }
                    assert_rank_law(peers[peer].snapshot());
                }
                Op::Sync { src, dst, via_wire } => {
                    if src == dst {
                        continue;
                    }
                    if via_wire {
                        let claim_bytes = peers[dst].claim().to_bytes().unwrap();
                        let claim = Claim::from_bytes(&claim_bytes, limits).unwrap();
                        let chg_bytes = peers[src].changes_since(&claim).unwrap().to_bytes().unwrap();
                        let chg = Change::from_bytes(&chg_bytes, limits).unwrap();
                        peers[dst].receive(&chg).unwrap();
                    } else {
                        let claim = peers[dst].claim();
                        let chg = peers[src].changes_since(&claim).unwrap();
                        peers[dst].receive(&chg).unwrap();
                    }
                    assert_rank_law(peers[dst].snapshot());
                }
                Op::DeliverOld { src, dst, slot } => {
                    if src == dst || saved_changes[src].is_empty() {
                        continue;
                    }
                    let idx = slot.index(saved_changes[src].len());
                    let chg = Change::from_bytes(&saved_changes[src][idx], limits).unwrap();
                    // May return Ok(true/false) or Err(Premature); either way rank law must hold.
                    let _ = peers[dst].receive(&chg);
                    assert_rank_law(peers[dst].snapshot());
                }
                Op::RestoreRoundTrip { peer } => {
                    let snap_bytes = peers[peer].snapshot().to_bytes().unwrap();
                    let decoded = Snapshot::from_bytes(&snap_bytes, limits).unwrap();
                    assert_rank_law(&decoded);
                    let restored =
                        Text::restore(decoded, Writer::assume_exclusive(stations[peer]), limits)
                            .unwrap();
                    assert_eq!(restored.text(), peers[peer].text());
                    assert_eq!(restored.snapshot().to_bytes().unwrap(), snap_bytes);
                    peers[peer] = restored;
                }
            }
        }

        // Full all-pairs convergence + rank-law verification.
        for i in 0..peers.len() {
            for j in 0..peers.len() {
                if i != j {
                    let claim = peers[j].claim();
                    let delta = peers[i].changes_since(&claim).unwrap();
                    peers[j].receive(&delta).unwrap();
                }
            }
        }
        let expected_text = peers[0].text();
        let expected_snap = peers[0].snapshot().to_bytes().unwrap();
        for peer in &peers {
            assert_rank_law(peer.snapshot());
            assert_eq!(peer.text(), expected_text);
            assert_eq!(peer.snapshot().to_bytes().unwrap(), expected_snap);
        }
    }
}

/// Verifies rank-law preservation across the `u16::MAX` logical-tick rollover boundary
/// (`tick = 65_535 -> 65_536`) with concurrent edits from station 0 and a nonzero station.
#[test]
fn rank_law_holds_across_u16_tick_rollover_with_station_zero() {
    let limits = TextLimits::default();
    let mut s0 = Text::new(DOC, Writer::assume_exclusive(0), limits);
    let mut s1 = Text::new(DOC, Writer::assume_exclusive(1), limits);

    // Cross the u16::MAX rollover in one bulk paste from station 0, then continue on both stations.
    s0.insert(0, &"a".repeat(65_530)).unwrap();
    s0.insert(65_530, "0123456789").unwrap();
    assert_rank_law(s0.snapshot());

    let delta = s0.changes_since(&s1.claim()).unwrap();
    s1.receive(&delta).unwrap();
    assert_rank_law(s1.snapshot());

    // Concurrent edits right past tick 65_540.
    s0.insert(0, "p0").unwrap();
    s1.insert(0, "p1").unwrap();
    s0.delete(10..20).unwrap();
    s1.replace(65_530..65_535, "🦀").unwrap();

    let d01 = s0.changes_since(&s1.claim()).unwrap();
    let d10 = s1.changes_since(&s0.claim()).unwrap();
    s1.receive(&d01).unwrap();
    s0.receive(&d10).unwrap();

    assert_rank_law(s0.snapshot());
    assert_rank_law(s1.snapshot());
    assert_eq!(s0.text(), s1.text());
    let bytes = s0.snapshot().to_bytes().unwrap();
    let restored = Snapshot::from_bytes(&bytes, limits).unwrap();
    assert_rank_law(&restored);
    assert_eq!(restored.to_bytes().unwrap(), bytes);
}
