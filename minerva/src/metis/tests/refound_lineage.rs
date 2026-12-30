//! The refound lineage algebra.
//!
//! `RefoundLineage.lean` carries the kernel theorems over the per-station
//! model; this suite pins the shipped structural composition and `crossing` against
//! the same laws on real folds: the composite resolves exactly as the
//! chain, the closed form spells the composite ceilings, an unmapped input at
//! either boundary is terminal, composition is associative, the
//! composite rides the frozen version-1 wire frame, and maps that do
//! not abut refuse rather than guess.

extern crate alloc;

use alloc::string::ToString;
use alloc::vec::Vec;

use proptest::prelude::*;

use crate::kairos::{Clock, TickCounter};
use crate::metis::{
    Anchor, Crossing, Dot, DotSet, Dotted, Locus, Metatheses, RefoundMap,
    RefoundStructuralComposeError, Rhapsody,
};

type Seq = Dotted<Rhapsody>;

/// A dot literal, for the pins that spell an identity by hand.
fn d(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("a test literal names a real dot")
}

fn clock(station: u32) -> Clock<TickCounter> {
    Clock::with_default_config(TickCounter::new(), station).unwrap()
}

/// A one-element rhapsody delta: `dot` woven at `locus`, a covered pair.
fn woven(dot: Dot, locus: Locus) -> Seq {
    let mut rhapsody = Rhapsody::new();
    assert!(rhapsody.weave(dot, locus));
    Dotted::from_store(rhapsody)
}

fn insert(replica: &mut Seq, clk: &Clock<TickCounter>, station: u32, anchor: Anchor) -> Dot {
    let dot = replica.next_dot(station);
    let locus = Locus {
        anchor,
        rank: clk.now(0u16),
    };
    *replica = replica.merge(&woven(dot, locus));
    dot
}

fn delete(replica: &mut Seq, dot: Dot) {
    let mut ctx = DotSet::new();
    assert!(ctx.insert(dot));
    *replica = replica.merge(&Dotted::from_context(ctx));
}

/// One editing seed: a weave anchored at a live slot, or a deletion.
#[derive(Clone, Copy, Debug)]
enum Seed {
    Weave { station: u8, anchor: u8, side: bool },
    Delete { target: u8 },
}

fn seed_strategy() -> impl Strategy<Value = Seed> {
    prop_oneof![
        (any::<u8>(), any::<u8>(), any::<bool>()).prop_map(|(station, anchor, side)| Seed::Weave {
            station,
            anchor,
            side
        }),
        any::<u8>().prop_map(|target| Seed::Delete { target }),
    ]
}

/// Applies seeds to a replica whose woven dots are `dots` (anchors are
/// chosen among them, so the stratum stays sealed).
fn apply(replica: &mut Seq, dots: &mut Vec<Dot>, seeds: &[Seed]) {
    let clocks = [clock(1), clock(2), clock(3)];
    for seed in seeds {
        match *seed {
            Seed::Weave {
                station,
                anchor,
                side,
            } => {
                let station = u32::from(station % 3) + 1;
                let slot = usize::from(anchor) % (dots.len() + 1);
                let anchor = if slot == dots.len() {
                    Anchor::Origin
                } else if side {
                    Anchor::Before(dots[slot].into())
                } else {
                    Anchor::After(dots[slot].into())
                };
                let clk = &clocks[station as usize - 1];
                dots.push(insert(replica, clk, station, anchor));
            }
            Seed::Delete { target } => {
                if dots.is_empty() {
                    continue;
                }
                delete(replica, dots[usize::from(target) % dots.len()]);
            }
        }
    }
}

/// One coordinated boundary: fold the store, reopen on the new epoch's
/// pair, and re-key the tracked dots through the retired map.
fn boundary(replica: &Seq, dots: &mut Vec<Dot>) -> (Seq, RefoundMap) {
    let refounded = replica.store().refound(&Metatheses::new()).expect("sealed");
    let (store, map) = refounded.into_parts();
    *dots = dots.iter().filter_map(|&dot| map.translate(dot)).collect();
    (Dotted::from_store(store), map)
}

/// The probe set for one map lineage: every counter of every ceiling
/// station up to a band above the ceiling, so all three branches of the
/// first map are exercised.
fn probes(first: &RefoundMap) -> Vec<Dot> {
    let mut out = Vec::new();
    for station in 1..=3u32 {
        let ceiling = first.ceiling_of(station);
        for counter in 1..=(ceiling + 4) {
            out.push(d(station, counter));
        }
    }
    out
}

/// A hand-spelled version-1 frame: one row per `(station, ceiling, old
/// indices)` triple, entry position naming the new index.
fn frame(rows: &[(u32, u64, &[u64])]) -> Vec<u8> {
    let mut out = alloc::vec![0x01u8];
    out.extend_from_slice(&(rows.len() as u64).to_be_bytes());
    for &(station, ceiling, olds) in rows {
        out.extend_from_slice(&station.to_be_bytes());
        out.extend_from_slice(&ceiling.to_be_bytes());
        out.extend_from_slice(&(olds.len() as u64).to_be_bytes());
        for &old in olds {
            out.extend_from_slice(&old.to_be_bytes());
        }
    }
    out
}

#[test]
fn test_crossing_names_the_three_observable_branches() {
    let mut replica: Seq = Dotted::new();
    let clk = clock(1);
    let a = insert(&mut replica, &clk, 1, Anchor::Origin);
    let b = insert(&mut replica, &clk, 1, Anchor::After(a.into()));
    delete(&mut replica, b);

    let refounded = replica.store().refound(&Metatheses::new()).expect("sealed");
    let map = refounded.map();

    // Live at the cut: the compacted image.
    assert_eq!(map.crossing(a), Crossing::Survivor(d(1, 1)));
    // No image at the cut. The map does not claim why it is absent.
    assert_eq!(map.crossing(b), Crossing::Unmapped);
    // Above the ceiling: the affine image (live 1, ceiling 2).
    assert_eq!(map.crossing(d(1, 3)), Crossing::WindowBorn(d(1, 2)));
    // `translate` is `crossing` with the success arms merged.
    for probe in probes(map) {
        assert_eq!(map.translate(probe), map.crossing(probe).image());
    }
}

#[test]
fn test_crossing_does_not_infer_sweep_from_a_sparse_gap() {
    // The cut-bound row has images for old counters 1 and 2, while 3 and 4
    // are unwitnessed gaps below the ceiling. The frame carries no fact
    // distinguishing either gap from a swept tombstone.
    let map =
        RefoundMap::from_bytes(&frame(&[(1, 4, &[1, 2])])).expect("a canonical sparse row decodes");

    assert_eq!(map.crossing(d(1, 3)), Crossing::Unmapped);
    assert_eq!(map.crossing(d(1, 4)), Crossing::Unmapped);
    assert_eq!(map.crossing(d(1, 5)), Crossing::WindowBorn(d(1, 3)));
}

#[test]
fn test_structural_composition_agrees_with_the_chain_on_a_pinned_lineage() {
    // Generation zero: [a, b, c] across two stations; b dies at the cut.
    let mut replica: Seq = Dotted::new();
    let clocks = [clock(1), clock(2)];
    let a = insert(&mut replica, &clocks[0], 1, Anchor::Origin);
    let b = insert(&mut replica, &clocks[0], 1, Anchor::After(a.into()));
    let c = insert(&mut replica, &clocks[1], 2, Anchor::After(b.into()));
    delete(&mut replica, b);

    let mut dots = alloc::vec![a, c];
    let (mut replica, first) = boundary(&replica, &mut dots);

    // Generation one: one window birth, then a's image dies at the cut.
    let d_new = insert(&mut replica, &clocks[0], 1, Anchor::Origin);
    let _ = d_new;
    delete(&mut replica, dots[0]);
    let mut surviving = alloc::vec![dots[1]];
    let (_, second) = boundary(&replica, &mut surviving);

    let composite = first
        .compose_structural(&second)
        .expect("consecutive boundaries structurally abut");

    // The chain law, at every probe (comp_translate).
    for probe in probes(&first) {
        assert_eq!(
            composite.translate(probe),
            first.translate(probe).and_then(|mid| second.translate(mid)),
            "chain law at {probe:?}"
        );
    }

    // The closed form: c' = c1 + (c2 - l1), l' = l2, per station.
    for station in 1..=3u32 {
        assert_eq!(
            composite.ceiling_of(station),
            first.ceiling_of(station) + (second.ceiling_of(station) - first.live_of(station)),
            "ceiling closed form at station {station}"
        );
        assert_eq!(composite.live_of(station), second.live_of(station));
    }

    // The terminal missing images: b at the first boundary, a at the second.
    assert_eq!(composite.crossing(b), Crossing::Unmapped);
    assert_eq!(composite.crossing(a), Crossing::Unmapped);
    // c survives both boundaries.
    assert!(matches!(composite.crossing(c), Crossing::Survivor(_)));
}

#[test]
fn test_the_composite_rides_the_frozen_wire_frame() {
    let mut replica: Seq = Dotted::new();
    let clk = clock(1);
    let a = insert(&mut replica, &clk, 1, Anchor::Origin);
    let b = insert(&mut replica, &clk, 2, Anchor::After(a.into()));
    delete(&mut replica, a);

    let mut dots = alloc::vec![b];
    let (mut replica, first) = boundary(&replica, &mut dots);
    let _ = insert(&mut replica, &clk, 3, Anchor::Origin);
    let mut surviving = dots.clone();
    let (_, second) = boundary(&replica, &mut surviving);

    let composite = first
        .compose_structural(&second)
        .expect("consecutive boundaries structurally abut");

    // Closure is a wire fact: the composite encodes in the version-1
    // frame and decodes back to itself, byte for byte.
    let bytes = composite.to_bytes();
    let decoded = RefoundMap::from_bytes(&bytes).expect("the composite is canonical-form lawful");
    assert_eq!(decoded, composite);
    assert_eq!(decoded.to_bytes(), bytes);
}

#[test]
fn test_structural_composition_is_associative_on_a_three_boundary_lineage() {
    let mut replica: Seq = Dotted::new();
    let clocks = [clock(1), clock(2), clock(3)];
    let a = insert(&mut replica, &clocks[0], 1, Anchor::Origin);
    let b = insert(&mut replica, &clocks[1], 2, Anchor::After(a.into()));
    let c = insert(&mut replica, &clocks[2], 3, Anchor::Before(b.into()));
    delete(&mut replica, a);

    let mut dots = alloc::vec![b, c];
    let (mut replica, first) = boundary(&replica, &mut dots);
    let e = insert(&mut replica, &clocks[0], 1, Anchor::Origin);
    delete(&mut replica, dots[0]);
    dots.push(e);
    let (mut replica, second) = boundary(&replica, &mut dots);
    let _ = insert(&mut replica, &clocks[1], 2, Anchor::Origin);
    delete(&mut replica, dots[0]);
    let (_, third) = boundary(&replica, &mut dots);

    let left = first
        .compose_structural(&second)
        .expect("abuts")
        .compose_structural(&third)
        .expect("abuts");
    let right = first
        .compose_structural(&second.compose_structural(&third).expect("abuts"))
        .expect("abuts");

    // On the nose (comp_assoc), and therefore byte-identical.
    assert_eq!(left, right);
    assert_eq!(left.to_bytes(), right.to_bytes());
}

#[test]
fn test_structural_composition_refuses_maps_that_do_not_abut() {
    // Station one holds three survivors; the pretended successor's cut
    // reaches only counter two, so it cannot have woven them all.
    let first =
        RefoundMap::from_bytes(&frame(&[(1, 5, &[1, 3, 5])])).expect("a canonical frame decodes");
    let second =
        RefoundMap::from_bytes(&frame(&[(1, 2, &[2])])).expect("a canonical frame decodes");

    let error = first
        .compose_structural(&second)
        .expect_err("the maps do not abut");
    assert_eq!(
        error,
        RefoundStructuralComposeError::UncoveredSurvivors {
            station: 1,
            live: 3,
            ceiling: 2,
        }
    );
    assert_eq!(
        error.to_string(),
        "refound maps do not abut at station 1: 3 earlier survivors exceed later ceiling 2"
    );

    // The other order abuts (one survivor, ceiling five covers it). The
    // structural relation is directional, not symmetric.
    assert!(second.compose_structural(&first).is_ok());
}

#[test]
fn test_structural_composition_does_not_establish_lineage_authority() {
    // Treat these independently decoded frames as maps supplied by unrelated
    // documents. No identity field reaches the structural operation, so their
    // numerical compatibility is sufficient for composition and proves
    // nothing about who may use the result.
    let document_a = RefoundMap::from_bytes(&frame(&[(1, 4, &[1, 4])])).expect("canonical map A");
    let document_b = RefoundMap::from_bytes(&frame(&[(1, 2, &[2])])).expect("canonical map B");

    let composite = document_a
        .compose_structural(&document_b)
        .expect("unrelated maps can structurally abut");

    for counter in 1..=6 {
        let old = d(1, counter);
        assert_eq!(
            composite.translate(old),
            document_a
                .translate(old)
                .and_then(|mid| document_b.translate(mid))
        );
    }
}

#[test]
fn test_structural_composition_refuses_a_minted_ceiling_overflow() {
    let clk = clock(1);
    let old = d(1, u64::MAX);
    let replica = woven(
        old,
        Locus {
            anchor: Anchor::Origin,
            rank: clk.now(0u16),
        },
    );

    let mut dots = alloc::vec![old];
    let (mut replica, first) = boundary(&replica, &mut dots);
    assert_eq!(first.ceiling_of(1), u64::MAX);
    assert_eq!(first.live_of(1), 1);

    let born = insert(&mut replica, &clk, 1, Anchor::Origin);
    assert_eq!(born, d(1, 2));
    dots.push(born);
    let (_, second) = boundary(&replica, &mut dots);
    assert_eq!(second.ceiling_of(1), 2);
    assert_eq!(second.live_of(1), 2);

    assert_eq!(
        first.compose_structural(&second),
        Err(RefoundStructuralComposeError::CeilingOverflow { station: 1 })
    );
}

proptest! {
    /// The fundamental theorem on arbitrary two-boundary lineages: the
    /// composite resolves exactly as the chain at every probe, and the
    /// closed form spells its ceilings (`comp_translate`, `comp_lawful`).
    #[test]
    fn prop_structural_composition_agrees_with_the_chain(
        first_seeds in proptest::collection::vec(seed_strategy(), 0..12),
        second_seeds in proptest::collection::vec(seed_strategy(), 0..12),
    ) {
        let mut replica: Seq = Dotted::new();
        let mut dots: Vec<Dot> = Vec::new();
        apply(&mut replica, &mut dots, &first_seeds);
        let (mut replica, first) = boundary(&replica, &mut dots);
        apply(&mut replica, &mut dots, &second_seeds);
        let (_, second) = boundary(&replica, &mut dots);

        let composite = first
            .compose_structural(&second)
            .expect("consecutive boundaries structurally abut");

        for probe in probes(&first) {
            prop_assert_eq!(
                composite.translate(probe),
                first.translate(probe).and_then(|mid| second.translate(mid)),
                "chain law at {:?}", probe
            );
        }
        for station in 1..=3u32 {
            prop_assert_eq!(
                composite.ceiling_of(station),
                first.ceiling_of(station)
                    + (second.ceiling_of(station) - first.live_of(station))
            );
            prop_assert_eq!(composite.live_of(station), second.live_of(station));
        }

        // Wire closure holds on every composite.
        let bytes = composite.to_bytes();
        let decoded = RefoundMap::from_bytes(&bytes).expect("canonical");
        prop_assert_eq!(decoded, composite);
    }
}
