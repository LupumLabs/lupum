//! Signed-envelope audit (S834 and intake).
//!
//! `proofs/MinervaOrder/MinervaOrder/SignedEnvelope.lean` owns the theorems
//! at arbitrary size: with an inflationary network on a product of chains,
//! fork-freedom from a seed under unit updates is determinacy and so local
//! confluence on the cone; every fork has a reachable disabling peak, hence
//! a negative cross arc; without negative cross arcs every unit action is
//! monotone and every seed reaches its least fixed point on every fair
//! schedule; a negative in-arc forces a positive self-arc at its head; for a
//! declared envelope on active stations, every inflationary realization is
//! fork-free from every seed exactly when no retaining station is inhibited,
//! with one inhibited station as the necessity carrier; without any negative
//! arc the jump family is monotone, and on Boolean heights the jump is the
//! unit raise. This suite is the bounded audit over explicit transition
//! tables and the shipped [`SignedEnvelope`]:
//!
//! * every inflationary network on the Boolean pair, the two-by-one product,
//!   and the Boolean triple, enumerated in full: the envelope of its raw arcs
//!   admits only when no seed forks under unit updates, a monotone envelope
//!   forks under neither discipline, every fork has a disabling peak, and the
//!   fork counts are the report's; every refusal names a negative
//!   cross arc into a retaining head, and the inhibited carrier built on that
//!   pair realizes the envelope and forks;
//! * sampled envelopes over up to six stations: the decision is the mask
//!   law, the refusal is the least offending pair, the union composes the
//!   masks, and monotonicity is the absence of lowering;
//! * the report's carriers: the feedforward race, which forks with one
//!   negative arc on no circuit; the three-station carrier, which forks
//!   with an acyclic antitone subgraph and is not the smallest such fork;
//!   the repaired latch pair, refused yet confluent, so the law is universal
//!   over realizations and not a per-network test; the six-state pair with
//!   one envelope and opposite fork status; and the two-chain network that
//!   converges under unit raises and forks under jumps.
//!
//! Corroboration at carrier size, never proof authority.
//! additionally checks the canonical unit target against the actual transition
//! table, retention against constant top, and leastness against every fixed point.

extern crate alloc;

use super::closure_audit::{State, space};
use super::feedback_audit::{Arc, Net};
use super::spine::reach;
use crate::metis::{Refusal, SignedEnvelope};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;
use proptest::prelude::*;

/// The envelope of a network's raw signed arcs.
fn envelope_of(net: &Net) -> SignedEnvelope {
    let mut envelope = SignedEnvelope::empty(net.stations()).expect("in range");
    for arc in net.arcs() {
        let recorded = if arc.negative {
            envelope.allow_negative(arc.from, arc.to)
        } else {
            envelope.allow_positive(arc.from, arc.to)
        };
        assert!(recorded, "arc in range");
    }
    envelope
}

/// The normal forms reachable from `seed` under `step`.
fn outcomes(net: &Net, seed: &State, step: impl Fn(&State) -> Vec<State>) -> BTreeSet<State> {
    reach([seed.clone()], |x| step(x))
        .into_iter()
        .filter(|x| net.target(x) == x)
        .collect()
}

/// Whether some seed reaches two fixed points under `step`.
fn forks(net: &Net, step: impl Fn(&State) -> Vec<State>) -> bool {
    net.states
        .iter()
        .any(|seed| outcomes(net, seed, &step).len() > 1)
}

/// Discard target overshoot while preserving the exact one-level enablement.
fn unit_target(net: &Net) -> Net {
    Net::new(net.heights.clone(), |x| {
        x.iter()
            .zip(net.target(x))
            .map(|(&current, &target)| {
                if current < target {
                    current + 1
                } else {
                    current
                }
            })
            .collect()
    })
}

/// Independent enablement oracle over all box adjacencies, including disabled tails.
fn cross_enabled(net: &Net) -> bool {
    net.states.iter().all(|x| {
        (0..net.stations()).all(|tail| {
            if x[tail] == net.heights[tail] {
                return true;
            }
            let mut raised = x.clone();
            raised[tail] += 1;
            (0..net.stations()).all(|head| {
                head == tail
                    || x[head] == net.target(x)[head]
                    || raised[head] < net.target(&raised)[head]
            })
        })
    })
}

fn below(left: &State, right: &State) -> bool {
    left.iter().zip(right).all(|(a, b)| a <= b)
}

/// Compare to every fixed point above the seed, not only to reachable endpoints.
fn reaches_least(net: &Net, seed: &State) -> bool {
    let terminal = outcomes(net, seed, |x| net.unitary(x));
    terminal.len() == 1
        && terminal.iter().all(|end| {
            net.fixed_points()
                .iter()
                .filter(|fixed| below(seed, fixed))
                .all(|fixed| below(end, fixed))
        })
}

/// A reachable state with two enabled stations where firing one disables the other
/// (`fork_disabling_peak`), under unit updates.
fn disabling_peak(net: &Net, seed: &State) -> Option<(State, usize, usize)> {
    for x in reach([seed.clone()], |x| net.unitary(x)) {
        let target = net.target(&x);
        let enabled: Vec<usize> = (0..net.stations()).filter(|&i| x[i] < target[i]).collect();
        for &j in &enabled {
            let mut y = x.clone();
            y[j] += 1;
            let after = net.target(&y);
            for &i in &enabled {
                if i != j && after[i] == x[i] {
                    return Some((x.clone(), j, i));
                }
            }
        }
    }
    None
}

/// Every inflationary network on `heights`, one target coordinate at a time.
fn all_inflationary(heights: &[u8]) -> Vec<Net> {
    let states = space(heights);
    let cells: Vec<Vec<u8>> = states
        .iter()
        .flat_map(|x| {
            x.iter()
                .zip(heights)
                .map(|(&v, &h)| (v..=h).collect::<Vec<u8>>())
        })
        .collect();
    let mut nets = Vec::new();
    let mut choice = alloc::vec![0usize; cells.len()];
    loop {
        let flat: Vec<u8> = cells.iter().zip(&choice).map(|(c, &k)| c[k]).collect();
        let index: BTreeMap<State, usize> = states.iter().cloned().zip(0..).collect();
        let table: Vec<State> = flat.chunks(heights.len()).map(<[u8]>::to_vec).collect();
        nets.push(Net {
            heights: heights.to_vec(),
            states: states.clone(),
            index,
            table,
        });
        let mut k = 0;
        loop {
            if k == cells.len() {
                return nets;
            }
            choice[k] += 1;
            if choice[k] < cells[k].len() {
                break;
            }
            choice[k] = 0;
            k += 1;
        }
    }
}

/// The necessity carrier `inhibit`: `head` targets its height while `tail` is unset and
/// holds its value once `tail` has risen; every other station targets its height.
fn inhibit(heights: &[u8], tail: usize, head: usize) -> Net {
    let heights = heights.to_vec();
    let h = heights.clone();
    Net::new(heights, move |x| {
        (0..h.len())
            .map(|k| {
                if k == head {
                    if x[tail] == 0 { h[head] } else { x[head] }
                } else {
                    h[k]
                }
            })
            .collect()
    })
}

fn check_exhaustive(
    heights: &[u8],
    expected_total: usize,
    expected_forks: usize,
    expected_no_cross: usize,
    expected_unit_monotone: usize,
) {
    let nets = all_inflationary(heights);
    assert_eq!(
        nets.len(),
        expected_total,
        "every inflationary target on {heights:?}"
    );
    let mut fork_count = 0;
    let mut no_cross = 0;
    let mut unit_monotone = 0;
    for net in &nets {
        let envelope = envelope_of(net);
        let normalized = unit_target(net);
        let unit_envelope = envelope_of(&normalized);
        let operational = cross_enabled(net);
        unit_monotone += usize::from(operational);
        assert_eq!(operational, unit_envelope.is_monotone());
        assert_eq!(operational, unit_envelope.admits());
        assert_eq!(normalized.table, unit_target(&normalized).table);
        assert_eq!(net.fixed_points(), normalized.fixed_points());
        for head in 0..net.stations() {
            assert_eq!(
                !envelope.positive(head, head),
                net.states
                    .iter()
                    .all(|x| net.target(x)[head] == net.heights[head]),
                "non-retention is exactly constant top"
            );
            assert!(!unit_envelope.negative(head, head));
        }
        let unit_fork = forks(net, |x| net.unitary(x));
        let jump_fork = forks(net, |x| net.direct(x));
        fork_count += usize::from(unit_fork);
        no_cross += usize::from(envelope.inhibited() == 0);
        if envelope.admits() {
            assert!(
                !unit_fork,
                "an admitted envelope never forks under unit updates"
            );
        }
        if envelope.is_monotone() {
            assert!(!jump_fork, "a monotone envelope never forks under jumps");
        }
        for seed in &net.states {
            assert_eq!(net.unitary(seed), normalized.unitary(seed));
            if operational {
                assert!(
                    reaches_least(net, seed),
                    "unit admission establishes leastness"
                );
            }
            if outcomes(net, seed, |x| net.unitary(x)).len() > 1 {
                assert!(
                    disabling_peak(net, seed).is_some(),
                    "every fork has a disabling peak"
                );
            }
        }
        check_refusal_carrier(heights, &envelope);
    }
    assert_eq!(
        fork_count, expected_forks,
        "networks with some fork on {heights:?}"
    );
    assert_eq!(
        no_cross, expected_no_cross,
        "networks without a negative cross arc on {heights:?}"
    );
    assert_eq!(unit_monotone, expected_unit_monotone);
}

fn check_refusal_carrier(heights: &[u8], envelope: &SignedEnvelope) {
    if let Some(Refusal { tail, head }) = envelope.refusal() {
        assert!(
            envelope.negative(tail, head) && tail != head,
            "a negative cross arc"
        );
        assert!(envelope.positive(head, head), "into a retaining head");
        let carrier = inhibit(heights, tail, head);
        let allowed = BTreeSet::from([
            Arc {
                from: tail,
                to: head,
                negative: true,
            },
            Arc {
                from: head,
                to: head,
                negative: false,
            },
        ]);
        assert!(
            carrier.arcs().is_subset(&allowed),
            "the carrier realizes the pair"
        );
        assert!(forks(&carrier, |x| carrier.unitary(x)), "the carrier forks");
    } else {
        assert!(envelope.admits(), "no refusal is admission");
    }
}

/// The report's exhaustive totals, with the shipped decision checked on every network.
#[test]
fn test_every_small_inflationary_network_obeys_the_envelope_law() {
    check_exhaustive(&[1, 1], 16, 3, 9, 9);
    check_exhaustive(&[2, 1], 288, 108, 72, 84);
    check_exhaustive(&[1, 1, 1], 4096, 2718, 216, 216);
}

#[test]
fn test_raw_inhibition_can_leave_unit_enablement_unchanged() {
    let net = Net::new(alloc::vec![2, 1], |x| {
        alloc::vec![if x[0] > 0 || x[1] == 0 { 2 } else { 1 }, 1]
    });
    let raw = envelope_of(&net);
    assert_eq!(raw.refusal(), Some(Refusal { tail: 1, head: 0 }));
    assert_eq!(net.target(&alloc::vec![0, 0])[0], 2);
    assert_eq!(net.target(&alloc::vec![0, 1])[0], 1);
    assert!(cross_enabled(&net));
    assert!(envelope_of(&unit_target(&net)).is_monotone());
    assert!(net.states.iter().all(|seed| reaches_least(&net, seed)));
}

#[test]
fn test_repaired_disabling_needs_a_stronger_certificate() {
    let net = Net::new(alloc::vec![1, 2], |x| {
        alloc::vec![x[0].max(u8::from(x[1] != 1)), (x[1] + 1).min(2)]
    });
    assert!(!cross_enabled(&net));
    assert!(!envelope_of(&unit_target(&net)).admits());
    assert!(net.states.iter().all(|seed| reaches_least(&net, seed)));
}

#[test]
fn test_unique_reachable_endpoint_need_not_be_the_least_fixed_point() {
    let net = Net::new(alloc::vec![1, 1], |x| alloc::vec![x[0].max(1 - x[1]), x[1]]);
    let seed = alloc::vec![0, 0];
    assert!(!forks(&net, |x| net.unitary(x)));
    assert!(!cross_enabled(&net), "the inert tail is still a box input");
    assert!(!reaches_least(&net, &seed));
    assert_eq!(
        outcomes(&net, &seed, |x| net.unitary(x)),
        BTreeSet::from([alloc::vec![1, 0]])
    );
    assert!(net.fixed_points().contains(&alloc::vec![0, 1]));
}

#[test]
fn test_frozen_import_leastness_does_not_survive_linking() {
    for z in 0..=1 {
        let xy = Net::new(alloc::vec![1, 2], |s| {
            alloc::vec![s[0].max(u8::from(s[1] != 1 && z == 0)), 2]
        });
        assert!(xy.states.iter().all(|seed| reaches_least(&xy, seed)));
    }
    for y in 0..=2 {
        let latch = Net::new(alloc::vec![1], |s| alloc::vec![s[0].max(u8::from(y >= 1))]);
        assert!(latch.states.iter().all(|seed| reaches_least(&latch, seed)));
    }
    let linked = Net::new(alloc::vec![1, 2, 1], |s| {
        alloc::vec![
            s[0].max(u8::from(s[1] != 1 && s[2] == 0)),
            2,
            s[2].max(u8::from(s[1] >= 1)),
        ]
    });
    let seed = alloc::vec![0, 0, 0];
    assert_eq!(
        outcomes(&linked, &seed, |s| linked.unitary(s)),
        BTreeSet::from([alloc::vec![0, 2, 1], alloc::vec![1, 2, 1]])
    );
    assert!(!reaches_least(&linked, &seed));
}

#[test]
fn test_unwitnessable_permission_does_not_make_an_envelope_empty() {
    let mut declared = SignedEnvelope::empty(2).expect("two stations");
    assert!(declared.allow_negative(0, 1));
    let top = Net::new(alloc::vec![2, 1], |_| alloc::vec![2, 1]);
    assert!(top.arcs().is_empty(), "constant top realizes this envelope");
    assert!(declared.admits());
    assert!(declared.negative(0, 1));
}

fn arb_envelope(stations: usize) -> impl Strategy<Value = SignedEnvelope> {
    let width = 1u64 << stations;
    (
        proptest::collection::vec(0..width, stations),
        proptest::collection::vec(0..width, stations),
    )
        .prop_map(move |(raises, lowers)| {
            let mut envelope = SignedEnvelope::empty(stations).expect("in range");
            for head in 0..stations {
                for tail in 0..stations {
                    if raises[head] & (1 << tail) != 0 {
                        assert!(envelope.allow_positive(tail, head), "in range");
                    }
                    if lowers[head] & (1 << tail) != 0 {
                        assert!(envelope.allow_negative(tail, head), "in range");
                    }
                }
            }
            envelope
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// The decision is the mask law, the refusal is the least offending pair, and monotonicity
    /// is the absence of lowering.
    #[test]
    fn prop_the_decision_is_the_mask_law(envelope in (1usize..=6).prop_flat_map(arb_envelope)) {
        let n = envelope.stations();
        let inhibited: Vec<usize> = (0..n)
            .filter(|&head| (0..n).any(|tail| tail != head && envelope.negative(tail, head)))
            .collect();
        let retaining: Vec<usize> = (0..n).filter(|&i| envelope.positive(i, i)).collect();
        prop_assert_eq!(envelope.inhibited(), inhibited.iter().map(|&i| 1u64 << i).sum::<u64>());
        prop_assert_eq!(envelope.retaining(), retaining.iter().map(|&i| 1u64 << i).sum::<u64>());
        let offending = inhibited.iter().copied().find(|head| retaining.contains(head));
        prop_assert_eq!(envelope.admits(), offending.is_none());
        let expected = offending.map(|head| Refusal {
            tail: (0..n).find(|&tail| tail != head && envelope.negative(tail, head)).expect("some tail"),
            head,
        });
        prop_assert_eq!(envelope.refusal(), expected);
        let lowering = (0..n).any(|head| (0..n).any(|tail| envelope.negative(tail, head)));
        prop_assert_eq!(envelope.is_monotone(), !lowering);
    }

    /// The union composes the masks: it admits exactly when the joined inhibited set misses
    /// the joined retaining set.
    #[test]
    fn prop_the_union_composes_the_masks(
        (a, b) in (1usize..=6).prop_flat_map(|n| (arb_envelope(n), arb_envelope(n)))
    ) {
        let stations = a.stations();
        let joint = a.union(&b).expect("counts agree");
        prop_assert_eq!(joint.inhibited(), a.inhibited() | b.inhibited());
        prop_assert_eq!(joint.retaining(), a.retaining() | b.retaining());
        prop_assert_eq!(joint.admits(), (a.inhibited() | b.inhibited()) & (a.retaining() | b.retaining()) == 0);
        prop_assert_eq!(joint.is_monotone(), a.is_monotone() && b.is_monotone());
        for head in 0..stations {
            for tail in 0..stations {
                prop_assert_eq!(joint.positive(tail, head), a.positive(tail, head) || b.positive(tail, head));
                prop_assert_eq!(joint.negative(tail, head), a.negative(tail, head) || b.negative(tail, head));
            }
        }
        prop_assert_eq!(a.union(&b), b.union(&a), "the union commutes");
    }
}

/// The feedforward race R (`raceNet_fork`, `raceGlobal_circuits_positive`): one negative arc
/// on no circuit, and a fork.
#[test]
fn test_the_race_forks_with_one_negative_arc_on_no_circuit() {
    let race = Net::new(alloc::vec![1, 1], |x| {
        alloc::vec![1, x[1].max(u8::from(x[0] == 0))]
    });
    let seed: State = alloc::vec![0, 0];
    assert_eq!(
        outcomes(&race, &seed, |x| race.unitary(x)),
        [[1, 0], [1, 1]].iter().map(|r| r.to_vec()).collect(),
        "two fixed points from the empty state"
    );
    let arcs = race.arcs();
    assert_eq!(
        arcs,
        BTreeSet::from([
            Arc {
                from: 0,
                to: 1,
                negative: true
            },
            Arc {
                from: 1,
                to: 1,
                negative: false
            },
        ]),
        "exactly the negative cross arc and the positive self-arc"
    );
    assert!(
        arcs.iter().all(|a| a.to != 0),
        "no arc enters the tail of the negative arc: it lies on no circuit"
    );
    let envelope = envelope_of(&race);
    assert_eq!(envelope.refusal(), Some(Refusal { tail: 0, head: 1 }));
    assert_eq!(
        disabling_peak(&race, &seed),
        Some((seed, 0, 1)),
        "firing 0 disables 1"
    );
}

/// The three-station carrier T with an acyclic antitone subgraph forks, and is not the
/// smallest such fork: R has two stations and one negative arc.
#[test]
fn test_the_acyclic_antitone_carrier_is_not_minimal() {
    let t = Net::new(alloc::vec![1, 1, 1], |x| {
        alloc::vec![x[0].max(1 - x[2]), x[1].max(1 - x[0]), x[2].max(x[1])]
    });
    let seed: State = alloc::vec![0, 0, 0];
    assert_eq!(
        outcomes(&t, &seed, |x| t.unitary(x)).len(),
        3,
        "three outcomes"
    );
    let negative: BTreeSet<(usize, usize)> = t
        .arcs()
        .iter()
        .filter(|a| a.negative)
        .map(|a| (a.from, a.to))
        .collect();
    assert_eq!(
        negative,
        BTreeSet::from([(2, 0), (0, 1)]),
        "an acyclic antitone subgraph"
    );
    assert!(
        !envelope_of(&t).admits(),
        "refused on 2 -> 0 into the retaining 0"
    );
    let forking_pairs = all_inflationary(&[1, 1])
        .into_iter()
        .filter(|net| forks(net, |x| net.unitary(x)))
        .count();
    assert_eq!(
        forking_pairs, 3,
        "two renamings of the race and the latch pair"
    );
}

/// The repaired latch pair B: refused, yet every seed converges. The law is universal over
/// the envelope's realizations, not a test of one network.
#[test]
fn test_a_refused_envelope_can_still_converge() {
    let b = Net::new(alloc::vec![1, 1, 1], |x| {
        alloc::vec![
            x[0].max(1 - x[1]).max(x[2]),
            x[1].max(1 - x[0]).max(x[2]),
            1,
        ]
    });
    assert!(!envelope_of(&b).admits(), "the latches are declared");
    assert!(!forks(&b, |x| b.unitary(x)), "station 2 repairs every peak");
    let seed: State = alloc::vec![0, 0, 0];
    assert!(
        disabling_peak(&b, &seed).is_some(),
        "a peak occurs and is repaired"
    );
}

/// N and N': one envelope, opposite fork status. The envelope decides realizations as a
/// class, never a concrete network.
#[test]
fn test_one_envelope_carries_both_fork_statuses() {
    let n = Net::new(alloc::vec![2, 1], |x| {
        alloc::vec![
            x[0] + u8::from(x[0] == 1 && x[1] == 0),
            x[1].max(u8::from(x[0] == 0))
        ]
    });
    let n_prime = Net::new(alloc::vec![2, 1], |x| {
        alloc::vec![
            x[0] + u8::from(x[0] == 1 && x[1] == 0),
            x[1].max(u8::from(x[0] < 2))
        ]
    });
    assert_eq!(envelope_of(&n), envelope_of(&n_prime), "one envelope");
    assert_eq!(
        n.fixed_points(),
        n_prime.fixed_points(),
        "one fixed-point set"
    );
    assert!(!forks(&n, |x| n.unitary(x)), "N never forks");
    assert!(
        forks(&n_prime, |x| n_prime.unitary(x)),
        "N' forks from (1, 0)"
    );
    assert!(
        !envelope_of(&n).admits(),
        "the envelope is refused for both"
    );
}

/// The jump carrier J (`jumpNet_unit_forkFree`, `jumpNet_jump_not_determinate`): no
/// negative cross arc, so unit updates converge; one negative self-arc, so jumps fork.
#[test]
fn test_the_jump_carrier_separates_the_two_disciplines() {
    let j = Net::new(alloc::vec![2, 1], |x| {
        alloc::vec![if x[0] == 0 { 1 + x[1] } else { x[0] }, 1]
    });
    let envelope = envelope_of(&j);
    assert!(envelope.admits(), "no negative cross arc");
    assert!(!envelope.is_monotone(), "a negative self-arc at station 0");
    assert!(envelope.negative(0, 0) && envelope.positive(1, 0) && envelope.positive(0, 0));
    assert!(!forks(&j, |x| j.unitary(x)), "unit raises converge");
    let seed: State = alloc::vec![0, 0];
    assert_eq!(
        outcomes(&j, &seed, |x| j.direct(x)),
        [[1, 1], [2, 1]].iter().map(|r| r.to_vec()).collect(),
        "jumps fork from the empty state"
    );
}
