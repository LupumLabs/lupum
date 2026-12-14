//! The canonical-residual boundary (S428, ruling R-134).
//!
//! A residual quotient is canonical only after a caller fixes an observation
//! signature and a deterministic, applicability-preserving action on evidence.
//! This finite model pins the resulting theorem and the assumptions it cannot
//! supply: the residual relation is the coarsest observation-preserving right
//! congruence; right-congruence stability is exactly preimage completeness of
//! the partition domain; and neither evidence descent nor epistemic truth
//! follows from ordinary observational equality.

extern crate alloc;

use alloc::vec;
use proptest::prelude::*;

/// A finite deterministic evidence action. Every action is total; a partial
/// action is represented by a distinguished state with its own observation.
struct EvidenceSystem<const STATES: usize, const ACTIONS: usize> {
    observation: [u8; STATES],
    transition: [[usize; STATES]; ACTIONS],
}

impl<const STATES: usize, const ACTIONS: usize> EvidenceSystem<STATES, ACTIONS> {
    /// Equality under every finite continuation, computed as the greatest
    /// observation-preserving relation stable under every primitive action.
    fn residual_equivalence(&self) -> [[bool; STATES]; STATES] {
        let mut equivalent = core::array::from_fn(|left| {
            core::array::from_fn(|right| self.observation[left] == self.observation[right])
        });

        loop {
            let mut changed = false;
            for left in 0..STATES {
                for right in 0..STATES {
                    if equivalent[left][right]
                        && self
                            .transition
                            .iter()
                            .any(|action| !equivalent[action[left]][action[right]])
                    {
                        equivalent[left][right] = false;
                        changed = true;
                    }
                }
            }
            if !changed {
                return equivalent;
            }
        }
    }

    /// Whether some finite continuation separates the observations. Product
    /// reachability is the independent all-context reading of the refinement.
    fn distinguished_by_context(&self, left: usize, right: usize) -> bool {
        let mut seen = [[false; STATES]; STATES];
        let mut pending = vec![(left, right)];
        while let Some((left, right)) = pending.pop() {
            if seen[left][right] {
                continue;
            }
            seen[left][right] = true;
            if self.observation[left] != self.observation[right] {
                return true;
            }
            pending.extend(
                self.transition
                    .iter()
                    .map(|action| (action[left], action[right])),
            );
        }
        false
    }
}

fn relation_from_labels<const N: usize>(labels: &[u8; N]) -> [[bool; N]; N] {
    core::array::from_fn(|left| core::array::from_fn(|right| labels[left] == labels[right]))
}

fn refines<const N: usize>(finer: &[[bool; N]; N], coarser: &[[bool; N]; N]) -> bool {
    (0..N).all(|left| (0..N).all(|right| !finer[left][right] || coarser[left][right]))
}

fn respects_observation<const N: usize>(relation: &[[bool; N]; N], observation: &[u8; N]) -> bool {
    (0..N).all(|left| {
        (0..N).all(|right| !relation[left][right] || observation[left] == observation[right])
    })
}

fn stable_under<const N: usize>(relation: &[[bool; N]; N], action: &[usize; N]) -> bool {
    (0..N).all(|left| {
        (0..N).all(|right| !relation[left][right] || relation[action[left]][action[right]])
    })
}

fn verify_universal_quotient(system: &EvidenceSystem<4, 2>) -> [[bool; 4]; 4] {
    let residual = system.residual_equivalence();
    let canonical = core::array::from_fn::<_, 4, _>(|state| {
        (0..4)
            .find(|&representative| residual[state][representative])
            .unwrap()
    });

    assert!(respects_observation(&residual, &system.observation));
    assert!(
        system
            .transition
            .iter()
            .all(|action| stable_under(&residual, action))
    );
    for (left, row) in residual.iter().enumerate() {
        for (right, &equivalent) in row.iter().enumerate() {
            assert_eq!(equivalent, !system.distinguished_by_context(left, right));
        }
    }

    for encoded in 0u16..256 {
        let labels = core::array::from_fn(|state| ((encoded >> (2 * state)) & 0b11) as u8);
        let class_count = 1 + usize::from(*labels.iter().max().unwrap());
        if !(0..class_count).all(|class| labels.iter().any(|&label| usize::from(label) == class)) {
            continue;
        }
        let candidate = relation_from_labels(&labels);
        if respects_observation(&candidate, &system.observation)
            && system
                .transition
                .iter()
                .all(|action| stable_under(&candidate, action))
        {
            assert!(
                refines(&candidate, &residual),
                "an exact quotient merged a residual distinction: {labels:?}"
            );

            let mut factor = [None; 4];
            for state in 0..4 {
                let candidate_class = usize::from(labels[state]);
                match factor[candidate_class] {
                    Some(class) => assert_eq!(class, canonical[state]),
                    None => factor[candidate_class] = Some(canonical[state]),
                }
            }

            for state in 0..4 {
                assert_eq!(factor[usize::from(labels[state])], Some(canonical[state]));
                assert_eq!(
                    system.observation[canonical[state]],
                    system.observation[state]
                );
            }
            for action in &system.transition {
                for state in 0..4 {
                    let candidate_destination = usize::from(labels[action[state]]);
                    let canonical_destination = canonical[action[canonical[state]]];
                    assert_eq!(factor[candidate_destination], Some(canonical_destination));
                }
            }

            for encoded_factor in 0u16..(1 << (2 * class_count)) {
                let alternative = core::array::from_fn::<_, 4, _>(|class| {
                    usize::from((encoded_factor >> (2 * class)) & 0b11)
                });
                if (0..4).all(|state| alternative[usize::from(labels[state])] == canonical[state]) {
                    for class in 0..class_count {
                        assert_eq!(Some(alternative[class]), factor[class]);
                    }
                }
            }
        }
    }
    residual
}

/// A fixed nontrivial quotient keeps the universal-property regression
/// inspectable: states zero and one are distinct evidence with one residual.
#[test]
fn test_residual_equivalence_is_the_coarsest_exact_deterministic_interface() {
    let system = EvidenceSystem {
        observation: [0, 0, 0, 1],
        transition: [[2, 2, 3, 3], [0, 1, 2, 3]],
    };
    let residual = verify_universal_quotient(&system);

    assert!(residual[0][1]);
    assert!(!residual[0][2]);
}

fn saturated<const N: usize>(set: u8, relation: &[[bool; N]; N]) -> bool {
    (0..N).all(|left| {
        (0..N).all(|right| {
            !relation[left][right] || ((set & (1 << left) != 0) == (set & (1 << right) != 0))
        })
    })
}

fn preimage<const N: usize>(set: u8, action: &[usize; N]) -> u8 {
    action
        .iter()
        .enumerate()
        .fold(0, |bits, (state, &successor)| {
            bits | (u8::from(set & (1 << successor) != 0) << state)
        })
}

fn image<const N: usize>(set: u8, action: &[usize; N]) -> u8 {
    action
        .iter()
        .enumerate()
        .filter(|&(state, _)| set & (1 << state) != 0)
        .fold(0, |bits, (_, &successor)| bits | (1 << successor))
}

proptest! {
    /// Universal minimality is independent of the chosen observations and
    /// deterministic actions. Quotient maps are exhaustive for every sample.
    #[test]
    fn prop_residual_is_the_universal_deterministic_quotient(
        observation in prop::array::uniform4(0u8..4),
        first in prop::array::uniform4(0usize..4),
        second in prop::array::uniform4(0usize..4),
    ) {
        let _ = verify_universal_quotient(&EvidenceSystem {
            observation,
            transition: [first, second],
        });
    }

    /// A partition is stable under a deterministic action exactly when its
    /// block-union predicates are closed under preimage. Direct image is not
    /// the transformer characterized here.
    #[test]
    fn prop_right_congruence_is_preimage_completeness(
        labels in prop::array::uniform4(0u8..4),
        action in prop::array::uniform4(0usize..4),
    ) {
        let relation = relation_from_labels(&labels);
        let stable = stable_under(&relation, &action);
        let preimage_complete = (0u8..16)
            .filter(|&set| saturated(set, &relation))
            .all(|set| saturated(preimage(set, &action), &relation));

        prop_assert_eq!(stable, preimage_complete);
    }
}

/// Direct images have the wrong variance. This action respects the two-block
/// partition, so every block union has a saturated preimage, but the image of
/// the first block selects only half of the second block.
#[test]
fn test_direct_image_closure_does_not_characterize_right_congruence() {
    let relation = relation_from_labels(&[0, 0, 1, 1]);
    let action = [2usize, 2, 2, 3];
    let first_block = 0b0011;

    assert!(stable_under(&relation, &action));
    assert!(
        (0u8..16)
            .filter(|&set| saturated(set, &relation))
            .all(|set| saturated(preimage(set, &action), &relation))
    );
    assert_eq!(image(first_block, &action), 0b0100);
    assert!(!saturated(image(first_block, &action), &relation));
}

/// Equal evidence does not by itself induce a deterministic evidence action.
/// Here one action sends two points in the same evidence fiber to different
/// evidence values. Splitting that fiber restores descent; minimization may
/// begin only after this boundary is established.
#[test]
fn test_concrete_continuations_need_not_descend_to_evidence() {
    let evidence = [0u8, 0, 1, 2];
    let concrete_successor = [2usize, 3, 2, 3];
    let descends = |evidence: &[u8; 4]| {
        (0..4).all(|left| {
            (0..4).all(|right| {
                evidence[left] != evidence[right]
                    || evidence[concrete_successor[left]] == evidence[concrete_successor[right]]
            })
        })
    };

    assert!(!descends(&evidence));
    assert!(descends(&[0, 3, 1, 2]));
}

/// Applicability is observable state. Totalizing a partial action with a
/// distinguished refusal state prevents a quotient from merging an enabled
/// point with a disabled one even when their current decision labels agree.
#[test]
fn test_partial_applicability_is_part_of_the_residual_observation() {
    const REFUSED: usize = 2;
    let system = EvidenceSystem {
        observation: [0, 0, 1],
        transition: [[1, REFUSED, REFUSED]],
    };
    let residual = system.residual_equivalence();

    assert_eq!(system.observation[0], system.observation[1]);
    assert!(!residual[0][1]);
}

/// Pointwise truth is weaker than knowledge over an evidence fiber. Two true
/// points can differ because one fiber also contains a counterexample. The
/// residual observation must carry the declared epistemic decision, not raw
/// truth at the actual point.
#[test]
fn test_equal_pointwise_truth_does_not_imply_equal_knowledge() {
    let predicate = [true, true, false];
    let evidence = [0u8, 1, 1];
    let knows = |point: usize| {
        (0..3).all(|possible| evidence[possible] != evidence[point] || predicate[possible])
    };

    assert!(predicate[0] && predicate[1]);
    assert!(knows(0));
    assert!(!knows(1));
}
