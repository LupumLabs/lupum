//! The observer-lifting boundary (S429, ruling R-135).
//!
//! Stable refinement, observer realization, and behavioral minimization solve
//! different problems. This finite model pins their separation before any
//! production carrier or capability is chosen.

use proptest::prelude::*;

struct PartialSystem<const STATES: usize, const ACTIONS: usize> {
    evidence: [u8; STATES],
    transition: [[Option<usize>; STATES]; ACTIONS],
}

impl<const STATES: usize, const ACTIONS: usize> PartialSystem<STATES, ACTIONS> {
    /// The greatest continuation-stable equivalence contained in the evidence
    /// kernel. Applicability is part of the transition signature.
    fn stable_refinement(&self) -> [[bool; STATES]; STATES] {
        let mut equivalent = core::array::from_fn(|left| {
            core::array::from_fn(|right| self.evidence[left] == self.evidence[right])
        });

        loop {
            let refined = core::array::from_fn(|left| {
                core::array::from_fn(|right| {
                    equivalent[left][right]
                        && self.transition.iter().all(|action| {
                            match (action[left], action[right]) {
                                (None, None) => true,
                                (Some(left), Some(right)) => equivalent[left][right],
                                (None | Some(_), None | Some(_)) => false,
                            }
                        })
                })
            });
            if refined == equivalent {
                return equivalent;
            }
            equivalent = refined;
        }
    }
}

fn relation_from_labels<const N: usize>(labels: &[u8; N]) -> [[bool; N]; N] {
    core::array::from_fn(|left| core::array::from_fn(|right| labels[left] == labels[right]))
}

fn refines<const N: usize>(finer: &[[bool; N]; N], coarser: &[[bool; N]; N]) -> bool {
    (0..N).all(|left| (0..N).all(|right| !finer[left][right] || coarser[left][right]))
}

fn is_stable<const N: usize, const A: usize>(
    relation: &[[bool; N]; N],
    system: &PartialSystem<N, A>,
) -> bool {
    (0..N).all(|left| {
        (0..N).all(|right| {
            !relation[left][right]
                || (system.evidence[left] == system.evidence[right]
                    && system
                        .transition
                        .iter()
                        .all(|action| match (action[left], action[right]) {
                            (None, None) => true,
                            (Some(left), Some(right)) => relation[left][right],
                            (None | Some(_), None | Some(_)) => false,
                        }))
        })
    })
}

fn factors_through<const N: usize>(history: &[u8; N], state: &[u8; N]) -> bool {
    (0..N).all(|left| {
        (0..N).all(|right| history[left] != history[right] || state[left] == state[right])
    })
}

proptest! {
    /// Every stable refinement of the evidence fibers retains at least the
    /// distinctions made by the all-continuation refinement.
    #[test]
    fn prop_stable_refinement_is_greatest(
        evidence in prop::array::uniform4(0u8..4),
        first in prop::array::uniform4(prop::option::of(0usize..4)),
        second in prop::array::uniform4(prop::option::of(0usize..4)),
    ) {
        let system = PartialSystem {
            evidence,
            transition: [first, second],
        };
        let canonical = system.stable_refinement();

        prop_assert!(is_stable(&canonical, &system));
        for encoded in 0u16..256 {
            let labels = core::array::from_fn(|point| ((encoded >> (2 * point)) & 0b11) as u8);
            let candidate = relation_from_labels(&labels);
            if is_stable(&candidate, &system) {
                prop_assert!(refines(&candidate, &canonical));
            }
        }
    }

    /// A semantic state is determined by observation history exactly when the
    /// history kernel refines the semantic-state kernel.
    #[test]
    fn prop_history_factorization_is_kernel_refinement(
        history in prop::array::uniform4(0u8..4),
        state in prop::array::uniform4(0u8..4),
    ) {
        let history_kernel = relation_from_labels(&history);
        let state_kernel = relation_from_labels(&state);

        prop_assert_eq!(
            factors_through(&history, &state),
            refines(&history_kernel, &state_kernel),
        );
    }
}

/// Semantic stability can require a distinction that no current observation
/// history reveals. Such a quotient is a specification, not an observer.
#[test]
fn test_stable_refinement_need_not_be_history_realizable() {
    let system = PartialSystem {
        evidence: [0, 0, 1, 2],
        transition: [[Some(2), Some(3), Some(2), Some(3)]],
    };
    let history = [0, 0, 1, 2];
    let stable = system.stable_refinement();
    let stable_state = core::array::from_fn(|point| {
        u8::try_from(
            stable[point]
                .iter()
                .position(|&equivalent| equivalent)
                .unwrap(),
        )
        .unwrap()
    });

    assert!(!stable[0][1]);
    assert!(!factors_through(&history, &stable_state));
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Belief(u8);

impl Belief {
    fn predict(self, transition: &[Option<usize>; 4]) -> Self {
        let successors = transition
            .iter()
            .enumerate()
            .filter(|&(point, _)| self.0 & (1 << point) != 0)
            .filter_map(|(_, successor)| *successor)
            .fold(0, |bits, successor| bits | (1 << successor));
        Self(successors)
    }

    fn observe(self, observation: [u8; 4], visible: u8) -> Self {
        let retained = observation
            .iter()
            .enumerate()
            .filter(|&(point, &value)| value == visible && self.0 & (1 << point) != 0)
            .fold(0, |bits, (point, _)| bits | (1 << point));
        Self(retained)
    }
}

/// Prediction is a deterministic set transform. Branching remains between
/// the distinct visible outcomes used to form the next posterior.
#[test]
fn test_prediction_and_observation_conditioning_are_distinct_steps() {
    let transition = [Some(2), Some(3), None, None];
    let observation = [0, 0, 1, 2];
    let predicted = Belief(0b0011).predict(&transition);

    assert_eq!(predicted, Belief(0b1100));
    assert_eq!(predicted.observe(observation, 1), Belief(0b0100));
    assert_eq!(predicted.observe(observation, 2), Belief(0b1000));
}

struct Lts {
    successor: [[u8; 3]; 6],
}

impl Lts {
    fn trace_signature(&self, start: usize, depth: usize) -> u64 {
        let mut signature = 1;
        let mut offset = 1;
        let mut words = 1;
        for length in 1..=depth {
            words *= 3;
            for encoded in 0..words {
                let mut remaining = encoded;
                let mut labels = [0usize; 3];
                for label in labels.iter_mut().take(length).rev() {
                    *label = remaining % 3;
                    remaining /= 3;
                }

                let reachable = labels
                    .iter()
                    .take(length)
                    .fold(1 << start, |states, &label| {
                        (0..6)
                            .filter(|state| states & (1 << state) != 0)
                            .fold(0, |next, state| next | self.successor[state][label])
                    });
                if reachable != 0 {
                    signature |= 1 << (offset + encoded);
                }
            }
            offset += words;
        }
        signature
    }

    fn bisimulation(&self) -> [[bool; 6]; 6] {
        let mut equivalent = [[true; 6]; 6];
        loop {
            let refined = core::array::from_fn(|left| {
                core::array::from_fn(|right| {
                    equivalent[left][right]
                        && (0..3).all(|label| {
                            Self::matches(
                                self.successor[left][label],
                                self.successor[right][label],
                                &equivalent,
                            ) && Self::matches(
                                self.successor[right][label],
                                self.successor[left][label],
                                &equivalent,
                            )
                        })
                })
            });
            if refined == equivalent {
                return equivalent;
            }
            equivalent = refined;
        }
    }

    fn matches(sources: u8, targets: u8, relation: &[[bool; 6]; 6]) -> bool {
        (0..6).all(|source| {
            sources & (1 << source) == 0
                || (0..6).any(|target| targets & (1 << target) != 0 && relation[source][target])
        })
    }
}

/// Linear traces forget where a choice occurred. The left root chooses before
/// `b` or `c`; the right root chooses after `a`.
#[test]
fn test_trace_equivalence_need_not_be_bisimulation() {
    let system = Lts {
        successor: [
            [0b0000_0110, 0, 0],
            [0, 0b0010_0000, 0],
            [0, 0, 0b0010_0000],
            [0b0001_0000, 0, 0],
            [0, 0b0010_0000, 0b0010_0000],
            [0, 0, 0],
        ],
    };

    assert_eq!(system.trace_signature(0, 2), system.trace_signature(3, 2));
    assert_eq!(system.trace_signature(0, 2), system.trace_signature(0, 3));
    assert_eq!(system.trace_signature(3, 2), system.trace_signature(3, 3));
    assert!(!system.bisimulation()[0][3]);
}

/// One transition relation already supports existential and universal modal
/// queries. May/must relations instead distinguish permitted from required
/// behavior across implementations.
#[test]
fn test_modal_quantifiers_do_not_require_may_must_transitions() {
    let successors = 0b0011u8;
    let predicate = 0b0001u8;
    let diamond = successors & predicate != 0;
    let box_ = successors & !predicate == 0;

    assert!(diamond);
    assert!(!box_);

    let permitted = successors;
    let required = 0b0001u8;
    assert_eq!(required & !permitted, 0);
    assert_ne!(permitted, required);
}

fn knows(points: u8, predicate: u8) -> bool {
    points & !predicate == 0
}

/// Current-state belief is exact only for state predicates. Perfect-recall
/// knowledge ranges over points that retain the relevant observation history.
#[test]
fn test_current_state_sets_can_erase_history_knowledge() {
    let current_state = [0u8, 0];
    let saw_alarm = 0b0001u8;
    let first_history_points = 0b0001u8;
    let second_history_points = 0b0010u8;

    assert_eq!(current_state[0], current_state[1]);
    assert!(knows(first_history_points, saw_alarm));
    assert!(!knows(second_history_points, saw_alarm));
}
