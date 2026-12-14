//! Small consumers exercise resource laws and evidence-sensitive protocol faults.
//! These are declared finite fixtures, not provider or Halina qualification.

#![allow(
    clippy::struct_excessive_bools,
    reason = "Independent modeled state bits"
)]

extern crate alloc;

use alloc::vec::Vec;
use core::convert::Infallible;

use crate::kripke::{AnyTerminal, Limits, Model, Outcome, Stop, Successor, check_with};
use crate::metis::{PetriLimits, PetriNet, PetriSelectionError, PetriTransition};

const LIMITS: Limits = Limits {
    states: 2_000,
    edges: 10_000,
    work: 2_000_000,
    trace_links: 1_999,
};

struct PetriFixture<'a, const N: usize> {
    initial: [u64; N],
    transitions: &'a [PetriTransition<'a>],
}

impl<const N: usize> Model for PetriFixture<'_, N> {
    type State = [u64; N];
    type Action = usize;
    type Error = &'static str;

    fn initial(&self, index: usize) -> Result<Option<Self::State>, Self::Error> {
        Ok((index == 0).then_some(self.initial))
    }

    fn successor(
        &self,
        marking: &Self::State,
        index: usize,
    ) -> Result<Successor<Self::State, usize>, Self::Error> {
        if index >= self.transitions.len() {
            return Ok(Successor::End);
        }
        // Re-root the same checked net at this reachable marking, then use the
        // public executor's actual enabling and firing code. One firing's local
        // budget is an execution limit, not the state model's terminality rule.
        let net = PetriNet::check(
            marking,
            self.transitions,
            PetriLimits {
                places: N,
                transitions: self.transitions.len(),
            },
        )
        .map_err(|_| "shape")?;
        let mut execution = net.start((), 1).map_err(|_| "allocation")?;
        match execution.prepare(index) {
            Ok(firing) => firing.apply(|_, (), _| Ok::<(), &'static str>(()))?,
            Err(PetriSelectionError::Disabled) => return Ok(Successor::Disabled),
            Err(PetriSelectionError::Overflow { .. }) => return Err("token overflow"),
            Err(_) => return Err("invalid local firing"),
        }
        Ok(Successor::Step {
            action: index,
            state: execution.marking().try_into().map_err(|_| "width")?,
        })
    }
}

#[test]
fn petri_slot_permit_and_obligation_remain_charged_until_discharge() {
    let transitions = [
        PetriTransition {
            pre: &[1, 0, 0],
            post: &[0, 1, 0],
        },
        PetriTransition {
            pre: &[0, 1, 0],
            post: &[0, 0, 1],
        },
        PetriTransition {
            pre: &[0, 0, 1],
            post: &[1, 0, 0],
        },
    ];
    let model = PetriFixture {
        initial: [1, 0, 0],
        transitions: &transitions,
    };
    let invariant = |s: &[u64; 3]| {
        if s.iter().sum::<u64>() == 1 {
            Ok(())
        } else {
            Err("capacity minted")
        }
    };
    assert!(
        matches!(check_with(&model, &AnyTerminal, LIMITS, invariant, || false),
        Outcome::Complete(stats) if stats.states == 3 && stats.edges == 3)
    );

    // A shared-model mutant returns the slot while retaining its obligation.
    let weakened = [
        transitions[0],
        transitions[1],
        PetriTransition {
            pre: &[0, 0, 1],
            post: &[1, 0, 1],
        },
    ];
    let model = PetriFixture {
        transitions: &weakened,
        ..model
    };
    let Outcome::Violation { trace, .. } =
        check_with(&model, &AnyTerminal, LIMITS, invariant, || false)
    else {
        panic!("early release must violate the same resource law")
    };
    assert_eq!(trace.steps().len(), 3);
    assert_eq!(trace.last(), &[1, 0, 1]);
}

#[test]
fn petri_overflow_is_incomplete_not_a_disabled_edge() {
    let transitions = [PetriTransition {
        pre: &[1],
        post: &[2],
    }];
    let model = PetriFixture {
        initial: [u64::MAX],
        transitions: &transitions,
    };
    assert!(matches!(
        check_with(&model, &AnyTerminal, LIMITS, |_| Ok::<(), ()>(()), || false),
        Outcome::Incomplete {
            reason: Stop::Model("token overflow"),
            ..
        }
    ));
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct View {
    fence_intent_seen: bool,
    request_sent: bool,
    timeout_received: bool,
    fence_proof_received: bool,
    activation_requested: bool,
    active_record_received: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct World {
    durable_intent: bool,
    request_in_provider: bool,
    provider_finished: bool,
    physically_fenced: bool,
    durable_active: bool,
    old_effect_after_activation: bool,
    view: View,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    PersistIntent,
    DeliverIntent,
    SubmitFence,
    FenceEffective,
    FenceLost,
    DeliverTimeout,
    DeliverFenceProof,
    RequestActivation,
    CommitActivation,
    DeliverActivation,
    OldWrite,
}

struct Uncertainty {
    promote_timeout: bool,
}

impl Uncertainty {
    // This function cannot inspect physical truth or unseen durable commits.
    const fn request_activation(&self, view: View) -> bool {
        !view.activation_requested
            && (view.fence_proof_received || (self.promote_timeout && view.timeout_received))
    }
}

impl Model for Uncertainty {
    type State = World;
    type Action = Action;
    type Error = Infallible;

    fn initial(&self, index: usize) -> Result<Option<World>, Infallible> {
        Ok((index == 0).then_some(World::default()))
    }

    fn successor(&self, s: &World, index: usize) -> Result<Successor<World, Action>, Infallible> {
        use Action::*;
        let mut state = *s;
        let action = match index {
            0 if !s.durable_intent => {
                state.durable_intent = true;
                PersistIntent
            }
            1 if s.durable_intent && !s.view.fence_intent_seen => {
                state.view.fence_intent_seen = true;
                DeliverIntent
            }
            2 if s.view.fence_intent_seen && !s.view.request_sent => {
                state.view.request_sent = true;
                state.request_in_provider = true;
                SubmitFence
            }
            3 if s.request_in_provider && !s.provider_finished => {
                state.physically_fenced = true;
                state.provider_finished = true;
                FenceEffective
            }
            4 if s.request_in_provider && !s.provider_finished => {
                state.provider_finished = true;
                FenceLost
            }
            5 if s.view.request_sent && !s.view.timeout_received => {
                state.view.timeout_received = true;
                DeliverTimeout
            }
            6 if s.physically_fenced && !s.view.fence_proof_received => {
                state.view.fence_proof_received = true;
                DeliverFenceProof
            }
            7 if self.request_activation(s.view) => {
                state.view.activation_requested = true;
                RequestActivation
            }
            8 if s.view.activation_requested && !s.durable_active => {
                state.durable_active = true;
                CommitActivation
            }
            9 if s.durable_active && !s.view.active_record_received => {
                state.view.active_record_received = true;
                DeliverActivation
            }
            10 if s.durable_active && !s.physically_fenced && !s.old_effect_after_activation => {
                state.old_effect_after_activation = true;
                OldWrite
            }
            11.. => return Ok(Successor::End),
            _ => return Ok(Successor::Disabled),
        };
        Ok(Successor::Step { action, state })
    }
}

#[test]
fn same_received_view_cannot_reveal_provider_truth_or_unseen_commit() {
    let base = World {
        view: View {
            fence_intent_seen: true,
            request_sent: true,
            timeout_received: true,
            ..View::default()
        },
        ..World::default()
    };
    let model = Uncertainty {
        promote_timeout: false,
    };
    for physically_fenced in [false, true] {
        for durable_active in [false, true] {
            let world = World {
                physically_fenced,
                durable_active,
                ..base
            };
            assert_eq!(world.view, base.view);
            assert_eq!(
                model.request_activation(world.view),
                model.request_activation(base.view)
            );
            assert!(!model.request_activation(world.view));
        }
    }
}

#[test]
fn uncertainty_and_unsafe_admission_share_one_model_and_one_effect_invariant() {
    let invariant = |s: &World| {
        if s.old_effect_after_activation {
            Err("stale write accepted")
        } else {
            Ok(())
        }
    };
    assert!(matches!(
        check_with(
            &Uncertainty {
                promote_timeout: false
            },
            &AnyTerminal,
            LIMITS,
            invariant,
            || false
        ),
        Outcome::Complete(_)
    ));
    let Outcome::Violation { trace, .. } = check_with(
        &Uncertainty {
            promote_timeout: true,
        },
        &AnyTerminal,
        LIMITS,
        invariant,
        || false,
    ) else {
        panic!("timeout mutant must expose a stale physical effect")
    };
    assert!(
        trace
            .steps()
            .iter()
            .any(|s| s.action == Action::DeliverTimeout)
    );
    assert_eq!(trace.steps().last().unwrap().action, Action::OldWrite);
    assert!(!trace.last().physically_fenced);

    // A lost activation acknowledgment is a reachable safe state, not an
    // invented receipt or a reason to declare activation uncommitted.
    assert!(matches!(
        check_with(
            &Uncertainty {
                promote_timeout: false
            },
            &AnyTerminal,
            LIMITS,
            |s| {
                if s.durable_active && !s.view.active_record_received {
                    Err(())
                } else {
                    Ok(())
                }
            },
            || false
        ),
        Outcome::Violation { .. }
    ));
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Replacement {
    generation: u8,
    guard: Option<u8>,
    release_queued: bool,
    release_delivered: bool,
    stale_effect: bool,
}

struct Cleanup {
    release_current_guard: bool,
}

impl Model for Cleanup {
    type State = Replacement;
    type Action = &'static str;
    type Error = Infallible;

    fn initial(&self, index: usize) -> Result<Option<Replacement>, Infallible> {
        Ok((index == 0).then_some(Replacement {
            generation: 1,
            guard: None,
            release_queued: false,
            release_delivered: false,
            stale_effect: false,
        }))
    }

    fn successor(
        &self,
        s: &Replacement,
        index: usize,
    ) -> Result<Successor<Replacement, Self::Action>, Infallible> {
        let mut state = *s;
        let action = match index {
            0 if s.generation == 1 => {
                state.generation = 2;
                state.guard = Some(1);
                "install_guard_1_activate_2"
            }
            1 if s.generation == 2 && !s.release_queued => {
                state.release_queued = true;
                "queue_release_for_guard_1"
            }
            2 if s.generation == 2 && s.release_queued => {
                state.generation = 3;
                state.guard = Some(2);
                "install_guard_2_activate_3"
            }
            3 if s.release_queued && !s.release_delivered => {
                state.release_delivered = true;
                if self.release_current_guard || s.guard == Some(1) {
                    state.guard = None;
                }
                "deliver_delayed_release_for_guard_1"
            }
            4 if s.generation == 3 && s.guard.is_none() && !s.stale_effect => {
                state.stale_effect = true;
                "predecessor_writes_through_removed_guard"
            }
            5.. => return Ok(Successor::End),
            _ => return Ok(Successor::Disabled),
        };
        Ok(Successor::Step { action, state })
    }
}

#[test]
fn three_generations_distinguish_exact_release_from_releasing_the_current_guard() {
    let invariant = |s: &Replacement| {
        if s.stale_effect {
            Err("stale cleanup removed successor guard")
        } else {
            Ok(())
        }
    };
    assert!(matches!(
        check_with(
            &Cleanup {
                release_current_guard: false
            },
            &AnyTerminal,
            LIMITS,
            invariant,
            || false
        ),
        Outcome::Complete(_)
    ));
    let Outcome::Violation { trace, .. } = check_with(
        &Cleanup {
            release_current_guard: true,
        },
        &AnyTerminal,
        LIMITS,
        invariant,
        || false,
    ) else {
        panic!("stale-release mutant must fail")
    };
    assert_eq!(
        trace.steps().iter().map(|s| s.action).collect::<Vec<_>>(),
        [
            "install_guard_1_activate_2",
            "queue_release_for_guard_1",
            "install_guard_2_activate_3",
            "deliver_delayed_release_for_guard_1",
            "predecessor_writes_through_removed_guard",
        ]
    );
}
