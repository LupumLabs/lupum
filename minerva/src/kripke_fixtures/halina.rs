//! Frozen v1.1 migration fixture. The model and provider assumptions belong
//! to Halina; this is not its proposed expanded protocol or a production adapter.
//! The canonical graph digest was independently generated from Python source
//! c9a79d3dd6f5bf7c93d2c0f80d92ea4ea59543304a1a36c005550a7c985da6ae.
//! See docs/kripke.adoc for provenance and reproduction.

#![allow(
    clippy::struct_excessive_bools,
    reason = "Frozen model's independent state bits"
)]

use core::convert::Infallible;
extern crate alloc;
use alloc::collections::{BTreeSet, VecDeque};
use alloc::format;
use alloc::vec::Vec;

use crate::kripke::{AnyTerminal, Limits, Model, Outcome, Successor, check_with};
use sha2::{Digest, Sha256};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    phase: u8,
    pod: u8,
    remote: u8,
    closed: bool,
    terminated: bool,
    attached: bool,
    pending_io: bool,
    sink_floor: u8,
    authenticated: bool,
    recovery_verified: bool,
    recovered: bool,
    observed: bool,
    cancelled: bool,
}

impl State {
    const INITIAL: Self = Self {
        phase: 0,
        pod: 0,
        remote: 0,
        closed: false,
        terminated: false,
        attached: true,
        pending_io: false,
        sink_floor: 1,
        authenticated: false,
        recovery_verified: false,
        recovered: false,
        observed: false,
        cancelled: false,
    };

    const fn excluded(self) -> bool {
        self.remote == 2 || (self.terminated && !self.attached && !self.pending_io)
    }

    fn key(self) -> [u8; 13] {
        [
            self.phase,
            self.pod,
            self.remote,
            u8::from(self.closed),
            u8::from(self.terminated),
            u8::from(self.attached),
            u8::from(self.pending_io),
            self.sink_floor,
            u8::from(self.authenticated),
            u8::from(self.recovery_verified),
            u8::from(self.recovered),
            u8::from(self.observed),
            u8::from(self.cancelled),
        ]
    }
}

const ACTIONS: [&str; 21] = [
    "controller-1:reserve(pod-1)",
    "controller-2:reserve(pod-2)",
    "commit_exact_fence_intent",
    "submit_bound_operation_response_may_be_lost",
    "provider_effects_fence_and_aborts_old_io",
    "query_exact_operation_persist_effective_evidence",
    "verify_graceful_bundle",
    "runtime_close_flush_and_relinquish",
    "independent_process_termination",
    "independent_detach_confirmed",
    "old_process_queues_write",
    "old_buffered_io_completes",
    "sink_atomic_prepare_floor_2_and_drain",
    "authenticate_exact_pod_under_lifecycle_pin",
    "recover_validate_anchor_and_log",
    "commit_single_use_permit",
    "CAS_consume_permit_into_active_ack_lost",
    "revalidate_exact_active_record",
    "successor_process_crash",
    "discharge_obligation_and_release_exact_fence",
    "cancel_local_work_keep_durable_obligation",
];

struct HalinaBaseline;

impl Model for HalinaBaseline {
    type State = State;
    type Action = &'static str;
    type Error = Infallible;

    fn initial(&self, i: usize) -> Result<Option<State>, Infallible> {
        Ok((i == 0).then_some(State::INITIAL))
    }

    fn successor(&self, s: &State, i: usize) -> Result<Successor<State, Self::Action>, Infallible> {
        let Some(&action) = ACTIONS.get(i) else {
            return Ok(Successor::End);
        };
        let next = match i {
            0 | 1 if s.phase == 0 => State {
                phase: 1,
                pod: u8::try_from(i + 1).unwrap(),
                ..*s
            },
            2 if s.phase == 1 && !s.cancelled => State { phase: 2, ..*s },
            3 if s.phase == 2 && s.remote == 0 && !s.cancelled => State { remote: 1, ..*s },
            4 if s.remote == 1 => State {
                remote: 2,
                pending_io: false,
                ..*s
            },
            5 if s.phase == 2 && s.remote == 2 => State { phase: 3, ..*s },
            6 if matches!(s.phase, 1 | 2)
                && s.closed
                && s.terminated
                && !s.attached
                && !s.pending_io =>
            {
                State { phase: 3, ..*s }
            }
            7 if s.phase >= 1 && !s.closed && !s.terminated => State {
                closed: true,
                pending_io: false,
                ..*s
            },
            8 if s.phase >= 1 && !s.terminated => State {
                terminated: true,
                ..*s
            },
            9 if s.phase >= 1 && s.terminated && s.attached && !s.pending_io => State {
                attached: false,
                ..*s
            },
            10 if !s.closed && !s.terminated && s.attached && s.remote != 2 && !s.pending_io => {
                State {
                    pending_io: true,
                    ..*s
                }
            }
            11 if s.pending_io => State {
                pending_io: false,
                ..*s
            },
            12 if s.phase >= 1 && s.sink_floor == 1 => State {
                sink_floor: 2,
                ..*s
            },
            13 if s.phase == 3 && !s.authenticated && !s.cancelled => State {
                authenticated: true,
                ..*s
            },
            14 if s.phase >= 3 && s.authenticated && !s.recovered && s.excluded() => State {
                recovery_verified: true,
                recovered: true,
                ..*s
            },
            15 if s.phase == 3
                && s.authenticated
                && s.recovery_verified
                && s.sink_floor == 2
                && !s.cancelled =>
            {
                State { phase: 4, ..*s }
            }
            16 if s.phase == 4 && !s.cancelled => State { phase: 5, ..*s },
            17 if s.phase == 5 && !s.observed => State {
                observed: true,
                ..*s
            },
            18 if s.phase == 5 && (s.observed || s.recovered) => State {
                observed: false,
                recovered: false,
                ..*s
            },
            19 if s.remote == 2 && s.terminated && !s.attached && !s.pending_io => {
                State { remote: 3, ..*s }
            }
            20 if s.phase >= 1 && !s.cancelled => State {
                cancelled: true,
                ..*s
            },
            _ => return Ok(Successor::Disabled),
        };
        Ok(Successor::Step {
            action,
            state: next,
        })
    }
}

fn invariant(s: &State) -> Result<(), &'static str> {
    for (holds, name) in [
        (
            s.phase == 0 || matches!(s.pod, 1 | 2),
            "reserved_generation_has_exactly_one_bound_pod",
        ),
        (
            s.remote == 0 || s.phase >= 2,
            "external_side_effect_requires_durable_intent",
        ),
        (
            s.phase < 3 || s.excluded(),
            "exclusion_must_hold_from_recovery_through_activation",
        ),
        (
            s.phase < 4 || (s.sink_floor == 2 && s.authenticated),
            "permit_requires_sink_barrier_and_bound_authentication",
        ),
        (
            s.phase < 4 || s.recovery_verified,
            "permit_requires_durable_recovery_continuity_check",
        ),
        (
            s.phase != 5 || s.excluded(),
            "active_successor_excludes_predecessor_storage_mutation",
        ),
        (
            s.phase != 5 || s.sink_floor >= 2,
            "active_successor_excludes_old_current_output_acceptance",
        ),
        (
            s.remote != 3 || (s.terminated && !s.attached && !s.pending_io),
            "fence_release_requires_independent_termination_and_detach",
        ),
        (
            !s.recovered || s.excluded(),
            "recovery_never_precedes_physical_exclusion",
        ),
        (
            !s.observed || s.phase == 5,
            "readiness_requires_observed_durable_activation",
        ),
    ] {
        if !holds {
            return Err(name);
        }
    }
    Ok(())
}

const LIMITS: Limits = Limits {
    states: 1_000,
    edges: 2_000,
    work: 2_000_000,
    trace_links: 999,
};

#[test]
fn halina_baseline_completes_beyond_the_spoiler_table_size() {
    let Outcome::Complete(stats) =
        check_with(&HalinaBaseline, &AnyTerminal, LIMITS, invariant, || false)
    else {
        panic!("Halina baseline must complete")
    };
    assert_eq!(stats.states, 698);
    assert_eq!(stats.edges, 1_906);
}

#[test]
fn halina_entire_labelled_graph_matches_the_reference() {
    let mut seen = BTreeSet::from([State::INITIAL]);
    let mut queue = VecDeque::from([State::INITIAL]);
    let mut rows = Vec::new();
    let mut cancellation_cuts = 0;
    while let Some(source) = queue.pop_front() {
        assert!(seen.len() <= LIMITS.states);
        let mut edges = Vec::new();
        for slot in 0..ACTIONS.len() {
            if let Successor::Step { action, state } =
                HalinaBaseline.successor(&source, slot).unwrap()
            {
                assert!(source.pod == 0 || source.pod == state.pod);
                assert!(state.sink_floor >= source.sink_floor);
                if state.phase >= 1 {
                    assert_eq!(
                        invariant(&State {
                            cancelled: true,
                            ..state
                        }),
                        Ok(())
                    );
                    cancellation_cuts += 1;
                }
                edges.push((action, state.key()));
                if seen.insert(state) {
                    queue.push_back(state);
                }
            }
        }
        edges.sort_unstable();
        rows.push((source.key(), edges));
    }
    rows.sort();
    let encoded = serde_json::to_vec(&rows).unwrap();
    assert_eq!(
        format!("{:x}", Sha256::digest(encoded)),
        "1025d278f6f0f762219d217a49151a811105c7f72e52c13c36ad4b3980f16f64"
    );
    assert_eq!(cancellation_cuts, 1_904);
}

#[test]
fn halina_readiness_witness_replays_actual_labels_and_targets() {
    let Outcome::Violation { trace, .. } = check_with(
        &HalinaBaseline,
        &AnyTerminal,
        LIMITS,
        |s| {
            if s.phase == 5 && s.observed && s.recovered {
                Err("readiness reached")
            } else {
                Ok(())
            }
        },
        || false,
    ) else {
        panic!("baseline has a readiness witness")
    };
    let mut source = *trace.initial();
    for step in trace.steps() {
        assert!(
            (0..ACTIONS.len()).any(|slot| HalinaBaseline.successor(&source, slot).unwrap()
                == Successor::Step {
                    action: step.action,
                    state: step.state
                })
        );
        source = step.state;
    }
    assert!(source.phase == 5 && source.observed && source.recovered);
}
