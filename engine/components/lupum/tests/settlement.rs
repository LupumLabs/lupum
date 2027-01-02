//! One host budget covers every field of every scorable decision.
#![cfg(feature = "host")]

use lupum::{HostPolicy, ReceiptOutcome, Rollout, RolloutError, prelude::*};
use lupum::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use proptest::prelude::*;
use serde_json::{Value, json};

const NAME: &str = "demo.capacity";
struct Tank;

impl Environment for Tank {
    type State = u32;
    type Scratch = u32;
    type Action = u8;
    type Delta = u32;
    type Observation = Value;
    type Certificate = ();
    type Refusal = Value;
    type Error = ();

    fn step(
        current: &u32,
        &amount: &u8,
        scratch: &mut u32,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, ()> {
        ctx.work().charge(1).map_err(|_| ())?;
        *scratch = current.checked_add(u32::from(amount)).ok_or(())?;
        let refuse = |reason, observation| Proposal::Refused {
            reason,
            observation,
        };
        Ok(match amount {
            0 => refuse(json!("empty"), json!(current)),
            9 => refuse(json!("123-45-6789"), json!(current)),
            10 => refuse(json!(4111111111111111_u64), json!(current)),
            11 => refuse(json!("private"), json!(4111111111111111_u64)),
            12 => refuse(json!("4111111111111111"), json!("123-45-6789")),
            13 => Proposal::accept(1, json!("123-45-6789"), ()),
            _ => Proposal::accept(*scratch, json!(scratch), ()),
        })
    }

    fn commit(current: &mut u32, _: &mut u32, next: u32) {
        *current = next;
    }
}

impl Operation for Tank {
    type Input = u8;
    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(NAME, CapabilitySet::EMPTY, Limits::new(128, 1000, 128)?)
    }
}

fn policy() -> HostPolicy {
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("tank").unwrap());
    grant.capabilities = Tank::manifest().unwrap().required();
    grant.tool_policy = ToolPolicy::allow_only([NAME], 128).unwrap();
    HostPolicy::new(grant, WolfgangConfig::strict_preset()).unwrap()
}

fn builder() -> EnvAppBuilder<Tank> {
    let mut app = EnvAppBuilder::<Tank>::new(0, 0, Tank::manifest().unwrap().limits(), 2);
    app.on_verify(|candidate, _| {
        Ok(match candidate.proposal {
            Proposal::Accepted { delta, .. } if *delta > 5 => VerifyAction::Refuse {
                reason: json!("full"),
                observation: json!(candidate.current),
            },
            Proposal::Accepted { .. } => VerifyAction::Accept,
            Proposal::Refused { .. } => VerifyAction::Keep,
        })
    })
    .unwrap();
    app
}

fn run(bytes: usize) -> Rollout<Tank> {
    Rollout::trusted_native_app(
        NAME,
        builder().build().unwrap(),
        &policy(),
        Limits::new(128, 1000, bytes).unwrap(),
    )
    .unwrap()
}

#[test]
fn refusing_a_delta_or_dropping_a_refusal_preserves_the_committed_state() {
    let mut app = run(128).verify_evidence(|e| {
        assert_eq!(e.reason_json.is_some(), e.candidate.scratch().is_none());
        e.reason_json != Some(r#""empty""#)
    });
    let first = app
        .prepare("3")
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    drop(app.prepare("4").unwrap());
    assert!(matches!(
        app.prepare("0").unwrap().commit(),
        Err(RolloutError::Evidence)
    ));
    assert_eq!(app.receipt().unwrap().revision(), &first);
    let full = app.prepare("4").unwrap().commit().unwrap();
    assert_eq!(full.json(), "3");
    assert_eq!(full.reason_json(), Some(r#""full""#));
    assert_eq!(full.revision().number(), 2);
    let ok = app.prepare("2").unwrap().commit().unwrap();
    assert!(matches!(ok.outcome(), ReceiptOutcome::Accepted { .. }));
    assert_eq!(ok.json(), "5");
    assert_eq!((app.steps_left(), app.work_left()), (123, 990));
}

#[test]
fn refusal_sizes_are_joint_and_each_raw_and_checked_field_is_admitted() {
    // Seven bytes for "empty" and one for 0.
    assert!(matches!(run(7).prepare("0"), Err(RolloutError::Size)));
    assert!(run(8).prepare("0").is_ok());
    // Both a single expanded mask and its joint size with the observation count.
    for cap in [14, 19] {
        assert!(matches!(run(cap).prepare("9"), Err(RolloutError::Size)));
    }
    assert!(run(20).prepare("9").is_ok());
    let mut app = run(128);
    for input in ["10", "11"] {
        assert!(matches!(app.prepare(input), Err(RolloutError::Output)));
        assert!(app.receipt().is_none());
    }
    let receipt = app.prepare("12").unwrap().commit().unwrap();
    let reason = receipt.reason_json().unwrap();
    assert!(reason.contains("REDACTED") && !reason.contains("4111"));
    assert!(receipt.json().contains("REDACTED") && !receipt.json().contains("123-45"));
    let checked = reason.len() + receipt.json().len();
    assert!(checked > 31);
    assert!(matches!(
        run(checked - 1).prepare("12"),
        Err(RolloutError::Size)
    ));
    assert!(run(checked).prepare("12").is_ok());
}

#[cfg(feature = "rlvr")]
#[test]
fn accepted_and_refused_revisions_share_the_exact_once_scorer() {
    use core::num::NonZeroU16;
    use lupum::rlvr::{EpisodeId, Group, ScoreError, ValidatedName, Verdict};
    let mut app = run(128);
    let mut group = Group::new(
        ValidatedName::new("tank").unwrap(),
        app.manifest(),
        ValidatedName::new("capacity").unwrap(),
        NonZeroU16::new(3).unwrap(),
        |receipt| {
            let passed = matches!(receipt.outcome(), ReceiptOutcome::Accepted { .. });
            Verdict::new(passed, if passed { 5000 } else { -5000 }, 1)
        },
    );
    for (id, raw, passed) in [(1, "3", true), (2, "0", false), (3, "4", false)] {
        let rev = app
            .prepare(raw)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert_eq!(
            group.score(EpisodeId(id), &mut app, &rev).unwrap().passed,
            passed
        );
        assert!(matches!(
            group.score(EpisodeId(4), &mut app, &rev),
            Err(ScoreError::AlreadyScored)
        ));
    }
    assert_eq!(group.advantages().unwrap().total_bps, -5000);
}

#[cfg(feature = "viewport")]
#[test]
fn clean_refusals_cannot_redisplay_masked_state() {
    use lupum::viewport::*;
    let mut app = builder();
    app.add_view(ViewId::DEFAULT, |_, _, _| {
        let mut frame = SceneBuilder::new(MeshSource::Screen);
        frame
            .add_telemetry(Telemetry {
                name: "level".into(),
                unit: "1".into(),
                lane: None,
                value: TelemetryValue::U64(1),
            })
            .map_err(|_| ())?;
        frame.build().map_err(|_| ())
    })
    .unwrap();
    let mut app = Rollout::trusted_native_with_viewport(
        NAME,
        app.build().unwrap(),
        &policy(),
        Tank::manifest().unwrap().limits(),
        ViewportPolicy::new(1024, 1).verify_telemetry(|_, _| true),
        ControlBindings::default(),
    )
    .unwrap();
    let request = ViewRequest::default();
    let mut credits = 6;
    let first = app.prepare("13").unwrap();
    assert!(
        matches!(first.outcome(), ReceiptOutcome::Accepted { observation_json } if observation_json.contains("REDACTED"))
    );
    first.commit().unwrap();
    for input in ["0", "7"] {
        let refusal = app.prepare(input).unwrap();
        assert!(
            matches!(refusal.outcome(), ReceiptOutcome::Refused { observation_json, .. } if observation_json == "1")
        );
        assert!(matches!(
            refusal.present(&request, &mut credits, CancelSignal::NEVER),
            Err(RolloutError::Output)
        ));
        refusal.commit().unwrap();
        assert!(matches!(
            app.present(&request, &mut credits, CancelSignal::NEVER),
            Err(RolloutError::Output)
        ));
    }
    assert!(matches!(
        app.prepare("0")
            .unwrap()
            .stage_presentation(&request, &mut credits, CancelSignal::NEVER),
        Err(RolloutError::Output)
    ));
    let change = app.prepare("1").unwrap();
    assert!(matches!(
        change.present(&request, &mut credits, CancelSignal::NEVER),
        Err(RolloutError::Output)
    ));
    assert_eq!(credits, 0);
    assert_eq!(change.commit().unwrap().json(), "2");
    assert!(app.present(&request, &mut 2, CancelSignal::NEVER).is_ok());
}

#[cfg(feature = "viewport")]
#[test]
fn a_strict_display_can_attest_a_refusal_without_reading_rejected_scratch() {
    use lupum::{Presentation, viewport::*};
    let mut app = builder();
    app.add_view(ViewId::DEFAULT, |source, _, _| {
        let Presentation::Refused {
            current,
            observation,
            ..
        } = source
        else {
            return Err(());
        };
        assert_eq!(observation, current);
        let mut frame = SceneBuilder::new(MeshSource::Screen);
        frame
            .add_telemetry(Telemetry {
                name: "level".into(),
                unit: "1".into(),
                lane: None,
                value: TelemetryValue::U64(u64::from(*current)),
            })
            .map_err(|_| ())?;
        frame.build().map_err(|_| ())
    })
    .unwrap();
    let grant =
        ViewportPolicy::new(1024, 1).verify_telemetry(|_, t| t.value == TelemetryValue::U64(0));
    let request = ViewRequest::default();
    let mut app = Rollout::trusted_native_with_viewport(
        NAME,
        app.build().unwrap(),
        &policy(),
        Tank::manifest().unwrap().limits(),
        grant,
        ControlBindings::default(),
    )
    .unwrap()
    .require_presentation(request);
    assert!(matches!(
        app.prepare("7").unwrap().commit(),
        Err(RolloutError::Evidence)
    ));
    let masked = app.prepare("9").unwrap();
    assert!(matches!(
        masked.stage_presentation(&request, &mut 2, CancelSignal::NEVER),
        Err(RolloutError::Output)
    ));
    assert!(app.receipt().is_none());
    let receipt = app
        .prepare("7")
        .unwrap()
        .stage_presentation(&request, &mut 2, CancelSignal::NEVER)
        .unwrap()
        .commit()
        .unwrap();
    assert_eq!(receipt.reason_json(), Some(r#""full""#));
    assert!(app.displayed().is_some());
}

proptest! {
    #[test]
    fn only_accepted_commits_move_the_tank(actions in prop::collection::vec((0u8..9,any::<bool>()), 1..64)) {
        let mut app = run(128);
        let (mut level, mut revision) = (0u32, 0u64);
        for (amount, settle) in actions {
            let step = app.prepare(&amount.to_string()).unwrap();
            if settle {
                revision += 1;
                let accepted = amount != 0 && level + u32::from(amount) <= 5;
                if accepted { level += u32::from(amount); }
                let receipt = step.commit().unwrap();
                prop_assert_eq!(receipt.reason_json().is_none(), accepted);
                prop_assert_eq!(receipt.json(), level.to_string());
            } else {
                drop(step);
            }
            prop_assert_eq!(app.receipt().map_or(0, |r| r.revision().number()), revision);
        }
    }
}

impl Reset for Tank {
    fn reset(seed: u64, scratch: &mut u32, ctx: &mut StepContext<'_>) -> Result<(u32, Value), ()> {
        assert_ne!(*scratch, u32::MAX, "reset must follow successful admission");
        ctx.work().charge(2).map_err(|_| ())?;
        let level = u32::try_from(seed).map_err(|_| ())?;
        let observation = match level {
            9 => json!("123-45-6789"),
            10 => json!(4111111111111111_u64),
            11 => json!("x".repeat(129)),
            _ => json!(level),
        };
        Ok((level, observation))
    }
}

fn seeded(seed: u64, steps: u64) -> Result<Rollout<Tank>, RolloutError<()>> {
    Rollout::trusted_native_from_seed(
        NAME,
        seed,
        0,
        &policy(),
        Limits::new(steps, 10, 128).unwrap(),
        CancelSignal::NEVER,
    )
}

#[test]
fn initial_receipt_is_bound_to_the_metered_state_and_owner() {
    let mut app = seeded(3, 2).unwrap();
    let first = app.receipt().unwrap();
    assert!(
        matches!(first.outcome(), ReceiptOutcome::Reset { observation_json } if observation_json == "3")
    );
    assert_eq!(first.reason_json(), None);
    assert_eq!(first.revision().number(), 0);
    assert_eq!((app.steps_left(), app.work_left()), (1, 7));
    let mut other = seeded(3, 1).unwrap();
    assert_ne!(first.revision(), other.receipt().unwrap().revision());
    assert!(matches!(other.prepare("1"), Err(RolloutError::Budget)));
    let next = app.prepare("2").unwrap().commit().unwrap();
    assert_eq!((next.revision().number(), next.json()), (1, "5"));
    assert!(matches!(app.prepare("1"), Err(RolloutError::Budget)));
}

#[test]
fn seed_authority_budget_and_policy_are_checked_before_initialization() {
    let start = |name, seed, bytes, cancel| {
        Rollout::<Tank>::trusted_native_from_seed(
            name,
            seed,
            u32::MAX,
            &policy(),
            Limits::new(1, 10, bytes).unwrap(),
            cancel,
        )
        .err()
    };
    assert_eq!(
        start("other", 0, 10, CancelSignal::NEVER),
        Some(RolloutError::Bind(lupum::BindError::Identity))
    );
    assert_eq!(
        start(NAME, 123, 2, CancelSignal::NEVER),
        Some(RolloutError::Size)
    );
    assert_eq!(
        start(NAME, 4111111111111111, 128, CancelSignal::NEVER),
        Some(RolloutError::RedactedInput)
    );
    assert_eq!(
        start(NAME, 1, 128, CancelSignal::new(&|| true)),
        Some(RolloutError::Cancelled)
    );
    assert_eq!(
        Rollout::<Tank>::trusted_native_from_seed(
            NAME,
            1,
            0,
            &policy(),
            Limits::new(1, 2, 128).unwrap(),
            CancelSignal::NEVER,
        )
        .err(),
        Some(RolloutError::Budget)
    );
    assert_eq!(
        seeded(u64::from(u32::MAX) + 1, 1).err(),
        Some(RolloutError::Compute(()))
    );
}

#[test]
fn initial_outputs_follow_the_same_redaction_and_shape_rules_as_steps() {
    let app = seeded(9, 1).unwrap();
    let checked = app.receipt().unwrap().json();
    assert!(checked.contains("REDACTED") && !checked.contains("123-45"));
    assert_eq!(seeded(10, 1).err(), Some(RolloutError::Output));
    assert_eq!(seeded(11, 1).err(), Some(RolloutError::Size));
}

#[cfg(feature = "rlvr")]
#[test]
fn reset_is_scorable_once_without_an_observe_action() {
    use core::num::NonZeroU16;
    use lupum::rlvr::{EpisodeId, Group, ScoreError, ValidatedName, Verdict};
    let mut app = seeded(2, 1).unwrap();
    let mut group = Group::new(
        ValidatedName::new("tank").unwrap(),
        app.manifest(),
        ValidatedName::new("initial").unwrap(),
        NonZeroU16::new(1).unwrap(),
        |r| Verdict::new(r.json() == "2", 5000, 3),
    );
    let rev = app.receipt().unwrap().revision().clone();
    assert!(group.score(EpisodeId(1), &mut app, &rev).unwrap().passed);
    assert!(matches!(
        group.score(EpisodeId(2), &mut app, &rev),
        Err(ScoreError::AlreadyScored)
    ));
    assert_eq!((app.steps_left(), app.work_left()), (0, 7));
}

#[test]
fn cancellation_during_reset_cleanup_prevents_initial_publication() {
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };

    #[derive(serde::Serialize)]
    struct Reading {
        value: u8,
        #[serde(skip)]
        stop: Arc<AtomicBool>,
    }
    impl Drop for Reading {
        fn drop(&mut self) {
            self.stop.store(true, Ordering::Release);
        }
    }
    struct Probe;
    impl Environment for Probe {
        type State = ();
        type Scratch = Arc<AtomicBool>;
        type Action = ();
        type Delta = ();
        type Observation = Reading;
        type Certificate = ();
        type Refusal = NoRefusal;
        type Error = ();

        fn step(
            _: &(),
            _: &(),
            _: &mut Self::Scratch,
            _: &mut StepContext<'_>,
        ) -> Result<Proposal<Self>, ()> {
            panic!("reset must not synthesize an action")
        }
        fn commit(_: &mut (), _: &mut Self::Scratch, _: ()) {
            panic!("reset must not commit a delta")
        }
    }
    impl Operation for Probe {
        type Input = ();
        fn manifest() -> Result<Manifest, DefinitionError> {
            Tank::manifest().map(Manifest::accept_redacted_input)
        }
    }
    impl Reset for Probe {
        fn reset(
            _: u64,
            stop: &mut Self::Scratch,
            _: &mut StepContext<'_>,
        ) -> Result<((), Reading), ()> {
            Ok((
                (),
                Reading {
                    value: 1,
                    stop: Arc::clone(stop),
                },
            ))
        }
    }
    let stop = Arc::new(AtomicBool::new(false));
    let cancelled = || stop.load(Ordering::Acquire);
    // Ordinary inputs may be masked. Reset must receive the exact approved seed.
    let rejected = Rollout::<Probe>::trusted_native_from_seed(
        NAME,
        4111111111111111,
        Arc::clone(&stop),
        &policy(),
        Probe::manifest().unwrap().limits(),
        CancelSignal::NEVER,
    );
    assert_eq!(rejected.err(), Some(RolloutError::RedactedInput));
    assert!(!cancelled());
    let result = Rollout::<Probe>::trusted_native_from_seed(
        NAME,
        1,
        Arc::clone(&stop),
        &policy(),
        Probe::manifest().unwrap().limits(),
        CancelSignal::new(&cancelled),
    );
    assert!(cancelled());
    assert_eq!(result.err(), Some(RolloutError::Cancelled));
}

#[cfg(feature = "viewport")]
mod initial_views {
    use super::*;
    use lupum::viewport::*;

    fn level(
        source: Presentation<'_, Tank>,
        request: &ViewRequest,
        _: &mut StepContext<'_>,
    ) -> Result<SceneFrame, ()> {
        request.require_default_framing().map_err(|_| ())?;
        let value = match source {
            Presentation::Committed(level) | Presentation::Pending { delta: level, .. } => *level,
            Presentation::Refused { current, .. } => *current,
        };
        let mut frame = SceneBuilder::new(MeshSource::Screen);
        frame
            .add_telemetry(Telemetry {
                name: "level".into(),
                unit: "1".into(),
                lane: None,
                value: TelemetryValue::U64(value.into()),
            })
            .map_err(|_| ())?;
        frame
            .add_control(ViewportControl::Choice {
                name: "fill".into(),
                options: 3,
                selected: 0,
            })
            .map_err(|_| ())?;
        frame.build().map_err(|_| ())
    }

    fn start(
        seed: u64,
        views: &[(ViewId, ViewExtractor<Tank>)],
    ) -> Result<Rollout<Tank>, RolloutError<()>> {
        let mut bindings = ControlBindings::for_view(ViewId(4));
        bindings
            .insert(
                0,
                ControlBinding::Choice {
                    name: "fill",
                    max_options: 3,
                    map: Box::new(|n| u8::try_from(n).ok()),
                },
            )
            .unwrap();
        Rollout::trusted_native_from_seed_with_viewport(
            NAME,
            seed,
            0,
            &policy(),
            Limits::new(3, 10, 128).unwrap(),
            SeedViewport {
                views,
                bindings,
                policy: ViewportPolicy::new(1024, 8)
                    .allow_controls()
                    .verify_telemetry(|_, _| true),
            },
            CancelSignal::NEVER,
        )
    }

    #[test]
    fn revision_zero_keeps_named_views_and_the_original_solver_budget() {
        let mut app = start(2, &[(ViewId::DEFAULT, level), (ViewId(4), level)]).unwrap();
        let request = ViewRequest::new(ViewId(4));
        for req in [ViewRequest::default(), request] {
            let scene = app.present(&req, &mut 1, CancelSignal::NEVER).unwrap();
            assert_eq!(scene.frame().telemetry[0].value, TelemetryValue::U64(2));
        }
        assert_eq!((app.steps_left(), app.work_left()), (2, 7));
        assert_eq!(app.receipt().unwrap().revision().number(), 0);
        assert!(app.displayed().is_none());

        let first = app
            .prepare("1")
            .unwrap()
            .stage_presentation(&request, &mut 1, CancelSignal::NEVER)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        let next = app
            .interact(&first, 0, Action::Choice(2))
            .unwrap()
            .commit()
            .unwrap();
        assert_eq!((next.revision().number(), next.json()), (2, "5"));
        assert_eq!(app.steps_left(), 0);
    }

    #[test]
    fn seeded_views_reject_invalid_registrations_and_masked_state() {
        let view: (ViewId, ViewExtractor<Tank>) = (ViewId::DEFAULT, level);
        use lupum::BindError;
        for (views, error) in [
            (&[][..], BindError::EmptyViews),
            (
                &[view, view],
                BindError::Schedule(ScheduleError::DuplicateView),
            ),
            (
                &[view; MAX_VIEWS + 1],
                BindError::Schedule(ScheduleError::Full),
            ),
        ] {
            // Reset would reject this seed as a compute error if setup let it run.
            assert_eq!(
                start(u64::from(u32::MAX) + 1, views).err(),
                Some(RolloutError::Bind(error))
            );
        }
        let mut app = start(9, &[view]).unwrap();
        assert!(app.receipt().unwrap().json().contains("REDACTED"));
        let request = ViewRequest::default();
        assert!(matches!(
            app.present(&request, &mut 1, CancelSignal::NEVER),
            Err(RolloutError::Output)
        ));
        app.prepare("0").unwrap().commit().unwrap();
        assert!(matches!(
            app.present(&request, &mut 1, CancelSignal::NEVER),
            Err(RolloutError::Output)
        ));
    }
}

mod non_finite_json {
    use super::*;
    use std::collections::BTreeMap;

    #[derive(serde::Serialize)]
    enum FloatOutcome {
        Scalar64(f64),
        Scalar32(f32),
        Nested {
            values: Vec<Option<f64>>,
            map: BTreeMap<&'static str, f32>,
            tuple: (u8, f64),
        },
    }

    #[derive(serde::Serialize)]
    struct FloatRefusal {
        bound: f64,
    }

    struct Probe;

    impl Environment for Probe {
        type State = u32;
        type Scratch = ();
        type Action = u8;
        type Delta = u32;
        type Observation = FloatOutcome;
        type Certificate = ();
        type Refusal = FloatRefusal;
        type Error = ();

        fn step(
            current: &u32,
            action: &u8,
            _: &mut (),
            ctx: &mut StepContext<'_>,
        ) -> Result<Proposal<Self>, ()> {
            ctx.work().charge(1).map_err(|_| ())?;
            let next = current + 1;
            Ok(match action {
                0 => Proposal::accept(next, FloatOutcome::Scalar64(1.25), ()),
                1 => Proposal::accept(next, FloatOutcome::Scalar64(f64::NAN), ()),
                2 => Proposal::accept(next, FloatOutcome::Scalar64(f64::INFINITY), ()),
                3 => Proposal::accept(next, FloatOutcome::Scalar64(f64::NEG_INFINITY), ()),
                4 => Proposal::accept(next, FloatOutcome::Scalar32(f32::NAN), ()),
                5 => Proposal::accept(next, FloatOutcome::Scalar32(f32::INFINITY), ()),
                6 => Proposal::accept(
                    next,
                    FloatOutcome::Nested {
                        values: vec![Some(1.0), Some(f64::NAN)],
                        map: BTreeMap::from([("ok", 2.5)]),
                        tuple: (1, 0.0),
                    },
                    (),
                ),
                7 => Proposal::accept(
                    next,
                    FloatOutcome::Nested {
                        values: vec![Some(1.0)],
                        map: BTreeMap::from([("bad", f32::NEG_INFINITY)]),
                        tuple: (1, 0.0),
                    },
                    (),
                ),
                8 => Proposal::Refused {
                    reason: FloatRefusal {
                        bound: f64::INFINITY,
                    },
                    observation: FloatOutcome::Scalar64(1.0),
                },
                9 => Proposal::Refused {
                    reason: FloatRefusal { bound: 10.0 },
                    observation: FloatOutcome::Scalar32(f32::NAN),
                },
                10 => Proposal::Refused {
                    reason: FloatRefusal { bound: 10.0 },
                    observation: FloatOutcome::Scalar64(2.5),
                },
                _ => Proposal::accept(
                    next,
                    FloatOutcome::Nested {
                        values: vec![None, Some(-0.5)],
                        map: BTreeMap::from([("ok", 3.5)]),
                        tuple: (next as u8, 4.25),
                    },
                    (),
                ),
            })
        }

        fn commit(state: &mut u32, _: &mut (), next: u32) {
            *state = next;
        }
    }

    impl Reset for Probe {
        fn reset(
            seed: u64,
            _: &mut (),
            ctx: &mut StepContext<'_>,
        ) -> Result<(u32, FloatOutcome), ()> {
            ctx.work().charge(1).map_err(|_| ())?;
            let value = if seed == 0 { f64::NAN } else { 1.5 };
            Ok((seed as u32, FloatOutcome::Scalar64(value)))
        }
    }

    impl Operation for Probe {
        type Input = u8;

        fn manifest() -> Result<Manifest, DefinitionError> {
            Manifest::new(
                "demo.probe",
                CapabilitySet::EMPTY,
                Limits::new(20, 64, 512)?,
            )
        }
    }

    fn probe_policy() -> HostPolicy {
        let mut grant = PolicyGrant::deny_all(PrincipalId::new("probe").unwrap());
        grant.capabilities = Probe::manifest().unwrap().required();
        grant.tool_policy = ToolPolicy::allow_only(["demo.probe"], 512).unwrap();
        HostPolicy::new(grant, WolfgangConfig::strict_preset()).unwrap()
    }

    #[test]
    fn non_finite_floats_fail_closed_with_output_error_instead_of_null() {
        let pol = probe_policy();
        let limits = Limits::new(20, 64, 512).unwrap();
        let mut app = Rollout::<Probe>::trusted_native("demo.probe", 0, &pol, limits).unwrap();
        let first = app.prepare("0").unwrap().commit().unwrap();
        assert_eq!(first.json(), "{\"Scalar64\":1.25}");
        assert_eq!(app.receipt().unwrap().revision().number(), 1);

        for input in ["1", "2", "3", "4", "5", "6", "7", "8", "9"] {
            assert_eq!(
                app.prepare(input).err(),
                Some(RolloutError::Output),
                "input {input} must reject non-finite float"
            );
            assert_eq!(app.receipt().unwrap().revision().number(), 1);
            assert_eq!(app.receipt().unwrap().json(), "{\"Scalar64\":1.25}");
        }

        let refused = app.prepare("10").unwrap().commit().unwrap();
        assert_eq!(refused.reason_json(), Some("{\"bound\":10.0}"));
        assert_eq!(refused.json(), "{\"Scalar64\":2.5}");
        assert_eq!(refused.revision().number(), 2);

        let nested = app.prepare("11").unwrap().commit().unwrap();
        assert_eq!(
            nested.json(),
            "{\"Nested\":{\"values\":[null,-0.5],\"map\":{\"ok\":3.5},\"tuple\":[2,4.25]}}"
        );
        assert_eq!(nested.revision().number(), 3);
    }

    #[test]
    fn seeded_reset_rejects_non_finite_initial_observation() {
        let pol = probe_policy();
        let limits = Limits::new(4, 16, 512).unwrap();
        assert_eq!(
            Rollout::<Probe>::trusted_native_from_seed(
                "demo.probe",
                0,
                (),
                &pol,
                limits,
                CancelSignal::NEVER
            )
            .err(),
            Some(RolloutError::Output)
        );
        let ok = Rollout::<Probe>::trusted_native_from_seed(
            "demo.probe",
            1,
            (),
            &pol,
            limits,
            CancelSignal::NEVER,
        )
        .unwrap();
        assert_eq!(ok.receipt().unwrap().json(), "{\"Scalar64\":1.5}");
    }

    #[cfg(feature = "viewport")]
    #[test]
    fn non_finite_controls_spend_an_attempt_preserve_scene_and_respect_budget() {
        use lupum::viewport::{
            Action, ControlBinding, ControlBindings, MeshSource, SceneFrame, SeedViewport,
            Telemetry, TelemetryValue, ViewExtractor, ViewportControl,
        };

        fn view(
            source: Presentation<'_, Probe>,
            request: &ViewRequest,
            ctx: &mut StepContext<'_>,
        ) -> Result<SceneFrame, ()> {
            request.require_default_framing().map_err(|_| ())?;
            ctx.work().charge(1).map_err(|_| ())?;
            let state = match source {
                Presentation::Committed(s) => *s,
                Presentation::Pending { delta, .. } => *delta,
                Presentation::Refused { current, .. } => *current,
            };
            let mut frame = SceneBuilder::new(MeshSource::Screen);
            frame
                .add_telemetry(Telemetry {
                    name: "state".into(),
                    unit: "1".into(),
                    lane: None,
                    value: TelemetryValue::U64(u64::from(state)),
                })
                .map_err(|_| ())?;
            frame
                .add_control(ViewportControl::Parameter {
                    name: "gain".into(),
                    unit: "1".into(),
                    range: [0.0, 10.0],
                    value: 1.0,
                })
                .map_err(|_| ())?;
            frame.build().map_err(|_| ())
        }

        let mut bindings = ControlBindings::for_view(ViewId::DEFAULT);
        bindings
            .insert(
                0,
                ControlBinding::Parameter {
                    name: "gain",
                    unit: "1",
                    range: [0.0, 10.0],
                    map: Box::new(|_| 0),
                },
            )
            .unwrap();
        let views: [(ViewId, ViewExtractor<Probe>); 1] = [(ViewId::DEFAULT, view)];
        let pol = probe_policy();
        let mut app = Rollout::trusted_native_from_seed_with_viewport(
            "demo.probe",
            1,
            (),
            &pol,
            Limits::new(4, 20, 512).unwrap(),
            SeedViewport {
                views: &views,
                bindings,
                policy: ViewportPolicy::new(1024, 8)
                    .allow_controls()
                    .verify_telemetry(|_, _| true),
            },
            CancelSignal::NEVER,
        )
        .unwrap();
        let rev = app
            .prepare("0")
            .unwrap()
            .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        assert_eq!((app.steps_left(), app.work_left()), (2, 16));
        assert!(app.displayed().is_some());

        for bad in [f64::NAN, f64::INFINITY] {
            let before_steps = app.steps_left();
            let before_work = app.work_left();
            assert_eq!(
                app.interact(&rev, 0, Action::Parameter(bad)).err(),
                Some(RolloutError::Control)
            );
            assert_eq!(app.steps_left(), before_steps - 1);
            assert_eq!(app.work_left(), before_work - 1);
            assert_eq!(app.receipt().unwrap().revision().number(), rev.number());
            assert_eq!(app.receipt().unwrap().json(), "{\"Scalar64\":1.25}");
            assert!(app.displayed().is_some());
        }

        assert_eq!((app.steps_left(), app.work_left()), (0, 14));
        assert_eq!(
            app.interact(&rev, 0, Action::Parameter(f64::NEG_INFINITY))
                .err(),
            Some(RolloutError::Budget)
        );
        assert_eq!((app.steps_left(), app.work_left()), (0, 14));
        assert_eq!(app.receipt().unwrap().revision().number(), rev.number());
        assert!(app.displayed().is_some());
    }
}
