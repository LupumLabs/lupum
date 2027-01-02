//! Checked replay, per-lane isolation and passed-first ordering.
#![cfg(feature = "rlvr")]

use core::{
    cell::Cell,
    num::{NonZeroU16, NonZeroU32, NonZeroU64},
    sync::atomic::{AtomicBool, AtomicU32, Ordering},
};
use lupum::prelude::*;
use lupum::rlvr::{
    BatchError, EpisodeError, EpisodeId, ForkGroup, ForkSpec, Transcript, ValidatedName, Verdict,
    Verifier,
};
use proptest::prelude::*;

const RUN: CancelSignal<'static> = CancelSignal::NEVER;

struct Level(i64);

impl Forkable for Level {
    type Error = &'static str;

    fn try_fork(&self) -> Result<Self, Self::Error> {
        if self.0 < 0 {
            return Err("state rejected");
        }
        Ok(Self(self.0))
    }
}

struct Pump;

impl Environment for Pump {
    type State = Level;
    type Scratch = i64;
    type Action = [i32; 2];
    type Delta = ();
    type Observation = i64;
    type Certificate = i64;
    type Refusal = u8;
    type Error = &'static str;

    fn step(
        current: &Level,
        &[flow, _]: &[i32; 2],
        scratch: &mut i64,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Self::Error> {
        ctx.work().charge(4).map_err(|_| "budget")?;
        *scratch = current.0.checked_add(i64::from(flow)).ok_or("overflow")?;
        if flow < 0 {
            return Ok(Proposal::Refused {
                reason: 1,
                observation: current.0,
            });
        }
        Ok(Proposal::Accepted {
            delta: (),
            observation: *scratch,
            certificate: current.0,
            terminal: flow == 0,
        })
    }

    fn commit(state: &mut Level, scratch: &mut i64, _: ()) {
        state.0 = *scratch;
    }
}

struct Check;

impl Verifier<Pump> for Check {
    type Memory = ();
    type Error = ();

    fn verify(
        &self,
        &[flow, score]: &[i32; 2],
        outcome: &Outcome<Pump>,
        _: &Transcript,
        _: &(),
        _: &mut lupum::rlvr::Rubric<'_>,
        ctx: &mut StepContext<'_>,
    ) -> Result<(Verdict, ()), ()> {
        ctx.work().charge(2).map_err(|_| ())?;
        let passed = match outcome {
            StepOutcome::Accepted {
                observation,
                certificate,
                ..
            } => *observation - *certificate == i64::from(flow),
            StepOutcome::Refused { .. } => false,
        };
        Verdict::new(passed, score, outcome.spent_work() + ctx.spent_work())
            .map(|verdict| (verdict, ()))
            .map_err(|_| ())
    }
}

fn base(initial: i64) -> EnvApp<Pump> {
    builder(initial).build().unwrap()
}

fn builder(initial: i64) -> EnvAppBuilder<Pump> {
    let mut app = EnvAppBuilder::new(Level(initial), 0, Limits::new(5, 40, 64).unwrap(), 2);
    app.on_admit(|_, _, ctx| ctx.work().charge(1).map_err(|_| "budget"))
        .unwrap();
    app
}

fn pair() -> ForkSpec {
    ForkSpec {
        task: ValidatedName::new("pump.v1").unwrap(),
        seed: 42,
        lanes: NonZeroU16::new(2).unwrap(),
        gate_mode: lupum::rlvr::GateMode::LatestStep,
        max_record_bytes: NonZeroU32::new(256).unwrap(),
    }
}

fn group(owner: &EnvApp<Pump>) -> ForkGroup<'_, Pump, Check> {
    ForkGroup::new(owner, pair(), &Check, -1, RUN).unwrap()
}

#[test]
fn a_terminal_lane_does_not_end_its_neighbor_or_renew_the_base_budget() {
    let mut owner = base(10);
    owner.step(&[3, 0], RUN).unwrap();
    let mut lanes = group(&owner);
    let a = [[0, 500]];
    let b = [[-1, 200], [3, 500]];
    assert_eq!(lanes.step(2, &a[0], RUN), Err(BatchError::Index(2)));
    lanes.step(0, &a[0], RUN).unwrap();
    assert_eq!(
        lanes.step(0, &b[0], RUN),
        Err(BatchError::Episode {
            lane: 0,
            cause: EpisodeError::Step(StepError::Terminal)
        })
    );
    assert!(lanes.lane(0).unwrap().app().is_terminal());
    lanes.step(1, &b[0], RUN).unwrap();
    assert_eq!(lanes.lane(1).unwrap().app().state().0, 13);
    lanes.step(1, &b[1], RUN).unwrap();
    for (index, value, steps, work) in [(0, 13, 3, 25), (1, 16, 2, 16)] {
        let app = lanes.lane(index).unwrap().app();
        assert_eq!(
            (app.state().0, app.steps_left(), app.work_left()),
            (value, steps, work)
        );
    }
    let batch = lanes.finish(&[&a, &b], RUN).unwrap();
    assert_eq!(
        (owner.state().0, owner.steps_left(), owner.work_left()),
        (13, 4, 34)
    );
    assert_eq!(batch.lane_checks(0), Some(&[][..]));
    assert_eq!(batch.lane_checks(1), Some(&[][..]));
    assert_eq!(batch.lane_checks(2), None);
    assert_eq!(batch.lanes()[1].cost_work, 14);
    assert_eq!(batch.lanes()[1].verdict.cost_work, 7);
    assert_eq!(batch.lanes()[1].transcript.steps(), 2);
    assert_eq!(batch.advantages().unwrap().total_bps, 1000);
    let shaped = batch
        .advantages_with_cost(NonZeroU64::new(7).unwrap())
        .unwrap();
    assert_eq!(shaped.total_bps, 997);
    assert_eq!(shaped.advantages[0].episode_id, EpisodeId(0));
    assert!(shaped.advantages[0].rloo_advantage > 0.0);
    assert_eq!(batch.advantages().unwrap().total_bps, 1000);
}

#[test]
fn no_partial_batch_on_truncation_substitution_or_cancellation() {
    let owner = base(10);
    let a = [[1, 400]];
    let b = [[2, 400]];
    let recorded = || {
        let mut lanes = group(&owner);
        lanes.step(0, &a[0], RUN).unwrap();
        lanes.step(1, &b[0], RUN).unwrap();
        lanes
    };
    assert_eq!(
        group(&owner).finish(&[&[], &[]], RUN).err(),
        Some(BatchError::Length(0))
    );
    assert_eq!(recorded().finish(&[&a], RUN).err(), Some(BatchError::Count));
    assert_eq!(
        recorded().finish(&[&a, &[]], RUN).err(),
        Some(BatchError::Length(1))
    );
    assert_eq!(
        recorded().finish(&[&a, &a], RUN).err(),
        Some(BatchError::Diverged(1))
    );
    let cancel = CancelSignal::new(&|| true);
    assert_eq!(
        recorded().finish(&[&a, &b], cancel).err(),
        Some(BatchError::Cancelled)
    );
    let check = recorded().finish(&[&a, &b], RUN).unwrap();
    assert_ne!(check.lanes()[0].transcript, check.lanes()[1].transcript);
}

#[test]
fn cancellation_after_one_replay_cannot_publish_a_partial_group() {
    struct Counting(AtomicU32);
    impl Verifier<Pump> for Counting {
        type Memory = ();
        type Error = ();
        fn verify(
            &self,
            action: &[i32; 2],
            outcome: &Outcome<Pump>,
            transcript: &Transcript,
            _: &(),
            rubric: &mut lupum::rlvr::Rubric<'_>,
            ctx: &mut StepContext<'_>,
        ) -> Result<(Verdict, ()), ()> {
            self.0.fetch_add(1, Ordering::Relaxed);
            Check.verify(action, outcome, transcript, &(), rubric, ctx)
        }
    }
    let owner = base(10);
    let judge = Counting(AtomicU32::new(0));
    let mut lanes = ForkGroup::new(&owner, pair(), &judge, 0, RUN).unwrap();
    let log = [[1, 1]];
    for lane in 0..2 {
        lanes.step(lane, &log[0], RUN).unwrap();
    }
    // Let the first replay pass its final verifier checkpoint.
    let complete = AtomicBool::new(false);
    let stop = || judge.0.load(Ordering::Relaxed) == 3 && complete.swap(true, Ordering::Relaxed);
    let result = lanes.finish(&[&log, &log], CancelSignal::new(&stop));
    assert_eq!(result.err(), Some(BatchError::Cancelled));
    assert_eq!(judge.0.load(Ordering::Relaxed), 3);
}

#[test]
fn matching_actions_and_solver_output_cannot_hide_a_different_judgement() {
    struct Drifting(Cell<i32>);
    impl Verifier<Pump> for Drifting {
        type Memory = ();
        type Error = ();
        fn verify(
            &self,
            _: &[i32; 2],
            outcome: &Outcome<Pump>,
            _: &Transcript,
            _: &(),
            _: &mut lupum::rlvr::Rubric<'_>,
            _: &mut StepContext<'_>,
        ) -> Result<(Verdict, ()), ()> {
            let reward = self.0.replace(self.0.get() + 1);
            Verdict::new(true, reward, outcome.spent_work())
                .map(|verdict| (verdict, ()))
                .map_err(|_| ())
        }
    }
    let owner = base(10);
    let judge = Drifting(Cell::new(0));
    let mut lanes = ForkGroup::new(&owner, pair(), &judge, 0, RUN).unwrap();
    let log = [[1, 1]];
    for lane in 0..2 {
        lanes.step(lane, &log[0], RUN).unwrap();
    }
    assert_eq!(
        lanes.finish(&[&log, &log], RUN).err(),
        Some(BatchError::Diverged(0))
    );
}

#[test]
fn infrastructure_errors_never_enter_the_action_log() {
    let owner = base(5);
    let mut lanes = group(&owner);
    assert!(matches!(
        lanes.step(1, &[5, 12000], RUN),
        Err(BatchError::Episode {
            lane: 1,
            cause: EpisodeError::Verification(_)
        })
    ));
    assert_eq!(lanes.lane(1).unwrap().app().work_left(), 31);
    assert_eq!(lanes.lane(1).unwrap().app().state().0, 5);
    let actions = [[2, 1000]];
    for i in [1, 0] {
        lanes.step(i, &actions[0], RUN).unwrap();
    }
    let batch = lanes.finish(&[&actions, &actions], RUN).unwrap();
    assert_eq!(batch.lanes()[0], batch.lanes()[1]);
}

#[test]
fn invalid_or_interrupted_forks_never_escape() {
    let error = ForkGroup::new(&base(-1), pair(), &Check, 0, RUN)
        .err()
        .unwrap();
    assert_eq!(
        error,
        BatchError::Fork {
            lane: 0,
            cause: StepError::Environment("state rejected")
        }
    );
    assert!(format!("{error:?}").contains("state rejected"));
    let mut app = base(1);
    let blocked =
        ForkGroup::new_with_factory(&app, pair(), &Check, |_| Err("pool unavailable"), RUN)
            .err()
            .unwrap();
    assert!(format!("{blocked:?}").contains("pool unavailable"));
    let probes = AtomicU32::new(0);
    let stop = || probes.fetch_add(1, Ordering::Relaxed) >= 4;
    assert_eq!(
        ForkGroup::new_with_factory(&app, pair(), &Check, |_| Ok(0), CancelSignal::new(&stop))
            .err(),
        Some(BatchError::Cancelled)
    );
    app.step(&[0, 0], RUN).unwrap();
    assert!(matches!(
        ForkGroup::new_with_factory(&app, pair(), &Check, |_| panic!("terminal base"), RUN),
        Err(BatchError::Fork {
            cause: StepError::Terminal,
            ..
        })
    ));
    let mut invalid = builder(1);
    invalid.on_verify(|_, _| Ok(VerifyAction::Keep)).unwrap();
    assert!(invalid.on_verify(|_, _| Ok(VerifyAction::Keep)).is_err());
    assert_eq!(invalid.build().err(), Some(ScheduleError::Full));
}

#[cfg(feature = "viewport")]
#[test]
fn a_viewer_can_request_one_lane_without_changing_the_replay() {
    use lupum::{Presentation, viewport::*};
    let mut owner = builder(8);
    owner
        .add_view(ViewId::DEFAULT, |source, _, ctx| {
            let Presentation::Committed(level) = source else {
                return Err("preview");
            };
            ctx.work().charge(3).map_err(|_| "viewer")?;
            let mut frame = SceneFrame::from_mesh(Mesh::new(
                PrimitiveTopology::TriangleList,
                Box::new([
                    Vec3::ZERO,
                    Vec3::new(1.0, 0.0, 0.0),
                    Vec3::new(0.0, 1.0, 0.0),
                ]),
            ));
            frame.controls = Box::new([ViewportControl::Timeline {
                time_base: None,
                frames: level.0 as u32,
                saved_times: Box::new([]),
            }]);
            Ok(frame)
        })
        .unwrap();
    let owner = owner.build().unwrap();
    let mut lanes = group(&owner);
    let log = [[3, 1000]];
    lanes.step(0, &log[0], RUN).unwrap();
    lanes.step(1, &log[0], RUN).unwrap();
    let mut credits = 5;
    assert!(matches!(
        lanes.present(2, &ViewRequest::default(), &mut credits, RUN),
        Err(BatchError::Index(2))
    ));
    let frame = lanes
        .present(0, &ViewRequest::default(), &mut credits, RUN)
        .unwrap();
    assert!(matches!(
        frame.controls[0],
        ViewportControl::Timeline { frames: 11, .. }
    ));
    assert_eq!(credits, 0);
    assert_eq!(lanes.lane(0).unwrap().app().work_left(), 31);
    let batch = lanes.finish(&[&log, &log], RUN).unwrap();
    assert_eq!(batch.lanes()[0], batch.lanes()[1]);
}

proptest! {
    #[test]
    fn hard_gates_survive_signed_scores_and_costs(
        pass in -10000..=10000i32, fail in -10000..=10000i32,
        unit in 1..=20u64, first in any::<bool>()
    ) {
        let owner = base(0);
        let mut lanes = group(&owner);
        let a = [[2, 0], [3, pass]];
        let b = [[-1, fail]];
        if first {
            lanes.step(1, &b[0], RUN).unwrap();
        }
        for action in &a {
            lanes.step(0, action, RUN).unwrap();
        }
        if !first {
            lanes.step(1, &b[0], RUN).unwrap();
        }
        let batch = lanes.finish(&[&a, &b], RUN).unwrap();
        let raw = batch.advantages().unwrap();
        if pass > fail {
            prop_assert_eq!(raw.total_bps, i128::from(pass + fail));
        }
        let shaped = batch.advantages_with_cost(NonZeroU64::new(unit).unwrap()).unwrap();
        for report in [raw, shaped] {
            let pair = report.advantages;
            prop_assert!(pair[0].reward > pair[1].reward);
            prop_assert!(pair[0].centered_advantage > 0.0);
            prop_assert!(pair[1].rloo_advantage < 0.0);
        }
    }
}

#[test]
fn batch_diagnostics_retain_the_typed_leaf_and_lane() {
    use core::error::Error;
    use lupum::Exhausted;
    let error: BatchError<Exhausted, Exhausted, Exhausted> = BatchError::Episode {
        lane: 7,
        cause: EpisodeError::Verification(StepError::Environment(Exhausted)),
    };
    assert!(error.to_string().contains("lane 7"));
    assert!(error.to_string().contains(&Exhausted.to_string()));
    let cause = error.source().unwrap().source().unwrap().source().unwrap();
    assert!(cause.is::<Exhausted>());
    assert!(cause.source().is_none());
}

#[test]
fn forked_stages_share_storage_and_preserve_metering() {
    let base = base(10);
    let allocations = allocation_counter::measure(|| {
        for _ in 0..16 {
            let mut lane = base.branch(0).unwrap();
            let result = lane.step(&[3, 1], RUN).unwrap();
            assert_eq!((lane.state().0, result.spent_work()), (13, 5));
        }
    });
    assert_eq!((allocations.count_total, allocations.bytes_total), (0, 0));
    assert_eq!((base.state().0, base.work_left()), (10, 40));
}

#[test]
fn an_advanced_episode_can_branch_with_its_schedule_and_remaining_allowance() {
    let spec = pair();
    let mut episode = lupum::rlvr::Episode::new(
        base(10),
        &spec.task,
        spec.seed,
        &Check,
        spec.max_record_bytes,
    );
    episode.step(&[3, 1], RUN).unwrap();
    let parent = episode.app();
    let remaining = parent.work_left();
    let child = parent.branch(-1).unwrap();
    assert_eq!(child.state().0, 13);
    assert_eq!(child.steps_left(), 4);
    assert_eq!(child.work_left(), remaining);
    assert_eq!(child.max_bytes(), 64);
    let mut lanes = group(&child);
    lanes.step(0, &[2, 1], RUN).unwrap();
    let advanced = lanes.lane(0).unwrap().app();
    assert_eq!(advanced.state().0, 15);
    let mut next = advanced.branch(-1).unwrap();
    assert_eq!(next.step(&[1, 0], RUN).unwrap().spent_work(), 5);
    assert_eq!((next.state().0, next.steps_left()), (16, 2));
    assert_eq!((parent.state().0, parent.work_left()), (13, remaining));
    assert_eq!(episode.transcript().steps(), 1);
}

#[test]
fn aggregate_gating_and_fresh_memory_are_replayed_per_lane() {
    use lupum::rlvr::{GateMode, GateOp, Rubric, TelemetryValue::U64};

    struct Count;
    impl Verifier<Pump> for Count {
        type Memory = u64;
        type Error = ();
        fn verify(
            &self,
            _: &[i32; 2],
            outcome: &Outcome<Pump>,
            prefix: &Transcript,
            count: &u64,
            checks: &mut Rubric<'_>,
            _: &mut StepContext<'_>,
        ) -> Result<(Verdict, u64), ()> {
            let next = count + 1;
            assert_eq!(prefix.steps(), next);
            let passed = checks
                .check("progress", GateOp::Greater, U64(next), U64(1), true)
                .unwrap();
            Ok((
                Verdict::new(passed, 100, outcome.spent_work()).unwrap(),
                next,
            ))
        }
    }

    let owner = base(0);
    for gate_mode in [GateMode::AllSteps, GateMode::LatestStep] {
        let spec = ForkSpec {
            gate_mode,
            ..pair()
        };
        let mut group = ForkGroup::new(&owner, spec, &Count, 0, RUN).unwrap();
        let log = [[-1, 10], [1, 10]];
        for action in &log {
            for lane in 0..2 {
                group.step(lane, action, RUN).unwrap();
            }
        }
        let batch = group.finish(&[&log, &log], RUN).unwrap();
        for (lane, score) in batch.lanes().iter().enumerate() {
            let checks = batch.lane_checks(lane as u16).unwrap();
            assert_eq!(checks.len(), 1);
            assert_eq!(checks[0].id, "progress");
            assert_eq!(checks[0].measured, U64(2));
            assert!(checks[0].passed);
            assert_eq!(score.summary.first_failure_step(), Some(1));
            assert_eq!(score.summary.refused(), 1);
            assert!(!score.summary.all_passed());
            assert_eq!(score.verdict.passed, gate_mode == GateMode::LatestStep);
            assert_eq!(score.transcript.gate_mask(), 1);
        }
    }
}

#[test]
fn cancellation_during_the_last_memory_initializer_releases_the_lane() {
    static STOP: AtomicBool = AtomicBool::new(false);
    static RELEASED: AtomicBool = AtomicBool::new(false);
    struct Memory;
    impl Default for Memory {
        fn default() -> Self {
            STOP.store(true, Ordering::Relaxed);
            Self
        }
    }
    impl Drop for Memory {
        fn drop(&mut self) {
            RELEASED.store(true, Ordering::Relaxed);
        }
    }
    struct Judge;
    impl Verifier<Pump> for Judge {
        type Memory = Memory;
        type Error = ();

        fn verify(
            &self,
            _: &[i32; 2],
            _: &Outcome<Pump>,
            _: &Transcript,
            _: &Memory,
            _: &mut lupum::rlvr::Rubric<'_>,
            _: &mut StepContext<'_>,
        ) -> Result<(Verdict, Memory), ()> {
            unreachable!()
        }
    }
    let spec = ForkSpec {
        lanes: NonZeroU16::MIN,
        ..pair()
    };
    let owner = base(1);
    let cancel = CancelSignal::new(&|| STOP.load(Ordering::Relaxed));
    let group = ForkGroup::new(&owner, spec, &Judge, -1, cancel);
    assert!(matches!(group, Err(BatchError::Cancelled)));
    assert!(RELEASED.load(Ordering::Relaxed));
}

#[test]
fn replay_retains_only_the_final_checks_of_each_lane() {
    use lupum::rlvr::{GateOp, Rubric, TelemetryValue::I64};
    struct Audit;
    impl Verifier<Pump> for Audit {
        type Memory = ();
        type Error = ();
        fn verify(
            &self,
            action: &[i32; 2],
            result: &Outcome<Pump>,
            _: &Transcript,
            _: &(),
            checks: &mut Rubric<'_>,
            _: &mut StepContext<'_>,
        ) -> Result<(Verdict, ()), ()> {
            for (id, value) in ["amount", "reward"].into_iter().zip(action) {
                if *value != 0 {
                    checks
                        .check(id, GateOp::Greater, I64(i64::from(*value)), I64(0), false)
                        .unwrap();
                }
            }
            Ok((Verdict::new(true, 0, result.spent_work()).unwrap(), ()))
        }
    }
    let owner = base(0);
    let spec = ForkSpec {
        lanes: NonZeroU16::new(4).unwrap(),
        ..pair()
    };
    let mut lanes = ForkGroup::new(&owner, spec, &Audit, 0, RUN).unwrap();
    let logs = [
        [[2, 1], [0, 0]],
        [[3, 6], [-1, 8]],
        [[1, 3], [0, 0]],
        [[2, 2], [5, 0]],
    ];
    for (lane, actions) in logs.iter().enumerate() {
        for action in actions {
            lanes.step(lane as u16, action, RUN).unwrap();
        }
    }
    let batch = lanes
        .finish(&logs.each_ref().map(|log| log.as_slice()), RUN)
        .unwrap();
    for (lane, values) in [(0, &[][..]), (1, &[-1, 8][..]), (2, &[][..]), (3, &[5][..])] {
        let checks = batch.lane_checks(lane).unwrap();
        assert!(
            checks
                .iter()
                .map(|c| c.measured)
                .eq(values.iter().copied().map(I64))
        );
    }
    assert_eq!(batch.lane_checks(u16::MAX), None);
}
