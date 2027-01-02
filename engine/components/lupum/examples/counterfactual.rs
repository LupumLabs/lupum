//! Compare two reservoir gate plans under one deterministic storm.
//! Units are thousand cubic metres per hour. A fixed stress tariff reproduces
//! the work scale of a large 3D solver without claiming its CPU cost.
#![no_std]
#![forbid(unsafe_code)]

use core::{
    convert::Infallible,
    num::{NonZeroU16, NonZeroU32},
};
use lupum::{
    CancelSignal, EnvApp, EnvAppBuilder, Environment, Exhausted, Forkable, Limits, Outcome,
    Proposal, StepContext, StepOutcome,
    rlvr::{
        BatchError, Canonical, Encoder, EpisodeBatch, ForkGroup, ForkSpec, GateError, GateMode,
        GateOp, Rubric, TelemetryValue::U64, Transcript, ValidatedName, Verdict, Verifier,
    },
};

/// Fixed policy horizon. One forecast point per decision.
pub const HOURS: usize = 8;
const STORM: [u32; HOURS] = [40, 80, 140, 180, 140, 80, 40, 20];
const INITIAL: u32 = 500;
const CAPACITY: u32 = 800;
const GATE: u32 = 200;
const SOLVE: u64 = 592_000_000;
const CHECK: u64 = 16;
const INCOMPLETE: (bool, i32) = (false, -10_000);
const CREDITS: u64 = (SOLVE + CHECK + 2) * HOURS as u64; // attempt + one record KiB

fn inflow(seed: u64, hour: u8) -> u32 {
    // Each hour owns three bits of the seed.
    STORM[usize::from(hour)] + ((seed >> (3 * hour)) & 7) as u32
}

/// Requested controlled outflow. The gate can pass at most 200 per hour.
#[derive(Clone, Copy)]
pub struct Release(pub u32);

impl Canonical for Release {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.field(&self.0);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Balance {
    hour: u8,
    stored: u32,
    delivered: u32,
    spilled: u32,
}

impl Default for Balance {
    fn default() -> Self {
        Self {
            hour: 0,
            stored: INITIAL,
            delivered: 0,
            spilled: 0,
        }
    }
}

impl Canonical for Balance {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.field(&self.hour);
        out.field(&self.stored);
        out.field(&self.delivered);
        out.field(&self.spilled);
    }
}

struct Reservoir {
    seed: u64,
    balance: Balance,
}

impl Forkable for Reservoir {
    type Error = Infallible;

    fn try_fork(&self) -> Result<Self, Self::Error> {
        Ok(Self {
            seed: self.seed,
            balance: self.balance,
        })
    }
}

#[derive(Debug)]
struct Flow {
    prior: Balance,
    rain: u32,
    overflow: u32,
}

impl Canonical for Flow {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.field(&self.prior);
        out.field(&self.rain);
        out.field(&self.overflow);
    }
}

#[derive(Debug)]
enum Refusal {
    Gate,
    Supply,
}

impl Canonical for Refusal {
    fn encode(&self, out: &mut Encoder<'_, '_>) {
        out.field(&match self {
            Self::Gate => 0u8,
            Self::Supply => 1,
        });
    }
}

struct Dispatch;

impl Environment for Dispatch {
    type State = Reservoir;
    type Scratch = ();
    type Action = Release;
    type Delta = Balance;
    type Observation = Balance;
    type Certificate = Flow;
    type Refusal = Refusal;
    type Error = Exhausted;

    fn step(
        state: &Reservoir,
        &Release(request): &Release,
        _: &mut (),
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, Exhausted> {
        let prior = state.balance;
        let rain = inflow(state.seed, prior.hour);
        let available = prior.stored + rain;
        if request > GATE || request > available {
            return Ok(Proposal::Refused {
                reason: if request > GATE {
                    Refusal::Gate
                } else {
                    Refusal::Supply
                },
                observation: prior,
            });
        }
        ctx.work().charge(SOLVE)?;
        let remaining = available - request;
        let overflow = remaining.saturating_sub(CAPACITY);
        let next = Balance {
            hour: prior.hour + 1,
            stored: remaining.min(CAPACITY),
            delivered: prior.delivered + request,
            spilled: prior.spilled + overflow,
        };
        Ok(Proposal::Accepted {
            delta: next,
            observation: next,
            certificate: Flow {
                prior,
                rain,
                overflow,
            },
            terminal: usize::from(next.hour) == HOURS,
        })
    }

    fn commit(state: &mut Reservoir, _: &mut (), balance: Balance) {
        state.balance = balance;
    }
}

/// Indeterminate evidence never becomes a reward.
#[derive(Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum CheckError {
    /// An invalid terminal comparison.
    Gate(GateError),
    /// Inconsistent forecast or water balance.
    Evidence,
    /// Verification did not fit the meter.
    Budget,
    /// The reward formula violated its declared range.
    Score,
}

struct WaterAudit;

fn balanced(seed: u64, b: Balance) -> bool {
    if usize::from(b.hour) > HOURS || b.stored > CAPACITY || b.delivered > GATE * u32::from(b.hour)
    {
        return false;
    }
    let received = INITIAL + (0..b.hour).map(|t| inflow(seed, t)).sum::<u32>();
    u64::from(received) == u64::from(b.stored) + u64::from(b.spilled) + u64::from(b.delivered)
}

impl Verifier<Dispatch> for WaterAudit {
    type Memory = Balance;
    type Error = CheckError;

    fn verify(
        &self,
        &Release(request): &Release,
        outcome: &Outcome<Dispatch>,
        transcript: &Transcript,
        memory: &Balance,
        rubric: &mut Rubric<'_>,
        ctx: &mut StepContext<'_>,
    ) -> Result<(Verdict, Balance), CheckError> {
        ctx.work().charge(CHECK).map_err(|_| CheckError::Budget)?;
        let cost = outcome
            .spent_work()
            .checked_add(ctx.spent_work())
            .ok_or(CheckError::Budget)?;
        let seed = transcript.seed();
        let (next, (passed, score)) = match outcome {
            StepOutcome::Refused {
                reason,
                observation: b,
                ..
            } => {
                if b != memory
                    || u64::from(b.hour) >= transcript.steps()
                    || !balanced(seed, *b)
                    || usize::from(b.hour) >= HOURS
                    || !match reason {
                        Refusal::Gate => request > GATE,
                        Refusal::Supply => {
                            request <= GATE && request > b.stored + inflow(seed, b.hour)
                        }
                    }
                {
                    return Err(CheckError::Evidence);
                }
                (*memory, INCOMPLETE)
            }
            StepOutcome::Accepted {
                observation: b,
                certificate: flow,
                terminal,
                ..
            } => {
                let a = flow.prior;
                // Check the cumulative water balance independently of the solver's
                // capacity clamp. Only a full reservoir can spill.
                if a != *memory
                    || u64::from(b.hour) > transcript.steps()
                    || !balanced(seed, a)
                    || !balanced(seed, *b)
                    || usize::from(a.hour) >= HOURS
                    || b.hour != a.hour + 1
                    || flow.rain != inflow(seed, a.hour)
                    || request > GATE
                    || b.delivered != a.delivered + request
                    || b.spilled.checked_sub(a.spilled) != Some(flow.overflow)
                    || (flow.overflow > 0 && b.stored != CAPACITY)
                    || *terminal != (usize::from(b.hour) == HOURS)
                {
                    return Err(CheckError::Evidence);
                }
                // The last verdict scores the whole lane. A refusal consumes
                // an attempt without advancing the storm, even if retried.
                let result = if *terminal {
                    let distance = b.stored.abs_diff(INITIAL);
                    let dry = rubric
                        .check(
                            "no_spill",
                            GateOp::Equal,
                            U64(u64::from(b.spilled)),
                            U64(0),
                            true,
                        )
                        .map_err(CheckError::Gate)?;
                    let target = rubric
                        .check(
                            "target_storage",
                            GateOp::AtMost,
                            U64(u64::from(distance)),
                            U64(60),
                            true,
                        )
                        .map_err(CheckError::Gate)?;
                    (dry && target, 10_000 - 20 * distance as i32)
                } else {
                    INCOMPLETE
                };
                (*b, result)
            }
        };
        Verdict::new(passed, score, cost)
            .map(|verdict| (verdict, next))
            .map_err(|_| CheckError::Score)
    }
}

/// Failure of the whole comparison, including the failing lane when known.
pub type ComparisonError = BatchError<Infallible, Exhausted, CheckError>;

fn base(seed: u64) -> EnvApp<Dispatch> {
    EnvAppBuilder::new(
        Reservoir {
            seed,
            balance: Balance::default(),
        },
        (),
        Limits::new(HOURS as u64, CREDITS, 512).expect("positive fixed limits"),
        0,
    )
    .build()
    .expect("empty schedule")
}

fn pair<'a>(
    owner: &'a EnvApp<Dispatch>,
    cancel: CancelSignal<'_>,
) -> Result<ForkGroup<'a, Dispatch, WaterAudit>, ComparisonError> {
    let spec = ForkSpec {
        task: ValidatedName::new("storm.v2").expect("fixed task name"),
        seed: owner.state().seed,
        lanes: NonZeroU16::new(2).unwrap(),
        gate_mode: GateMode::LatestStep,
        max_record_bytes: NonZeroU32::new(512).unwrap(),
    };
    ForkGroup::new(owner, spec, &WaterAudit, (), cancel)
}

/// Train in lockstep and replay lane by lane. A failed replay returns no scores.
/// Call `advantages()` on the result for lupo's centered and RLOO advantages.
pub fn compare(
    seed: u64,
    baseline: &[Release; HOURS],
    treatment: &[Release; HOURS],
    cancel: CancelSignal<'_>,
) -> Result<EpisodeBatch, ComparisonError> {
    let initial = base(seed);
    let mut group = pair(&initial, cancel)?;
    for (a, b) in baseline.iter().zip(treatment) {
        group.step(0, a, cancel)?;
        group.step(1, b, cancel)?;
    }
    group.finish(&[baseline, treatment], cancel)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use core::num::NonZeroU64;
    use proptest::prelude::*;

    const RUN: CancelSignal<'static> = CancelSignal::NEVER;
    const HOLD: [Release; HOURS] = [Release(50); HOURS];
    const DRAIN: [Release; HOURS] = [Release(90); HOURS];

    #[test]
    fn two_plans_cross_u32_and_replay_with_identical_rewards_and_digests() {
        let batch = compare(0, &HOLD, &DRAIN, RUN).unwrap();
        let rerun = compare(0, &HOLD, &DRAIN, RUN).unwrap();
        assert_eq!(batch.lanes(), rerun.lanes());
        let [a, b] = batch.lanes() else {
            unreachable!()
        };
        assert_ne!(a.transcript.digest(), b.transcript.digest());
        assert!(!a.verdict.passed);
        assert!(b.verdict.passed);
        assert_eq!(a.transcript.gate_mask(), 0);
        assert_eq!(b.transcript.gate_mask(), 0b11);
        for lane in [0, 1] {
            let checks = batch.lane_checks(lane).unwrap();
            assert_eq!(checks, rerun.lane_checks(lane).unwrap());
            let [spill, target] = checks else {
                unreachable!()
            };
            assert_eq!((spill.id, target.id), ("no_spill", "target_storage"));
            assert_eq!(target.measured, U64(if lane == 0 { 260 } else { 0 }));
            assert_eq!(spill.passed && target.passed, lane == 1);
        }
        assert_eq!(b.summary.passed_steps(), 1);
        assert!(!b.summary.all_passed());
        assert_eq!(b.verdict.score_bps(), 10_000);
        for lane in batch.lanes() {
            assert_eq!(lane.transcript.steps(), HOURS as u64);
            assert_eq!(lane.cost_work, HOURS as u64 * (SOLVE + CHECK));
            assert!(lane.cost_work > u64::from(u32::MAX));
            assert!(lane.cost_work - lane.verdict.cost_work <= u64::from(u32::MAX));
        }
        let report = batch.advantages().unwrap();
        assert_eq!(report, rerun.advantages().unwrap());
        let [control, treatment] = report.advantages.as_slice() else {
            unreachable!()
        };
        assert!(control.centered_advantage < 0.0);
        assert!(treatment.centered_advantage > 0.0);
        assert_eq!(treatment.rloo_advantage, treatment.reward - control.reward);
        let shaped = batch
            .advantages_with_cost(NonZeroU64::new(SOLVE).unwrap())
            .unwrap();
        assert_eq!(shaped.total_bps, report.total_bps - 16);
        std::println!(
            "8 steps per lane, {} recorded work, {CREDITS} total credits per lane, centered [{}, {}], RLOO [{}, {}]",
            a.cost_work,
            control.centered_advantage,
            treatment.centered_advantage,
            control.rloo_advantage,
            treatment.rloo_advantage
        );
    }

    #[test]
    fn training_and_terminal_rubrics_allocate_nothing() {
        let owner = base(0);
        let mut lanes = pair(&owner, RUN).unwrap();
        let allocations = allocation_counter::measure(|| {
            for (a, b) in HOLD.iter().zip(&DRAIN) {
                lanes.step(0, a, RUN).unwrap();
                lanes.step(1, b, RUN).unwrap();
            }
        });
        assert_eq!((allocations.count_total, allocations.bytes_total), (0, 0));
        for id in 0..2 {
            let lane = lanes.lane(id).unwrap();
            assert_eq!(lane.checks().len(), 2);
            assert_eq!(*lane.memory(), lane.app().state().balance);
        }
    }

    #[test]
    fn refusing_seven_hours_cannot_beat_a_completed_storm_that_spilled() {
        let mut skip = [Release(201); HOURS];
        skip[7] = Release(40);
        let batch = compare(0, &HOLD, &skip, RUN).unwrap();
        let [complete, incomplete] = batch.lanes() else {
            unreachable!()
        };
        assert!(!complete.verdict.passed && !incomplete.verdict.passed);
        assert_eq!(complete.verdict.score_bps(), 4800);
        assert_eq!(incomplete.verdict.score_bps(), -10_000);
        assert_eq!(incomplete.summary.refused(), 7);
        assert_eq!(incomplete.summary.accepted(), 1);
        let report = batch.advantages().unwrap();
        assert!(report.advantages[1].centered_advantage < 0.0);
        assert!(report.advantages[1].rloo_advantage < 0.0);
    }

    #[test]
    fn a_different_feasible_path_to_the_same_final_balance_invalidates_the_pair() {
        let owner = base(7);
        let mut lanes = pair(&owner, RUN).unwrap();
        for (a, b) in HOLD.iter().zip(&DRAIN) {
            lanes.step(1, b, RUN).unwrap();
            lanes.step(0, a, RUN).unwrap();
        }
        for id in 0..2 {
            let app = lanes.lane(id).unwrap().app();
            assert!(app.is_terminal());
            assert_eq!(app.work_left(), 0);
        }
        let mut replaced = DRAIN;
        replaced[3] = Release(89);
        replaced[4] = Release(91);
        // Same final storage, different decisions.
        assert_eq!(
            lanes.finish(&[&HOLD, &replaced], RUN).err(),
            Some(BatchError::Diverged(1))
        );
        assert_eq!(owner.state().balance.hour, 0);
        assert_eq!(owner.work_left(), CREDITS);
    }

    #[test]
    fn refusal_cannot_leak_work_or_advance_the_forecast() {
        let owner = base(0);
        let mut lanes = pair(&owner, RUN).unwrap();
        for (id, release) in [GATE + 1, u32::MAX].into_iter().enumerate() {
            let result = lanes.step(id as u16, &Release(release), RUN).unwrap();
            assert!(matches!(
                result,
                StepOutcome::Refused {
                    reason: Refusal::Gate,
                    ..
                }
            ));
            let episode = lanes.lane(id as u16).unwrap();
            assert_eq!(episode.app().state().balance, owner.state().balance);
            assert_eq!(*episode.memory(), Balance::default());
            assert_eq!(episode.app().work_left(), CREDITS - CHECK - 2);
            assert!(!episode.latest().unwrap().passed);
        }
    }

    #[test]
    fn a_dry_gate_can_retry_the_same_hour_at_a_lower_rate() {
        let owner = base(0);
        let mut lanes = pair(&owner, RUN).unwrap();
        for _ in 0..5 {
            assert!(matches!(
                lanes.step(0, &Release(GATE), RUN),
                Ok(StepOutcome::Accepted { .. })
            ));
        }
        let result = lanes.step(0, &Release(GATE), RUN).unwrap();
        assert!(matches!(
            result,
            StepOutcome::Refused {
                reason: Refusal::Supply,
                observation: Balance {
                    hour: 5,
                    stored: 80,
                    ..
                },
                ..
            }
        ));
        let result = lanes.step(0, &Release(160), RUN).unwrap();
        assert!(matches!(
            result,
            StepOutcome::Accepted {
                observation: Balance {
                    hour: 6,
                    stored: 0,
                    ..
                },
                ..
            }
        ));
    }

    proptest! {
        #[test]
        fn any_lost_hour_precludes_a_terminal_reward(
            seed in any::<u64>(),
            missed in 0usize..HOURS,
            request in GATE + 1..=u32::MAX,
        ) {
            let mut disrupted = DRAIN;
            disrupted[missed] = Release(request);
            let batch = compare(seed, &DRAIN, &disrupted, RUN).unwrap();
            prop_assert!(batch.lanes()[0].verdict.passed);
            prop_assert!(!batch.lanes()[1].verdict.passed);
            prop_assert_eq!(batch.lanes()[1].verdict.score_bps(), -10_000);
        }

        #[test]
        fn identical_treatments_replay_to_zero_advantage(
            seed in any::<u64>(),
            plan in prop::array::uniform8(prop_oneof![0..=GATE, any::<u32>()]),
        ) {
            let actions = plan.map(Release);
            let batch = compare(seed, &actions, &actions, RUN).unwrap();
            prop_assert_eq!(batch.lanes()[0], batch.lanes()[1]);
            let report = batch.advantages().unwrap();
            for advantage in &report.advantages {
                prop_assert_eq!(advantage.centered_advantage, 0.0);
                prop_assert_eq!(advantage.rloo_advantage, 0.0);
            }
        }
    }
}
