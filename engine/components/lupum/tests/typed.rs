//! The judge operates entirely on typed outcomes.
#![cfg(feature = "rlvr")]

use core::{
    num::NonZeroU32,
    sync::atomic::{AtomicBool, Ordering},
};
use lupum::prelude::*;
use lupum::rlvr::{
    Canonical, Encoder, Episode, EpisodeError, InvalidScore, Transcript, ValidatedName, Verdict,
    Verifier, VerifierSession,
};
use proptest::prelude::*;

const RUN: CancelSignal<'static> = CancelSignal::NEVER;

struct Counter;
struct Advance(u32, f64);

impl Canonical for Advance {
    fn encode(&self, out: &mut Encoder) {
        out.field(&self.0);
        out.field(&self.1);
    }
}

impl Environment for Counter {
    type State = u32;
    type Scratch = u32;
    type Action = Advance;
    type Delta = ();
    type Observation = u32;
    type Certificate = u32;
    type Refusal = u8;
    type Error = ();

    fn step(
        current: &u32,
        amount: &Advance,
        scratch: &mut u32,
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, ()> {
        ctx.work().charge(4).map_err(|_| ())?;
        *scratch = current.checked_add(amount.0).ok_or(())?;
        if amount.0 > 8 {
            Ok(Proposal::Refused {
                reason: 1,
                observation: *current,
            })
        } else {
            Ok(Proposal::accept((), *scratch, *current))
        }
    }

    fn commit(state: &mut u32, scratch: &mut u32, _: ()) {
        *state = *scratch;
    }
}

struct Judge {
    score: i32,
    cost: u64,
}

const JUDGE: Judge = Judge {
    score: 9500,
    cost: 6,
};

impl Verifier<Counter> for Judge {
    type Memory = ();
    type Error = &'static str;

    fn verify(
        &self,
        action: &Advance,
        outcome: &Outcome<Counter>,
        transcript: &Transcript,
        _: &(),
        _: &mut lupum::rlvr::Rubric<'_>,
        ctx: &mut StepContext<'_>,
    ) -> Result<(Verdict, ()), Self::Error> {
        ctx.work().charge(2).map_err(|_| "credits")?;
        assert!(transcript.steps() > 0);
        assert_eq!(outcome.spent_work() + ctx.spent_work(), 6);
        if action.0 == 7 {
            return Err("missing evidence");
        }
        let passed = match outcome {
            StepOutcome::Accepted {
                observation,
                certificate,
                ..
            } => certificate.checked_add(action.0) == Some(*observation),
            StepOutcome::Refused { reason, .. } => {
                assert_eq!(*reason, 1);
                false
            }
        };
        Verdict::new(passed, self.score, self.cost)
            .map(|verdict| (verdict, ()))
            .map_err(|_| "score")
    }
}

fn run<'a>(
    judge: &'a Judge,
    name: &str,
    seed: u64,
    work: u64,
    bytes: u32,
) -> Episode<'a, Counter, Judge> {
    Episode::new(
        EnvAppBuilder::new(0, 0, Limits::new(12, work, 1).unwrap(), 0)
            .build()
            .unwrap(),
        &ValidatedName::new(name).unwrap(),
        seed,
        judge,
        NonZeroU32::new(bytes).unwrap(),
    )
}

#[test]
fn direct_verification_charges_only_recording_and_judging() {
    let task = ValidatedName::new("count").unwrap();
    let mut session = VerifierSession::new(&task, 8, &JUDGE, NonZeroU32::MAX);
    let action = Advance(9, 0.0);
    let refusal = StepOutcome::Refused {
        reason: 1,
        observation: 0,
        spent_work: 4,
    };
    let mut credits = 3;
    let mut verify = |credits: &mut u64, cancel| session.verify(&action, &refusal, credits, cancel);
    assert_eq!(
        verify(&mut credits, CancelSignal::new(&|| true)),
        Err(EpisodeError::Step(StepError::Cancelled))
    );
    assert_eq!(credits, 3);
    assert_eq!(
        verify(&mut 1, RUN),
        Err(EpisodeError::Verification(StepError::Budget))
    );
    let verdict = verify(&mut credits, RUN).unwrap();
    assert_eq!(credits, 0);
    assert_eq!(verdict, Verdict::new(false, 9500, 6).unwrap());
    assert_eq!(session.transcript().steps(), 1);
    let mut episode = run(&JUDGE, "count", 8, 30, 128);
    episode.step(&action, RUN).unwrap();
    assert_eq!(session.transcript(), episode.transcript());
}

#[test]
fn refusals_are_scored_without_publishing_prepared_state() {
    let mut episode = run(&JUDGE, "count", 8, 30, 128);
    episode.step(&Advance(3, 0.0), RUN).unwrap();
    assert!(episode.latest().unwrap().passed);
    let first = *episode.transcript();
    assert!(matches!(
        episode.step(&Advance(9, 0.0), RUN),
        Ok(StepOutcome::Refused { .. })
    ));
    assert!(!episode.latest().unwrap().passed);
    assert_eq!(*episode.app().state(), 3);
    assert_ne!(first.digest(), episode.transcript().digest());
    assert_eq!(episode.transcript().steps(), 2);
    assert_eq!(episode.transcript().seed(), 8);
    assert_eq!(episode.cost_work(), 12);
    assert_eq!(episode.app().work_left(), 14);
}

#[test]
fn a_failed_verification_leaves_the_last_prefix_and_verdict_intact() {
    let mut episode = run(&JUDGE, "count", 0, 24, 128);
    episode.step(&Advance(3, 0.0), RUN).unwrap();
    let first = (*episode.transcript(), episode.latest());
    let error = episode.step(&Advance(7, 0.0), RUN).unwrap_err();
    assert_eq!(
        error,
        EpisodeError::Verification(StepError::Environment("missing evidence"))
    );
    assert!(format!("{error:?}").contains("missing evidence"));
    assert_eq!((*episode.transcript(), episode.latest()), first);
    assert_eq!(*episode.app().state(), 3);
    assert_eq!(episode.app().work_left(), 8);
    episode.step(&Advance(1, 0.0), RUN).unwrap();
    assert_eq!(*episode.app().state(), 4);
    assert_eq!(episode.cost_work(), 12);
}

#[test]
fn encoding_budget_and_false_cost_fail_before_commit() {
    let wrong = Judge { cost: 5, ..JUDGE };
    for (judge, work, bytes, left, expected) in [
        (&JUDGE, 20, 1, 14, EpisodeError::Record),
        (&JUDGE, 5, 128, 0, EpisodeError::Step(StepError::Budget)),
        (
            &JUDGE,
            7,
            128,
            1,
            EpisodeError::Verification(StepError::Budget),
        ),
        (&wrong, 20, 128, 12, EpisodeError::Cost),
    ] {
        let mut episode = run(judge, "count", 0, work, bytes);
        let initial = *episode.transcript();
        assert_eq!(episode.step(&Advance(1, 1.0), RUN), Err(expected));
        assert_eq!(*episode.transcript(), initial);
        assert!(episode.latest().is_none());
        assert_eq!(
            (*episode.app().state(), episode.app().work_left()),
            (0, left)
        );
        assert_eq!(episode.app().steps_left(), 11);
    }
}

#[test]
fn a_record_fits_exactly_or_is_refused_before_verification() {
    // Nested action, tag, observation, certificate, terminal bit and work.
    let bytes = 28 + 8 + 11 + 11 + 8 + 15;
    let mut narrow = run(&JUDGE, "count", 0, 8, bytes - 1);
    assert_eq!(
        narrow.step(&Advance(1, 0.0), RUN),
        Err(EpisodeError::Record)
    );
    assert_eq!(narrow.app().work_left(), 2);
    let mut exact = run(&JUDGE, "count", 0, 8, bytes);
    exact.step(&Advance(1, 0.0), RUN).unwrap();
    assert_eq!(exact.app().work_left(), 0);
    assert_eq!(*exact.app().state(), 1);
}

#[test]
fn cancellation_at_the_final_judge_checkpoint_is_atomic() {
    struct Stop(AtomicBool);
    impl Verifier<Counter> for Stop {
        type Memory = ();
        type Error = &'static str;
        fn verify(
            &self,
            action: &Advance,
            outcome: &Outcome<Counter>,
            transcript: &Transcript,
            _: &(),
            rubric: &mut lupum::rlvr::Rubric<'_>,
            ctx: &mut StepContext<'_>,
        ) -> Result<(Verdict, ()), Self::Error> {
            let verdict = JUDGE.verify(action, outcome, transcript, &(), rubric, ctx)?;
            self.0.store(true, Ordering::Relaxed);
            Ok(verdict)
        }
    }
    let judge = Stop(AtomicBool::new(false));
    let stop = || judge.0.load(Ordering::Relaxed);
    let mut episode = Episode::new(
        EnvAppBuilder::new(0, 0, Limits::new(1, 20, 1).unwrap(), 0)
            .build()
            .unwrap(),
        &ValidatedName::new("count").unwrap(),
        0,
        &judge,
        NonZeroU32::new(128).unwrap(),
    );
    assert_eq!(
        episode.step(&Advance(2, 0.0), CancelSignal::new(&stop)),
        Err(EpisodeError::Verification(StepError::Cancelled))
    );
    assert_eq!(episode.app().work_left(), 12);
    assert_eq!(episode.transcript().steps(), 0);
    assert_eq!(*episode.app().state(), 0);
}

#[test]
fn v1_accepted_and_refused_digest_is_stable() {
    let mut episode = run(&JUDGE, "count", 1, 16, 128);
    episode.step(&Advance(3, 0.0), RUN).unwrap();
    episode.step(&Advance(9, -0.0), RUN).unwrap();
    let hex: String = episode
        .transcript()
        .digest()
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    assert_eq!(
        hex,
        "415e8cf2dffc00acb84efab42de4d8cd23007f39440aeda6ba1dc801e37f7198"
    );
}

fn digest(task: &str, seed: u64, judge: &Judge, actions: [u32; 2], value: f64) -> [u8; 32] {
    let mut episode = run(judge, task, seed, 16, 128);
    for amount in actions {
        episode.step(&Advance(amount, value), RUN).unwrap();
    }
    episode.transcript().digest()
}

#[test]
fn digests_bind_order_seed_task_verdict_and_signed_zero() {
    let base = digest("count", 1, &JUDGE, [1, 2], 0.0);
    let other = Judge {
        score: 9499,
        ..JUDGE
    };
    for candidate in [
        digest("count", 1, &JUDGE, [2, 1], 0.0),
        digest("count", 2, &JUDGE, [1, 2], 0.0),
        digest("count2", 1, &JUDGE, [1, 2], 0.0),
        digest("count", 1, &other, [1, 2], 0.0),
        digest("count", 1, &JUDGE, [1, 2], -0.0),
    ] {
        assert_ne!(candidate, base);
    }
}

proptest! {
    #[test]
    fn replay_is_bit_exact_for_all_float_payloads(bits in any::<u64>(), index in 0..64u32) {
        let hash = |bits| digest("count", 9, &JUDGE, [0, 9], f64::from_bits(bits));
        prop_assert_eq!(hash(bits), hash(bits));
        prop_assert_ne!(hash(bits), hash(bits ^ (1 << index)));
    }

    #[test]
    fn signed_reward_admission_never_clamps(score in -20000i32..=20000, passed in any::<bool>()) {
        let verdict = Verdict::new(passed, score, u64::MAX);
        if (-10000..=10000).contains(&score) {
            prop_assert_eq!(verdict.unwrap().score_bps(), score);
        } else {
            prop_assert_eq!(verdict, Err(InvalidScore));
        }
    }
}

mod rubric {
    use super::*;
    use lupum::rlvr::{GateError, GateOp, Rubric, TelemetryValue::*};

    #[derive(Default)]
    struct Count(u64);

    struct Bound(u64, f64);

    impl Verifier<Counter> for Bound {
        type Memory = Count;
        type Error = GateError;

        fn verify(
            &self,
            action: &Advance,
            outcome: &Outcome<Counter>,
            transcript: &Transcript,
            memory: &Count,
            rubric: &mut Rubric<'_>,
            _: &mut StepContext<'_>,
        ) -> Result<(Verdict, Count), GateError> {
            let next = Count(memory.0 + 1);
            assert_eq!(transcript.steps(), next.0);
            let passed = rubric.check(
                "amount",
                GateOp::AtMost,
                U64(action.0.into()),
                U64(self.0),
                true,
            )?;
            rubric.check(
                "trend",
                GateOp::Greater,
                F64(action.1 * self.1),
                F64(0.0),
                false,
            )?;
            match action.0 {
                8 => {
                    let _ = rubric.check("amount", GateOp::Equal, Bool(true), Bool(true), true);
                }
                6 => {
                    let _ = rubric.check("types", GateOp::Less, U64(1), I64(2), false);
                }
                _ => {}
            }
            let verdict = Verdict::new(passed || action.0 == 7, 3, outcome.spent_work()).unwrap();
            Ok((verdict, next))
        }
    }

    fn count(bound: &Bound) -> Episode<'_, Counter, Bound> {
        let app = EnvAppBuilder::new(0, 0, Limits::new(32, 256, 1).unwrap(), 0)
            .build()
            .unwrap();
        Episode::new(
            app,
            &ValidatedName::new("bound").unwrap(),
            9,
            bound,
            NonZeroU32::MAX,
        )
    }

    #[test]
    fn a_verifier_can_test_gates_and_memory_without_a_solver() {
        let task = ValidatedName::new("bound").unwrap();
        let mut session = VerifierSession::new(&task, 9, &Bound(3, 1.0), NonZeroU32::MAX);
        let mut credits = 4;
        let evidence = StepOutcome::Accepted {
            observation: 1,
            certificate: 0,
            terminal: false,
            spent_work: 4,
        };
        let alloc = allocation_counter::measure(|| {
            assert!(
                session
                    .verify(&Advance(1, 0.0), &evidence, &mut credits, RUN)
                    .unwrap()
                    .passed
            );
        });
        assert_eq!((alloc.count_total, alloc.bytes_total), (0, 0));
        let prior = *session.transcript();
        for (amount, error) in [(7, GateError::Inconsistent), (8, GateError::Id)] {
            assert_eq!(
                session.verify(&Advance(amount, 0.0), &evidence, &mut credits, RUN),
                Err(EpisodeError::Gate(error))
            );
            assert_eq!(*session.transcript(), prior);
            assert_eq!(session.memory().0, 1);
            assert_eq!(session.checks()[0].measured, U64(1));
        }
        assert!(
            !session
                .verify(&Advance(4, 0.0), &evidence, &mut credits, RUN)
                .unwrap()
                .passed
        );
        assert_eq!(credits, 0);
        assert_eq!(session.memory().0, 2);
        assert_eq!(session.transcript().steps(), 2);
        assert_eq!(session.checks()[0].measured, U64(4));
    }

    #[test]
    fn bad_checks_cannot_publish_memory_or_replace_prior_measurements() {
        let mut episode = count(&Bound(3, 1.0));
        let allocations = allocation_counter::measure(|| {
            episode.step(&Advance(1, -1.0), RUN).unwrap();
        });
        assert_eq!((allocations.count_total, allocations.bytes_total), (0, 0));
        assert_eq!(episode.transcript().gate_mask(), 1);
        assert!(!episode.checks()[1].passed);
        assert!(episode.summary().all_passed());
        let previous = (*episode.transcript(), episode.latest(), episode.summary());
        for (amount, expected) in [
            (6, GateError::Measurement),
            (7, GateError::Inconsistent),
            (8, GateError::Id),
        ] {
            assert_eq!(
                episode.step(&Advance(amount, 1.0), RUN),
                Err(EpisodeError::Gate(expected))
            );
            assert_eq!(
                (*episode.transcript(), episode.latest(), episode.summary()),
                previous
            );
            assert_eq!(episode.memory().0, 1);
            assert_eq!(*episode.app().state(), 1);
            assert_eq!(episode.checks()[0].measured, U64(1));
        }
        assert_eq!(episode.app().work_left(), 256 - 4 * 6);
    }

    #[test]
    fn equal_pass_masks_still_bind_the_threshold_and_measurement() {
        let digest = |limit, scale| {
            let bound = Bound(limit, scale);
            let mut episode = count(&bound);
            episode.step(&Advance(1, 1.0), RUN).unwrap();
            assert_eq!(episode.transcript().gate_mask(), 3);
            episode.transcript().digest()
        };
        assert_ne!(digest(1, 1.0), digest(2, 1.0));
        assert_ne!(digest(1, 1.0), digest(1, 2.0));
    }

    proptest! {
        #[test]
        fn published_counts_and_sticky_failures_follow_the_recorded_prefix(
            actions in prop::collection::vec(0..12u32, 0..32)
        ) {
            let mut episode = count(&Bound(3, 1.0));
            let task = ValidatedName::new("bound").unwrap();
            let mut session = VerifierSession::new(&task, 9, &Bound(3, 1.0), NonZeroU32::MAX);
            let mut credits = actions.len() as u64;
            let (mut steps, mut accepted, mut failed) = (0, 0, 0);
            let mut first_failure = None;
            prop_assert!(!episode.summary().all_passed());
            for amount in actions {
                let action = Advance(amount, 0.0);
                let current = *episode.app().state();
                let fixture = if amount <= 8 {
                    StepOutcome::Accepted {
                        observation: current + amount, certificate: current,
                        terminal: false, spent_work: 4,
                    }
                } else {
                    StepOutcome::Refused { reason: 1, observation: current, spent_work: 4 }
                };
                let judged = session.verify(&action, &fixture, &mut credits, RUN);
                let record = episode.step(&action, RUN);
                prop_assert_eq!(record.is_ok(), !(6..=8).contains(&amount));
                prop_assert_eq!(judged.as_ref().err(), record.as_ref().err());
                prop_assert_eq!(session.memory().0, episode.memory().0);
                prop_assert_eq!(session.checks(), episode.checks());
                prop_assert_eq!(session.transcript(), episode.transcript());
                if let Ok(verdict) = judged {
                    prop_assert_eq!(Some(verdict), episode.latest());
                }
                if record.is_ok() {
                    steps += 1;
                    accepted += u64::from(amount <= 8);
                    if amount > 3 {
                        failed += 1;
                        first_failure.get_or_insert(steps);
                    }
                }
                let summary = episode.summary();
                prop_assert_eq!(summary.steps(), episode.memory().0);
                prop_assert_eq!(summary.steps(), steps);
                prop_assert_eq!(summary.accepted(), accepted);
                prop_assert_eq!(summary.refused(), steps - accepted);
                prop_assert_eq!(summary.failed_steps(), failed);
                prop_assert_eq!(summary.passed_steps(), steps - failed);
                prop_assert_eq!(summary.first_failure_step(), first_failure);
                prop_assert_eq!(summary.all_passed(), steps > 0 && failed == 0);
            }
            prop_assert_eq!(credits, 0);
        }
    }
}
