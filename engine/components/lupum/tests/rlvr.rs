//! Feed genuine settled column summaries to the integer reward kernel.
#![cfg(all(feature = "host", feature = "rlvr"))]

#[path = "../examples/tabular/component.rs"]
mod tabular;

use core::{
    cell::Cell,
    num::{NonZeroU16, NonZeroU64},
};
use lupum::HostPolicy;
use lupum::rlvr::{
    AdvantageError, EpisodeId, Group, OptimizerError, ScoreError, ValidatedName, Verdict,
};
use lupum::{Capability, CapabilitySet, Limits, Manifest, Operation, Receipt, Revision, Rollout};
use lupum::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use proptest::prelude::*;
use tabular::{NAME, Tabular};

fn run() -> Rollout<Tabular> {
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("reviewer").unwrap());
    grant.capabilities =
        CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DomainPlugin]);
    grant.tool_policy = ToolPolicy::allow_only([NAME], 4096).unwrap();
    let host = HostPolicy::new(grant, WolfgangConfig::strict_preset()).unwrap();
    let limits = Limits::new(16, 16_384, 4096).unwrap();
    #[cfg(feature = "viewport")]
    let session = tabular::interactive(&host, limits);
    #[cfg(not(feature = "viewport"))]
    let session = Rollout::trusted_native(NAME, None, &host, limits).unwrap();
    session
}

fn commit(rollout: &mut Rollout<Tabular>, rows: &str) -> Revision {
    let args = serde_json::json!({"csv":format!("a,b\n{rows}")});
    rollout
        .prepare(&args.to_string())
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone()
}

fn group<V, E>(limit: u16, verify: V) -> Group<V>
where
    V: Fn(&Receipt) -> Result<Verdict, E>,
{
    Group::new(
        ValidatedName::new("profile").unwrap(),
        Tabular::manifest().unwrap(),
        ValidatedName::new("completeness").unwrap(),
        NonZeroU16::new(limit).unwrap(),
        verify,
    )
}

fn verify(receipt: &Receipt) -> Result<Verdict, &'static str> {
    #[derive(serde::Deserialize)]
    struct Summary {
        present: i32,
        rows: u16,
    }
    let summary: Summary = serde_json::from_str(receipt.json()).map_err(|_| "invalid summary")?;
    if summary.rows != 2 {
        return Err("expected two observations");
    }
    Verdict::new(summary.present == 2, (summary.present - 1) * 10_000, 2)
        .map_err(|_| "invalid score")
}

#[test]
fn independent_rollouts_feed_exact_grpo_and_leave_one_out_advantages() {
    let mut group = group(3, verify);
    assert!(matches!(
        group.advantages(),
        Err(AdvantageError::Optimizer(OptimizerError::EmptyGroup))
    ));
    for (id, rows, reward) in [
        (3, "1,x\n2,x", 10_000),
        (1, ",x\n,x", -10_000),
        (2, "1,x\n,x", 0),
    ] {
        let mut trial = run();
        let revision = commit(&mut trial, rows);
        let episode = EpisodeId(id);
        let signal = group.score(episode, &mut trial, &revision).unwrap();
        assert_eq!(signal.verifier_id.as_str(), "completeness");
        assert_eq!(signal.score_bps(), reward);
        assert_eq!(signal.passed, reward == 10_000);
        assert!(signal.detail.is_empty());
        assert_eq!(signal.cost_work, 2);
        assert_eq!(group.observation(episode).unwrap().0, &revision);
    }
    let report = group.advantages().unwrap();
    assert_eq!(report.task_group.as_str(), "profile");
    assert_eq!(report.total_bps, 0);
    let total: lupum::rlvr::ExactSum64 = report.exact_bps_sum;
    assert_eq!(total.to_f64(), 0.0);
    assert_eq!(report.exact_sq_dev_numerator, 1_800_000_000);
    assert_eq!(report.exact_sum_sq_dev.to_f64(), 2.0);
    assert_eq!(report.advantages.len(), 3);
    for (i, score) in report.advantages.iter().enumerate() {
        let expected = i as f64 - 1.0;
        assert_eq!(score.episode_id, EpisodeId(i as u64 + 1));
        assert_eq!(score.centered_advantage, expected);
        assert_eq!(score.rloo_advantage, 1.5 * expected);
    }
}

#[test]
fn a_hard_pass_outranks_a_maximal_failure_even_after_a_full_cost_penalty() {
    let calls = Cell::new(0);
    let mut group = group(2, |_| {
        let i = calls.replace(calls.get() + 1);
        if i == 0 {
            Verdict::new(true, -10_000, u64::MAX)
        } else {
            Verdict::new(false, 10_000, 0)
        }
    });
    for i in 0..2 {
        let mut trial = run();
        let rev = commit(&mut trial, "1,x\n2,y");
        group.score(EpisodeId(i), &mut trial, &rev).unwrap();
    }
    for report in [
        group.advantages().unwrap(),
        group.advantages_with_cost(NonZeroU64::MIN).unwrap(),
    ] {
        assert_eq!(report.advantages[0].reward, 0.0);
        assert_eq!(report.advantages[1].reward, -0.0001);
    }
    let signal = group.observation(EpisodeId(0)).unwrap().1;
    assert_eq!((signal.score_bps(), signal.cost_work), (-10_000, u64::MAX));
}

#[test]
fn uncommitted_foreign_superseded_and_replayed_revisions_cannot_reach_the_verifier() {
    let calls = Cell::new(0);
    let mut observations = group(1, |r| {
        calls.set(calls.get() + 1);
        verify(r)
    });
    let mut a = run();
    let mut b = run();
    let first = commit(&mut a, "1,x\n2,y");
    drop(b.prepare(r#"{"csv":"a,b\n1,2"}"#).unwrap());
    assert_eq!(
        observations.score(EpisodeId(1), &mut b, &first),
        Err(ScoreError::Stale)
    );
    let other = commit(&mut b, "1,x\n2,y");
    assert_eq!(first.number(), other.number());
    assert_eq!(
        observations.score(EpisodeId(1), &mut b, &first),
        Err(ScoreError::Stale)
    );
    let next = commit(&mut a, "1,x\n2,y");
    assert_eq!(
        observations.score(EpisodeId(1), &mut a, &first),
        Err(ScoreError::Stale)
    );
    assert_eq!(calls.get(), 0);
    drop(a.prepare(r#"{"csv":"different"}"#).unwrap());
    observations.score(EpisodeId(1), &mut a, &next).unwrap();
    assert_eq!(
        observations.score(EpisodeId(1), &mut b, &other),
        Err(ScoreError::Duplicate(EpisodeId(1)))
    );
    assert_eq!(
        observations.score(EpisodeId(2), &mut b, &other),
        Err(ScoreError::Full)
    );
    let mut separate = group(1, verify);
    assert_eq!(
        separate.score(EpisodeId(9), &mut a, &next),
        Err(ScoreError::AlreadyScored)
    );
    separate.score(EpisodeId(9), &mut b, &other).unwrap();
    assert_eq!(calls.get(), 1);
    assert_eq!(
        observations.advantages().unwrap().advantages[0].rloo_advantage,
        0.0
    );
}

#[test]
fn wrong_operation_invalid_reward_and_indeterminate_verification_do_not_consume_the_slot() {
    let mut trial = run();
    let revision = commit(&mut trial, "1,x\n2,y");
    let mut wrong = Group::new(
        ValidatedName::new("task").unwrap(),
        Manifest::new(
            "demo.other",
            CapabilitySet::EMPTY,
            trial.manifest().limits(),
        )
        .unwrap(),
        ValidatedName::new("other").unwrap(),
        NonZeroU16::MIN,
        |_| -> Result<Verdict, ()> { panic!("foreign operation") },
    );
    let id = EpisodeId(42);
    assert_eq!(
        wrong.score(id, &mut trial, &revision),
        Err(ScoreError::Operation)
    );
    let attempts = Cell::new(0);
    let mut evaluator = group(1, |r| {
        let attempt = attempts.replace(attempts.get() + 1);
        match attempt {
            0 => Err("private evidence unavailable"),
            1 => Verdict::new(true, 10_001, 2).map_err(|_| "invalid score"),
            2 => Verdict::new(true, -10_001, 2).map_err(|_| "invalid score"),
            _ => verify(r),
        }
    });
    let first = evaluator.score(id, &mut trial, &revision).unwrap_err();
    assert_eq!(first, ScoreError::Verifier("private evidence unavailable"));
    assert!(core::error::Error::source(&first).is_none());
    assert_eq!(first.to_string(), "verification refused");
    assert_eq!(format!("{first:?}"), "verification refused");
    assert_eq!(format!("{first:#?}"), "verification refused");
    for _ in 0..2 {
        assert_eq!(
            evaluator.score(id, &mut trial, &revision),
            Err(ScoreError::Verifier("invalid score"))
        );
        assert!(evaluator.observation(id).is_none());
    }
    evaluator.score(id, &mut trial, &revision).unwrap();
    let next = commit(&mut trial, ",x\n,y");
    let mut later = group(1, verify);
    assert!(
        !later
            .score(EpisodeId(43), &mut trial, &next)
            .unwrap()
            .passed
    );
    assert_eq!(evaluator.observation(id).unwrap().0, &revision);
    assert_eq!(later.advantages().unwrap().total_bps, -10_000);
}

#[test]
fn verifier_diagnostics_are_never_formatted_implicitly() {
    struct Evidence;
    impl core::fmt::Debug for Evidence {
        fn fmt(&self, _: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            panic!("verifier diagnostics must stay private")
        }
    }
    let result: Result<(), _> = Err(ScoreError::Verifier(Evidence));
    assert_eq!(format!("{result:?}"), "Err(verification refused)");
    assert!(matches!(result, Err(ScoreError::Verifier(Evidence))));
}

proptest! {
    #[test]
    fn scoring_is_exactly_once_per_committed_revision(
        attempts in prop::collection::vec((any::<bool>(),any::<bool>(),0..6u64), 1..12)
    ) {
        let mut trial = run();
        let mut evaluator = group(4,verify);
        let mut revision = commit(&mut trial,"1,x\n2,y");
        let mut scored = false;
        let mut seen = std::collections::BTreeSet::new();
        for (prepare,settle,id) in attempts {
            if prepare {
                let proposed = trial.prepare(r#"{"csv":"a,b\n1,x\n2,y"}"#).unwrap();
                if settle {
                    revision = proposed.commit().unwrap().revision().clone();
                    scored = false;
                }
            }
            let result = evaluator.score(EpisodeId(id), &mut trial, &revision);
            let accepts = !scored && !seen.contains(&id) && seen.len() < 4;
            prop_assert_eq!(result.is_ok(), accepts);
            if accepts { seen.insert(id); scored = true; }
            if !seen.is_empty() {
                prop_assert_eq!(evaluator.advantages().unwrap().total_bps,seen.len() as i128 * 10_000);
            }
        }
    }
}
