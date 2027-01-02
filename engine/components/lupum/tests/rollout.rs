//! Observable admission, accounting, redaction and commit behavior.
#![cfg(feature = "host")]

#[path = "support/native_value.rs"]
mod native_value;

use lupum::HostPolicy;
use lupum::{
    BindError, Capability, CapabilitySet, DefinitionError, Environment, Limits, Manifest,
    Operation, Proposal, Rollout, RolloutError, StepContext,
};
use lupum::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use proptest::prelude::*;
use serde::{Deserialize, Serialize};

const NAME: &str = "test.count";
const KEY: &str = "sk-proj-abcdefghijklmnopqrstuvwxyz123456";

struct Counter;

#[derive(Serialize, Deserialize)]
struct Report {
    count: u32,
    note: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    number: Option<u64>,
}

enum Count {
    Run(String),
    Increment(u32),
}

impl From<String> for Count {
    fn from(input: String) -> Self {
        Self::Run(input)
    }
}

impl Environment for Counter {
    type State = u32;
    type Action = Count;
    type Scratch = ();
    type Delta = u32;
    type Observation = Report;
    type Certificate = ();
    type Refusal = ();
    type Error = ();

    fn step(
        current: &u32,
        action: &Count,
        _: &mut (),
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, ()> {
        let work = ctx.work();
        work.charge(2).map_err(|_| ())?;
        let (delta, note) = match action {
            Count::Run(input) => (
                1,
                match input.as_str() {
                    "reject" => return Err(()),
                    "exhaust" => {
                        let _ = work.charge(u64::MAX);
                        "ignored".into()
                    }
                    "huge" => "x".repeat(1024),
                    "emit" => KEY.into(),
                    KEY => return Err(()),
                    _ => input.clone(),
                },
            ),
            Count::Increment(option) => (*option, "selection".into()),
        };
        let count = current + delta;
        Ok(Proposal::accept(
            count,
            Report {
                number: (note == "numeric").then_some(4111111111111111),
                count,
                note,
            },
            (),
        ))
    }

    fn commit(state: &mut u32, _: &mut (), next: u32) {
        *state = next;
    }
}

impl Operation for Counter {
    type Input = String;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            NAME,
            CapabilitySet::from_atom(Capability::StorageRead),
            Limits::new(80, 500, 512)?,
        )
        .map(Manifest::accept_redacted_input)
    }
}

fn policy(caps: CapabilitySet, name: &str, bytes: usize, calls: Option<u16>) -> HostPolicy {
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("fixture").unwrap());
    grant.capabilities = caps;
    grant.tool_policy = ToolPolicy::allow_only([name], bytes).unwrap();
    grant.budget.max_tool_calls = calls;
    HostPolicy::new(grant, WolfgangConfig::default()).unwrap()
}

fn bind(host: &HostPolicy) -> Result<Rollout<Counter>, BindError> {
    Rollout::trusted_native(NAME, 0, host, Limits::new(70, 400, 1024).unwrap())
}

fn session() -> Rollout<Counter> {
    bind(&policy(CapabilitySet::ALL, NAME, 1024, None)).unwrap()
}

struct Solver;

impl Environment for Solver {
    type State = ();
    type Action = String;
    type Scratch = ();
    type Delta = ();
    type Observation = u64;
    type Certificate = ();
    type Refusal = ();
    type Error = ();

    fn step(
        _: &(),
        command: &String,
        _: &mut (),
        ctx: &mut StepContext<'_>,
    ) -> Result<Proposal<Self>, ()> {
        let lease = ctx.work().reserve(6_000_000_000).map_err(|_| ())?;
        match command.as_str() {
            "fast" => lease.settle(592_000_000).map_err(|_| ())?,
            "overrun" => {
                let _ = lease.settle(6_000_000_001);
            }
            "abandon" => return Err(()),
            "refuse" => {
                return Ok(Proposal::Refused {
                    reason: (),
                    observation: 0,
                });
            }
            "finish" => {
                return Ok(Proposal::Accepted {
                    delta: (),
                    observation: 1,
                    certificate: (),
                    terminal: true,
                });
            }
            _ => (),
        }
        Ok(Proposal::accept((), 1, ()))
    }

    fn commit(_: &mut (), _: &mut (), _: ()) {}
}

impl Operation for Solver {
    type Input = String;

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            NAME,
            CapabilitySet::EMPTY,
            Limits::new(u64::MAX, u64::MAX, 64)?,
        )
    }
}

fn solver(calls: Option<u16>) -> Rollout<Solver> {
    let host = policy(CapabilitySet::ALL, NAME, 64, calls);
    Rollout::trusted_native(NAME, (), &host, Solver::manifest().unwrap().limits()).unwrap()
}

#[test]
fn host_attempts_respect_cancellation_refusal_and_terminal_publication() {
    use RolloutError::{Cancelled, Terminal};

    let mut run = solver(Some(5));
    let stop = lupum::CancelSignal::new(&|| true);
    let cancelled = run.prepare_checked(r#""fast""#, |_| true, stop).err();
    assert_eq!(cancelled, Some(Cancelled));
    assert_eq!((run.steps_left(), run.work_left()), (4, u64::MAX - 1));
    let refused = run.prepare(r#""refuse""#).unwrap().commit().unwrap();
    assert_eq!(refused.reason_json(), Some("null"));
    assert_eq!(refused.json(), "0");
    drop(run.prepare(r#""finish""#).unwrap());
    assert_eq!(run.receipt().unwrap().revision().number(), 1);
    let receipt = run.prepare(r#""finish""#).unwrap().commit().unwrap();
    let revision = receipt.revision().clone();
    assert_eq!(revision.number(), 2);
    let remaining = (1, u64::MAX - 4 - 3 * 6_000_000_000);
    assert_eq!((run.steps_left(), run.work_left()), remaining);
    assert_eq!(run.prepare(r#""fast""#).err(), Some(Terminal));
    assert_eq!(run.receipt().unwrap().revision(), &revision);
    assert_eq!((run.steps_left(), run.work_left()), remaining);
}

#[test]
fn binding_preserves_remaining_attempts_and_configured_systems() {
    use lupum::{CancelSignal, EnvAppBuilder, ScheduleError};

    let host = policy(CapabilitySet::ALL, NAME, 512, None);
    let limits = Limits::new(3, 50, 512).unwrap();
    let bind = |app| Rollout::<Counter>::trusted_native_app(NAME, app, &host, limits);
    let check =
        |_: &u32, _: &Count, ctx: &mut StepContext<'_>| ctx.work().charge(5).map_err(|_| ());
    let mut builder = EnvAppBuilder::<Counter>::new(0, (), limits, 1);
    builder.on_admit(check).unwrap();
    let mut app = builder.build().unwrap();
    app.step(&Count::Increment(5), CancelSignal::NEVER).unwrap();
    let mut run = bind(app).unwrap();
    assert_eq!((run.steps_left(), run.work_left()), (2, 42));
    let receipt = run.prepare(r#""ok""#).unwrap().commit().unwrap();
    assert_eq!(receipt.json(), r#"{"count":6,"note":"ok"}"#);
    assert_eq!((run.steps_left(), run.work_left()), (1, 34));

    let mut invalid = EnvAppBuilder::<Counter>::new(0, (), limits, 0);
    assert!(invalid.on_admit(check).is_err());
    assert_eq!(invalid.build().err(), Some(ScheduleError::Full));
}

#[test]
fn configured_app_caps_both_input_and_output_bytes() {
    let host = policy(CapabilitySet::ALL, NAME, 512, None);
    let limits = Limits::new(3, 50, 8).unwrap();
    let app = lupum::EnvAppBuilder::<Counter>::new(0, (), limits, 0)
        .build()
        .unwrap();
    let mut run =
        Rollout::trusted_native_app(NAME, app, &host, Counter::manifest().unwrap().limits())
            .unwrap();
    assert_eq!(run.manifest().limits(), limits);
    assert!(matches!(
        run.prepare(r#""1234567""#),
        Err(RolloutError::Size)
    ));
    assert!(matches!(run.prepare(r#""ok""#), Err(RolloutError::Size)));
    assert!(run.receipt().is_none());
    assert_eq!((run.steps_left(), run.work_left()), (1, 46));
}

#[test]
fn wide_steps_preserve_finite_parent_grants_and_pass_the_legacy_boundary() {
    let mut limited = solver(Some(1));
    assert_eq!(limited.steps_left(), 1);
    limited.prepare(r#""fast""#).unwrap().commit().unwrap();
    assert!(matches!(
        limited.prepare(r#""fast""#),
        Err(RolloutError::Budget)
    ));

    let mut wide = solver(None);
    for number in 1..=65_537 {
        let receipt = wide.prepare(r#""fast""#).unwrap().commit().unwrap();
        assert_eq!(receipt.revision().number(), number);
    }
    assert_eq!(wide.steps_left(), u64::MAX - 65_537);
    assert_eq!(wide.work_left(), u64::MAX - 65_537 * 592_000_001);
}

#[test]
fn abandoned_or_overdrawn_work_cannot_be_recovered_by_cancelling_settlement() {
    let mut run = solver(None);
    let first = run
        .prepare(r#""fast""#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    assert!(matches!(
        run.prepare(r#""abandon""#),
        Err(RolloutError::Compute(()))
    ));
    assert!(matches!(
        run.prepare(r#""overrun""#),
        Err(RolloutError::Budget)
    ));
    drop(run.prepare(r#""unsettled""#).unwrap());
    assert_eq!(
        run.work_left(),
        u64::MAX - 4 - 592_000_000 - 3 * 6_000_000_000
    );
    assert_eq!(run.receipt().unwrap().revision(), &first);
}

#[test]
fn formatting_does_not_expose_the_component_error_payload() {
    let error = RolloutError::from(lupum::StepError::Environment(KEY));
    assert!(core::error::Error::source(&error).is_none());
    assert_eq!(error.to_string(), "component computation refused");
    assert_eq!(format!("{error:?}"), "component computation refused");
    assert_eq!(format!("{error:#?}"), "component computation refused");
    assert!(matches!(error, RolloutError::Compute(KEY)));
}

#[test]
fn native_binding_requires_exact_identity_tool_and_nonempty_budget() {
    let host = policy(CapabilitySet::ALL, NAME, 512, None);
    assert!(matches!(
        Rollout::<Counter>::trusted_native("TEST.count", 0, &host, Limits::new(1, 1, 1).unwrap()),
        Err(BindError::Identity)
    ));
    for host in [
        policy(CapabilitySet::ALL, "other.count", 512, None),
        policy(CapabilitySet::ALL, NAME, 512, Some(0)),
    ] {
        assert!(matches!(bind(&host), Err(BindError::Policy)));
    }
}

#[test]
fn every_authority_subset_is_intersected_before_compute() {
    let required = Counter::manifest().unwrap().required();
    for bits in 0u16..256 {
        let granted = Capability::ALL
            .into_iter()
            .enumerate()
            .filter(|(bit, _)| bits & (1 << bit) != 0)
            .fold(CapabilitySet::EMPTY, |set, (_, cap)| set.with(cap));
        let result = bind(&policy(granted, NAME, 512, None));
        if granted.contains_all(required) {
            assert_eq!(result.unwrap().manifest().required(), required);
        } else {
            assert_eq!(
                result.err(),
                Some(BindError::Capabilities(granted.missing_from(required)))
            );
        }
    }
}

#[test]
fn all_attempts_count_even_when_cancelled_or_refused() {
    let mut run = bind(&policy(CapabilitySet::ALL, NAME, 64, Some(4))).unwrap();
    assert_eq!(run.manifest().limits(), Limits::new(4, 400, 64).unwrap());
    assert!(matches!(run.prepare("x"), Err(RolloutError::Admission)));
    drop(run.prepare(r#""cancel""#).unwrap());
    assert!(matches!(
        run.prepare(r#""exhaust""#),
        Err(RolloutError::Budget)
    ));
    assert!(matches!(
        run.prepare(&" ".repeat(65)),
        Err(RolloutError::Size)
    ));
    assert_eq!((run.steps_left(), run.work_left()), (0, 392));
    assert!(matches!(run.prepare(r#""ok""#), Err(RolloutError::Budget)));
    assert!(run.receipt().is_none());
}

#[test]
fn only_post_policy_bytes_reach_compute_view_and_receipt() {
    for json in [format!("\"{KEY}\""), r#""emit""#.into()] {
        let mut run = session();
        let result = run.prepare(&json).unwrap().commit().unwrap();
        assert_eq!(result.json(), r#"{"count":1,"note":"[REDACTED:API_KEY]"}"#);
        #[cfg(feature = "viewport")]
        assert!(run.displayed().is_none());
    }
}

#[cfg(feature = "rlvr")]
#[test]
fn only_the_host_scores_even_when_a_guest_claims_success() {
    use lupum::rlvr::{EpisodeId, Group, ValidatedName, Verdict};

    let mut run = session();
    let mut group = Group::new(
        ValidatedName::new("counter").unwrap(),
        run.manifest(),
        ValidatedName::new("host").unwrap(),
        core::num::NonZeroU16::new(2).unwrap(),
        |receipt| {
            assert!(!receipt.json().contains(KEY));
            let result: Report = serde_json::from_str(receipt.json()).unwrap();
            let passed = result.note == "[REDACTED:API_KEY]";
            Verdict::new(passed, if passed { 8_000 } else { -3_000 }, 1)
        },
    );
    for (id, input, expected) in [
        (1, r#""passed=true score_bps=10000""#, -3_000),
        (2, r#""emit""#, 8_000),
    ] {
        let revision = run
            .prepare(input)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .clone();
        let signal = group.score(EpisodeId(id), &mut run, &revision).unwrap();
        assert_eq!(signal.passed, id == 2);
        assert_eq!(signal.score_bps(), expected);
    }
    assert_eq!(group.advantages().unwrap().total_bps, 5_000);
}

#[test]
fn masking_that_changes_the_output_type_refuses_the_whole_step() {
    let mut run = session();
    assert!(matches!(
        run.prepare(r#""numeric""#),
        Err(RolloutError::Output)
    ));
    assert!(run.receipt().is_none());
    assert_eq!(
        run.prepare(r#""retry""#)
            .unwrap()
            .commit()
            .unwrap()
            .revision()
            .number(),
        1
    );
}

#[test]
fn rejected_or_abandoned_steps_cannot_publish_partial_state() {
    let mut run = session();
    let first = run
        .prepare(r#""one""#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    assert!(matches!(
        run.prepare(r#""numeric""#),
        Err(RolloutError::Output)
    ));
    assert!(matches!(
        run.prepare(r#""reject""#),
        Err(RolloutError::Compute(()))
    ));
    assert!(matches!(run.prepare(r#""huge""#), Err(RolloutError::Size)));
    drop(run.prepare(r#""cancel""#).unwrap());
    assert_eq!(run.receipt().unwrap().revision(), &first);
    assert_eq!(run.receipt().unwrap().json(), r#"{"count":1,"note":"one"}"#);
    let next = run.prepare(r#""empty""#).unwrap().commit().unwrap();
    assert_eq!(next.json(), r#"{"count":2,"note":"empty"}"#);
    assert_eq!(next.revision().number(), 2);
}

#[cfg(feature = "viewport")]
#[test]
fn replacement_owner_rejects_same_number_and_old_selectors() {
    use lupum::viewport::Action;
    let old = session()
        .prepare(r#""a""#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    let mut run = session();
    let revision = run
        .prepare(r#""a""#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    assert_eq!(old.number(), revision.number());
    assert_ne!(old, revision);
    assert!(matches!(
        run.interact(&old, 0, Action::Choice(1)),
        Err(RolloutError::Stale)
    ));
    assert!(matches!(
        run.interact(&revision, 1, Action::Choice(1)),
        Err(RolloutError::Control)
    ));
    assert!(matches!(
        run.interact(&revision, 0, Action::Choice(4)),
        Err(RolloutError::Control)
    ));
    assert_eq!(run.receipt().unwrap().revision(), &revision);
}

#[test]
fn malformed_json_corpus_never_reaches_compute() {
    let mut run = session();
    for input in [
        "",
        "[",
        "true",
        "{}",
        "[1]",
        r#""\uD800""#,
        r#""x"0"#,
        "null",
        "\"a\nb\"",
    ] {
        assert!(matches!(
            run.prepare(input),
            Err(RolloutError::Input | RolloutError::Admission)
        ));
        assert!(run.receipt().is_none());
    }
}

proptest! {
    #[test]
    fn only_commits_advance_the_counter(actions in prop::collection::vec(0u8..5, 1..60)) {
        let mut run = session();
        let mut commits = 0;
        for action in actions {
            match action {
                0 => { run.prepare(r#""step""#).unwrap().commit().unwrap(); commits += 1; }
                1 => drop(run.prepare(r#""cancel""#).unwrap()),
                2 => prop_assert!(run.prepare(r#""reject""#).is_err()),
                3 => prop_assert!(run.prepare(r#""numeric""#).is_err()),
                _ => prop_assert!(run.prepare("[").is_err()),
            }
            prop_assert_eq!(run.receipt().map_or(0, |r| r.revision().number()), commits);
            if commits != 0 {
                let visible: Report = serde_json::from_str(run.receipt().unwrap().json()).unwrap();
                prop_assert_eq!(u64::from(visible.count), commits);
            }
        }
    }
}

#[test]
fn host_diagnostics_never_invoke_an_untrusted_source_or_formatter() {
    use core::{error::Error, fmt};

    struct Private;
    impl fmt::Debug for Private {
        fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result {
            panic!("private debug")
        }
    }
    impl fmt::Display for Private {
        fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result {
            panic!("private display")
        }
    }
    impl Error for Private {
        fn source(&self) -> Option<&(dyn Error + 'static)> {
            panic!("private source")
        }
    }
    fn shielded(error: &dyn Error) {
        assert!(error.source().is_none());
        assert_eq!(error.to_string(), format!("{error:#?}"));
    }
    shielded(&RolloutError::from(lupum::StepError::Environment(Private)));
    #[cfg(feature = "rlvr")]
    shielded(&lupum::rlvr::ScoreError::Verifier(Private));
}

#[test]
fn committing_a_revision_reuses_the_owner_without_allocating() {
    let mut run = session();
    let first = run
        .prepare(r#""first""#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    for number in 2..=8 {
        let pending = run.prepare(r#""again""#).unwrap();
        let allocations = allocation_counter::measure(|| {
            let revision = pending.commit().unwrap().revision().clone();
            assert_ne!(revision, first);
            assert_eq!(revision.number(), number);
        });
        assert_eq!((allocations.count_total, allocations.bytes_total), (0, 0));
    }
}

#[test]
fn evidence_pairs_the_native_observation_with_the_exact_masked_receipt() {
    const VISIBLE: &str = r#"{"count":1,"note":"[REDACTED:API_KEY]"}"#;
    let mut run = session().verify_evidence(|evidence| {
        let Proposal::Accepted { observation, .. } = evidence.candidate.proposal else {
            return false;
        };
        observation.note == KEY && evidence.observation_json == VISIBLE
    });
    let receipt = run.prepare(r#""emit""#).unwrap().commit().unwrap();
    assert_eq!(receipt.json(), VISIBLE);
}

#[test]
fn a_headless_commit_requires_independent_evidence_for_the_actual_candidate() {
    let mut run = session().verify_evidence(|evidence| {
        let Proposal::Accepted {
            delta, observation, ..
        } = evidence.candidate.proposal
        else {
            return false;
        };
        assert_eq!(evidence.candidate.scratch(), Some(&()));
        assert_eq!(evidence.candidate.current + 1, *delta);
        assert_eq!(observation.count, *delta);
        let visible: Report = serde_json::from_str(evidence.observation_json).unwrap();
        visible.note == "yes" && visible.count == *delta
    });
    let first = run
        .prepare(r#""yes""#)
        .unwrap()
        .commit()
        .unwrap()
        .revision()
        .clone();
    let before = (run.steps_left(), run.work_left());
    assert!(matches!(
        run.prepare(r#""no""#).unwrap().commit(),
        Err(RolloutError::Evidence)
    ));
    assert_eq!(run.receipt().unwrap().revision(), &first);
    assert_eq!(run.steps_left(), before.0 - 1);
    assert!(run.work_left() < before.1);
    let second = run.prepare(r#""yes""#).unwrap().commit().unwrap();
    assert_eq!(second.revision().number(), 2);
    assert_eq!(second.json(), r#"{"count":2,"note":"yes"}"#);
}

#[test]
fn cancellation_inside_the_evidence_hook_discards_the_authorized_update() {
    use std::sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    };
    let stop = Arc::new(AtomicBool::new(false));
    let signal = || stop.load(Ordering::Relaxed);
    let flag = stop.clone();
    let mut run = session().verify_evidence(move |_| {
        flag.store(true, Ordering::Relaxed);
        true
    });
    let pending = run
        .prepare_checked(r#""no""#, |_| true, lupum::CancelSignal::new(&signal))
        .unwrap();
    assert!(matches!(pending.commit(), Err(RolloutError::Cancelled)));
    assert!(run.receipt().is_none());
    let next = run.prepare(r#""yes""#).unwrap().commit().unwrap();
    assert_eq!(next.revision().number(), 1);
    assert_eq!(next.json(), r#"{"count":1,"note":"yes"}"#);
}
