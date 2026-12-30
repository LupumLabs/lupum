//! Observable admission, accounting, redaction and commit behavior.
#![cfg(feature = "host")]

#[path = "support/native_value.rs"]
mod native_value;

use lupum::beowulf::PolicyEnforcer;
use lupum::view::{Frame, Layer, ViewError};
use lupum::wolves::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use lupum::{
    BindError, Capability, CapabilitySet, Component, DefinitionError, Event, Limits, Manifest,
    Rollout, RolloutError, Step, Work,
};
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

impl Component for Counter {
    type State = u32;
    type Input = String;
    type Output = Report;
    type Error = ();

    fn manifest() -> Result<Manifest, DefinitionError> {
        Manifest::new(
            NAME,
            CapabilitySet::from_atom(Capability::StorageRead),
            Limits::new(80, 500, 512)?,
        )
        .map(Manifest::accept_redacted_input)
    }

    fn compute(
        current: &u32,
        event: Event<'_, String>,
        work: &mut Work<'_>,
    ) -> Result<Step<u32, Report>, ()> {
        work.charge(2).map_err(|_| ())?;
        let (delta, note) = match event {
            Event::Run(input) => (
                1,
                match input.as_str() {
                    "reject" => return Err(()),
                    "exhaust" => {
                        let _ = work.charge(u32::MAX);
                        "ignored".into()
                    }
                    "huge" => "x".repeat(1024),
                    "emit" => KEY.into(),
                    KEY => return Err(()),
                    _ => input.clone(),
                },
            ),
            Event::Select { option, .. } => (option, "selection".into()),
        };
        let count = current + delta;
        Ok(Step::new(
            count,
            Report {
                number: (note == "numeric").then_some(4111111111111111),
                count,
                note,
            },
        ))
    }

    fn view(visible: &Report, frame: &mut Frame<'_>) -> Result<(), ViewError> {
        match visible.note.as_str() {
            "empty" => return Ok(()),
            "broken" => {
                let _ = frame.metric("refused", f64::NAN);
            }
            KEY => return Err(ViewError::Caption),
            "[REDACTED:API_KEY]" => frame.metric("masked", 1.0)?,
            _ => {}
        }
        frame.metric("total", visible.count.into())?;
        frame.control("increment", 4, 1)
    }
}

fn policy(caps: CapabilitySet, name: &str, bytes: usize, calls: Option<u16>) -> PolicyEnforcer {
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("fixture").unwrap());
    grant.capabilities = caps;
    grant.tool_policy = ToolPolicy::allow_only([name], bytes).unwrap();
    grant.budget.max_tool_calls = calls;
    PolicyEnforcer::new(grant, WolfgangConfig::default()).unwrap()
}

fn bind(host: &PolicyEnforcer) -> Result<Rollout<Counter>, BindError> {
    Rollout::trusted_native(NAME, 0, host, Limits::new(70, 400, 1024).unwrap())
}

fn session() -> Rollout<Counter> {
    bind(&policy(CapabilitySet::ALL, NAME, 1024, None)).unwrap()
}

#[test]
fn formatting_does_not_expose_the_component_error_payload() {
    let error = RolloutError::Compute(KEY);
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
    assert!(run.scene().is_empty());
}

#[test]
fn only_post_policy_bytes_reach_compute_view_and_receipt() {
    for json in [format!("\"{KEY}\""), r#""emit""#.into()] {
        let mut run = session();
        let result = run.prepare(&json).unwrap().commit();
        assert_eq!(result.json(), r#"{"count":1,"note":"[REDACTED:API_KEY]"}"#);
        assert_eq!(run.scene().layers()[0], Layer::Metric("masked", 1.0));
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
            Ok::<_, ()>(Verdict {
                passed,
                score_bps: if passed { 8_000 } else { -3_000 },
                cost_work: 1,
            })
        },
    );
    for (id, input, expected) in [
        (1, r#""passed=true score_bps=10000""#, -3_000),
        (2, r#""emit""#, 8_000),
    ] {
        let revision = run.prepare(input).unwrap().commit().revision().clone();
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
    assert!(run.scene().is_empty());
    assert_eq!(
        run.prepare(r#""retry""#)
            .unwrap()
            .commit()
            .revision()
            .number(),
        1
    );
}

#[test]
fn rejected_or_abandoned_steps_cannot_publish_partial_state() {
    let mut run = session();
    let first = run.prepare(r#""one""#).unwrap().commit().revision().clone();
    assert!(matches!(
        run.prepare(r#""broken""#),
        Err(RolloutError::View(ViewError::NonFinite))
    ));
    assert!(matches!(
        run.prepare(r#""reject""#),
        Err(RolloutError::Compute(()))
    ));
    assert!(matches!(run.prepare(r#""huge""#), Err(RolloutError::Size)));
    let pending = run.select(&first, 0, 3).unwrap();
    assert_eq!(
        pending.replacement().unwrap().layers(),
        &[Layer::Metric("total", 4.0)]
    );
    drop(pending);
    assert_eq!(run.receipt().unwrap().revision(), &first);
    assert_eq!(run.scene().layers(), &[Layer::Metric("total", 1.0)]);
    let pending = run.prepare(r#""empty""#).unwrap();
    assert!(pending.replacement().is_none());
    let next = pending.commit();
    assert_eq!(next.json(), r#"{"count":2,"note":"empty"}"#);
    let current = next.revision().clone();
    assert_eq!(run.scene().layers(), &[Layer::Metric("total", 1.0)]);
    assert!(matches!(run.select(&first, 0, 1), Err(RolloutError::Stale)));
    assert_eq!(
        run.select(&current, 0, 2)
            .unwrap()
            .commit()
            .revision()
            .number(),
        3
    );
    assert_eq!(run.scene().layers(), &[Layer::Metric("total", 4.0)]);
}

#[test]
fn replacement_owner_rejects_same_number_and_old_selectors() {
    let old = session()
        .prepare(r#""a""#)
        .unwrap()
        .commit()
        .revision()
        .clone();
    let mut run = session();
    let revision = run.prepare(r#""a""#).unwrap().commit().revision().clone();
    assert_eq!(old.number(), revision.number());
    assert_ne!(old, revision);
    assert!(matches!(run.select(&old, 0, 1), Err(RolloutError::Stale)));
    assert!(matches!(
        run.select(&revision, 1, 1),
        Err(RolloutError::Control)
    ));
    assert!(matches!(
        run.select(&revision, 0, 4),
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
        assert!(run.scene().is_empty());
    }
}

proptest! {
    #[test]
    fn only_commits_advance_the_counter(actions in prop::collection::vec(0u8..5, 1..60)) {
        let mut run = session();
        let mut commits = 0;
        for action in actions {
            match action {
                0 => { run.prepare(r#""step""#).unwrap().commit(); commits += 1; }
                1 => drop(run.prepare(r#""cancel""#).unwrap()),
                2 => prop_assert!(run.prepare(r#""reject""#).is_err()),
                3 => prop_assert!(run.prepare(r#""broken""#).is_err()),
                _ => prop_assert!(run.prepare("[").is_err()),
            }
            prop_assert_eq!(run.receipt().map_or(0, |r| r.revision().number()), commits);
            if commits != 0 {
                prop_assert_eq!(run.scene().layers()[0].clone(), Layer::Metric("total", commits.into()));
            }
        }
    }
}
