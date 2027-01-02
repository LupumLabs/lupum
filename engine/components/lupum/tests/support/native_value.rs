//! Compiled in both the SDK and the adapter's dependency graph.
use lupum::HostPolicy;
use lupum::{CapabilitySet, Limits, Rollout};
use lupum::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use serde_json::Value;

#[derive(serde::Deserialize)]
pub(super) struct Argument {
    value: Value,
}

// Neither host nor adapter may require the native output to deserialize.
#[derive(serde::Serialize)]
#[serde(transparent)]
pub(super) struct Output(Value);

pub(super) struct Echo;

impl lupum::Environment for Echo {
    type State = ();
    type Scratch = ();
    type Action = Argument;
    type Delta = ();
    type Observation = Output;
    type Certificate = ();
    type Refusal = &'static str;
    type Error = ();

    fn step(
        _: &(),
        input: &Argument,
        _: &mut (),
        _: &mut lupum::StepContext<'_>,
    ) -> Result<lupum::Proposal<Self>, ()> {
        if input.value == "refuse" {
            return Ok(lupum::Proposal::Refused {
                reason: "123-45-6789",
                observation: Output(Value::from("4111 1111 1111 1111")),
            });
        }
        let output = match input.value.as_str() {
            Some("emit-key") => serde_json::json!({"nested":[{"123-45-6789":1}]}),
            Some("emit-number") => serde_json::json!([{"id":4111111111111111_u64}]),
            Some("emit-text") => serde_json::json!({"nested":[{"id":"123-45-6789"}]}),
            _ => input.value.clone(),
        };
        Ok(lupum::Proposal::accept((), Output(output), ()))
    }
    fn commit(_: &mut (), _: &mut (), _: ()) {}
}

impl lupum::Operation for Echo {
    type Input = Argument;

    fn manifest() -> Result<lupum::Manifest, lupum::DefinitionError> {
        Ok(lupum::Manifest::new(
            "demo.echo",
            CapabilitySet::EMPTY,
            Limits::new(16, 16, 4096)?,
        )?
        .accept_redacted_input())
    }
}

pub(super) fn echo_session() -> Rollout<Echo> {
    use lupum::Operation;
    let manifest = Echo::manifest().unwrap();
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("local-ide").unwrap());
    grant.capabilities = manifest.required();
    grant.tool_policy = ToolPolicy::allow_only([manifest.name()], 4096).unwrap();
    let host = HostPolicy::new(grant, WolfgangConfig::strict_preset()).unwrap();
    Rollout::trusted_native(manifest.name(), (), &host, manifest.limits()).unwrap()
}

#[test]
fn native_value_preserves_ordinary_object_fields() {
    let mut native = echo_session();
    let receipt = native
        .prepare(r#"{"value":{"$serde_json::private::RawValue":"[1]"}}"#)
        .unwrap()
        .commit()
        .unwrap();
    assert_eq!(
        receipt.json(),
        r#"{"$serde_json::private::RawValue":"[1]"}"#
    );
}

#[test]
fn masking_may_replace_nested_output_strings_but_never_keys_or_numbers() {
    let mut run = echo_session();
    let first = run
        .prepare(r#"{"value":"emit-text"}"#)
        .unwrap()
        .commit()
        .unwrap();
    let checked: Value = serde_json::from_str(first.json()).unwrap();
    assert!(
        checked["nested"][0]["id"]
            .as_str()
            .unwrap()
            .starts_with("[REDACTED:")
    );
    let revision = first.revision().clone();
    for raw in [r#"{"value":"emit-key"}"#, r#"{"value":"emit-number"}"#] {
        assert!(matches!(run.prepare(raw), Err(lupum::RolloutError::Output)));
        assert_eq!(run.receipt().unwrap().revision(), &revision);
    }
}
