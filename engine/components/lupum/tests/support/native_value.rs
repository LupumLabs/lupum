//! Compiled in both the SDK and the adapter's dependency graph.
use lupum::beowulf::PolicyEnforcer;
use lupum::wolves::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use lupum::{CapabilitySet, Limits, Rollout};
use serde_json::Value;

#[derive(serde::Deserialize)]
pub(super) struct Argument {
    value: Value,
}

pub(super) struct Echo;

impl lupum::Component for Echo {
    type State = ();
    type Input = Argument;
    type Output = Value;
    type Error = ();

    fn manifest() -> Result<lupum::Manifest, lupum::DefinitionError> {
        Ok(lupum::Manifest::new(
            "demo.echo",
            CapabilitySet::EMPTY,
            Limits::new(16, 16, 4096)?,
        )?
        .accept_redacted_input())
    }

    fn compute(
        _: &(),
        event: lupum::Event<'_, Argument>,
        _: &mut lupum::Work<'_>,
    ) -> Result<lupum::Step<(), Value>, ()> {
        let lupum::Event::Run(input) = event else {
            return Err(());
        };
        Ok(lupum::Step::new((), input.value.clone()))
    }

    fn view(_: &Value, _: &mut lupum::view::Frame<'_>) -> Result<(), lupum::view::ViewError> {
        Ok(())
    }
}

pub(super) fn echo_session() -> Rollout<Echo> {
    use lupum::Component;
    let manifest = Echo::manifest().unwrap();
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("local-ide").unwrap());
    grant.capabilities = manifest.required();
    grant.tool_policy = ToolPolicy::allow_only([manifest.name()], 4096).unwrap();
    let host = PolicyEnforcer::new(grant, WolfgangConfig::strict_preset()).unwrap();
    Rollout::trusted_native(manifest.name(), (), &host, manifest.limits()).unwrap()
}

#[test]
fn native_value_preserves_ordinary_object_fields() {
    let mut native = echo_session();
    let receipt = native
        .prepare(r#"{"value":{"$serde_json::private::RawValue":"[1]"}}"#)
        .unwrap()
        .commit();
    assert_eq!(
        receipt.json(),
        r#"{"$serde_json::private::RawValue":"[1]"}"#
    );
}
