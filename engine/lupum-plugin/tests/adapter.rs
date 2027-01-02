//! Run the same unpublished component through native and in-process harness paths.

#[path = "../../components/lupum/examples/tabular/component.rs"]
mod tabular;

#[cfg(feature = "viewport")]
use lupum::viewport::{Action, ViewRequest, ViewportControl};
use lupum::{CancelSignal, Capability, CapabilitySet, Limits, Rollout, RolloutError};
use lupum::{HostPolicy, PendingSettlement, Receipt};
use lupum::{PolicyGrant, PrincipalId, ToolPolicy, WolfgangConfig};
use lupum_plugin::{Adapter, BindError, Binding, CallError, Parameter, ParameterType};
use proptest::prelude::*;
use serde_json::{Value, json};
use tabular::{NAME, Tabular};

const CSV: Parameter = Parameter {
    name: "csv",
    kind: ParameterType::String,
    required: true,
};
const TOOL: Binding = Binding {
    name: "analyze_table",
    operation: NAME,
    description: "Return bounded column occupancy.",
    parameters: &[CSV],
};

fn session() -> Rollout<Tabular> {
    let mut grant = PolicyGrant::deny_all(PrincipalId::new("local-ide").unwrap());
    grant.capabilities =
        CapabilitySet::from_slice(&[Capability::ToolInvoke, Capability::DomainPlugin]);
    grant.tool_policy = ToolPolicy::allow_only([NAME], 4096).unwrap();
    let host = HostPolicy::new(grant, WolfgangConfig::strict_preset()).unwrap();
    let limits = Limits::new(16, 2_000_000, 4096).unwrap();
    #[cfg(feature = "viewport")]
    let session = tabular::interactive(&host, limits);
    #[cfg(not(feature = "viewport"))]
    let session = Rollout::trusted_native(NAME, None, &host, limits).unwrap();
    session
}

fn publish(pending: PendingSettlement<'_, Tabular>) -> &Receipt {
    #[cfg(feature = "viewport")]
    let pending = pending
        .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
        .unwrap();
    pending.commit().unwrap()
}

#[test]
fn discovery_exposes_exactly_one_approved_tool_and_no_session_data() {
    let mut adapter = Adapter::bind(session(), TOOL).unwrap();
    let listing = adapter.list_tools().to_owned();
    assert_eq!(
        serde_json::from_str::<Value>(&listing).unwrap(),
        json!({"tools":[{
            "name":"analyze_table",
            "description":"Return bounded column occupancy.",
            "inputSchema":{
                "type":"object", "required":["csv"],"additionalProperties":false,
                "properties":{"csv":{"type":"string"}}
            }
        }]})
    );
    assert_eq!(adapter.session().steps_left(), 16);
    let result = adapter
        .call(TOOL.name, r#"{"csv":"private,value\nA,4"}"#)
        .unwrap()
        .commit()
        .unwrap();
    assert_eq!(
        result.json(),
        r#"{"column":0,"columns":2,"rows":1,"present":1,"missing":0}"#
    );
    assert_eq!(adapter.list_tools(), listing);
    assert_eq!(adapter.session().steps_left(), 15);
}

#[test]
fn cancelled_calls_cannot_publish_after_preparation() {
    use std::sync::atomic::{AtomicBool, Ordering};

    let mut adapter = Adapter::bind(session(), TOOL).unwrap();
    let stopped = AtomicBool::new(false);
    let probe = || stopped.load(Ordering::Relaxed);
    let pending = adapter
        .call_checked(
            TOOL.name,
            r#"{"csv":"a,b\n1,2"}"#,
            CancelSignal::new(&probe),
        )
        .unwrap();
    #[cfg(feature = "viewport")]
    let pending = pending
        .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
        .unwrap();
    stopped.store(true, Ordering::Relaxed);
    assert!(matches!(pending.commit(), Err(RolloutError::Cancelled)));
    assert!(adapter.session().receipt().is_none());
    assert_eq!(adapter.session().steps_left(), 15);
}

#[cfg(feature = "viewport")]
#[test]
fn cancelling_a_staged_control_preserves_the_prior_grant() {
    use std::sync::atomic::{AtomicBool, Ordering};

    let mut adapter = Adapter::bind(session(), TOOL).unwrap();
    let revision = publish(adapter.call(TOOL.name, r#"{"csv":"a,b\n1,2"}"#).unwrap())
        .revision()
        .clone();
    let stopped = AtomicBool::new(false);
    let probe = || stopped.load(Ordering::Relaxed);
    let pending = adapter
        .interact(&revision, 0, Action::Choice(1), CancelSignal::new(&probe))
        .unwrap()
        .stage_presentation(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
        .unwrap();
    stopped.store(true, Ordering::Relaxed);
    assert!(matches!(pending.commit(), Err(RolloutError::Cancelled)));
    assert_eq!(adapter.session().receipt().unwrap().revision(), &revision);
    let displayed = adapter.session().displayed().unwrap();
    assert!(matches!(
        &*displayed.frame().controls,
        [ViewportControl::Choice { selected: 0, .. }]
    ));
    let fresh = adapter
        .session()
        .present(&ViewRequest::default(), &mut 2, CancelSignal::NEVER)
        .unwrap();
    assert_eq!(displayed, &fresh);
    let retry = adapter
        .interact(&revision, 0, Action::Choice(1), CancelSignal::NEVER)
        .unwrap();
    assert_eq!(publish(retry).revision().number(), revision.number() + 1);
}

#[test]
fn metadata_cannot_retarget_the_bound_rollout() {
    for (bad, expected) in [
        (
            Binding {
                operation: "other.analyze",
                ..TOOL
            },
            BindError::Operation,
        ),
        (
            Binding {
                name: "a/b",
                ..TOOL
            },
            BindError::Name,
        ),
        (
            Binding {
                description: "line\nbreak",
                ..TOOL
            },
            BindError::Description,
        ),
        (
            Binding {
                parameters: &[CSV, CSV],
                ..TOOL
            },
            BindError::Parameters,
        ),
        (
            Binding {
                parameters: &[CSV; 33],
                ..TOOL
            },
            BindError::Parameters,
        ),
    ] {
        assert_eq!(Adapter::bind(session(), bad).err(), Some(expected));
    }
}

#[test]
fn name_resolution_cannot_fall_back_to_internal_names_or_partially_matching_aliases() {
    let mut adapter = Adapter::bind(session(), TOOL).unwrap();
    for bad in [
        "",
        NAME,
        "ANALYZE_TABLE",
        "analyze_table ",
        "analyze_table\0",
        "analyze_table.other",
    ] {
        assert!(matches!(
            adapter.call(bad, r#"{"csv":"header"}"#),
            Err(CallError::UnknownTool)
        ));
    }
    assert_eq!(adapter.session().steps_left(), 16);
    assert!(adapter.session().receipt().is_none());
}

#[test]
fn refusal_and_cancellation_preserve_the_original_checked_selection() {
    let mut adapter = Adapter::bind(session(), TOOL).unwrap();
    let initial = publish(
        adapter
            .call(TOOL.name, r#"{"csv":"one,two\n1,2\n3,"}"#)
            .unwrap(),
    );
    let rev = initial.revision().clone();
    drop(adapter.call(TOOL.name, r#"{"csv":"other\nnew"}"#).unwrap());
    for bad in [
        "null",
        "{}",
        "[]",
        r#"["header"]"#,
        r#"{"csv":true}"#,
        r#"{"csv":{}}"#,
        r#"{"csv":"x","extra":1}"#,
        r#"{"csv":"x","\u0063sv":"y"}"#,
        r#"{"csv":"\"x\"unquoted"}"#,
        r#"{"csv":"field\n123-45-6789"}"#,
    ] {
        assert!(matches!(
            adapter.call(TOOL.name, bad),
            Err(CallError::Refused(_))
        ));
        assert_eq!(adapter.session().receipt().unwrap().revision(), &rev);
    }
    assert!(matches!(
        adapter.call(TOOL.name, &" ".repeat(4097)),
        Err(CallError::Refused(RolloutError::Size))
    ));
    #[cfg(feature = "viewport")]
    {
        let result = publish(
            adapter
                .interact(&rev, 0, Action::Choice(1), CancelSignal::NEVER)
                .unwrap(),
        );
        assert_eq!(
            result.json(),
            r#"{"column":1,"columns":2,"rows":2,"present":1,"missing":1}"#
        );
        assert!(matches!(
            adapter.interact(&rev, 0, Action::Choice(0), CancelSignal::NEVER),
            Err(RolloutError::Stale)
        ));
        assert_eq!(adapter.session().steps_left(), 1);
    }
}

#[test]
fn schema_can_only_narrow_the_component_decoder() {
    let binding = Binding {
        parameters: &[Parameter {
            kind: ParameterType::Number,
            ..CSV
        }],
        ..TOOL
    };
    let mut adapter = Adapter::bind(session(), binding).unwrap();
    for invalid in [r#"{"csv":"text"}"#, r#"{"csv":9007199254740993}"#] {
        assert!(matches!(
            adapter.call(TOOL.name, invalid),
            Err(CallError::Refused(RolloutError::Input))
        ));
    }
    assert_eq!(adapter.session().steps_left(), 14);
    assert!(adapter.session().receipt().is_none());
}

proptest! {
    #[test]
    fn checked_result_and_view_are_identical_across_host_paths(
        rows in prop::collection::vec(("[a-z]{1,10}", "[a-z]{0,5}"), 0..20),
        column in 0u32..2,
    ) {
        let mut csv = String::from(if column == 0 { "code,value\n" } else { "id,count\n" });
        for (code,value) in rows { csv.push_str(&format!("{code},{value}\n")); }
        let args = json!({"csv":csv}).to_string();
        let mut native = session();
        let mut adapter = Adapter::bind(session(),TOOL).unwrap();
        let a = publish(native.prepare(&args).unwrap());
        let b = publish(adapter.call(TOOL.name,&args).unwrap());
        prop_assert_eq!(a.json().as_bytes(),b.json().as_bytes());
        let (a_rev,b_rev) = (a.revision().clone(),b.revision().clone());
        prop_assert_ne!(&a_rev,&b_rev);
        #[cfg(feature = "viewport")]
        {
            prop_assert_eq!(native.displayed(),adapter.session().displayed());
            let a = publish(native.interact(&a_rev,0,Action::Choice(column)).unwrap());
            let b = publish(adapter.interact(&b_rev,0,Action::Choice(column),CancelSignal::NEVER).unwrap());
            prop_assert_eq!(a.json(),b.json());
            prop_assert_eq!(a.revision().number(),b.revision().number());
            prop_assert_eq!(native.displayed(),adapter.session().displayed());
        }
        prop_assert_eq!(native.work_left(),adapter.session().work_left());
    }
}

#[path = "../../components/lupum/tests/support/native_value.rs"]
mod native_value;

fn echo(parameters: &'static [Parameter]) -> Adapter<native_value::Echo> {
    let session = native_value::echo_session();
    let manifest = session.manifest();
    Adapter::bind(
        session,
        Binding {
            name: "echo",
            operation: manifest.name(),
            description: "Return the admitted value.",
            parameters,
        },
    )
    .unwrap()
}

#[test]
fn a_domain_refusal_cannot_expose_private_evidence() {
    let mut adapter = echo(&[Parameter {
        name: "value",
        kind: ParameterType::String,
        required: true,
    }]);
    drop(adapter.call("echo", r#"{"value":"refuse"}"#).unwrap());
    assert!(adapter.session().receipt().is_none());
    let receipt = adapter
        .call("echo", r#"{"value":"refuse"}"#)
        .unwrap()
        .commit()
        .unwrap();
    let lupum::ReceiptOutcome::Refused {
        reason_json,
        observation_json,
    } = receipt.outcome()
    else {
        panic!("expected a checked refusal");
    };
    for value in [reason_json, observation_json] {
        assert!(value.contains("[REDACTED:"));
        assert!(!value.contains("123-45") && !value.contains("4111"));
    }
}

#[test]
fn masking_cannot_change_an_argument_into_or_out_of_its_advertised_type() {
    const STRING: Parameter = Parameter {
        name: "value",
        kind: ParameterType::String,
        required: true,
    };
    const NUMBER: Parameter = Parameter {
        kind: ParameterType::Number,
        ..STRING
    };
    let mut strings = echo(&[STRING]);
    let first = strings
        .call("echo", r#"{"value":"4111 1111 1111 1111"}"#)
        .unwrap()
        .commit()
        .unwrap();
    assert!(first.json().contains("[REDACTED:"));
    assert!(!first.json().contains("4111"));
    let current = first.revision().clone();
    let token = r#"{"value":4111111111111111}"#;
    assert!(matches!(
        strings.call("echo", token),
        Err(CallError::Refused(RolloutError::Input))
    ));
    assert_eq!(strings.session().receipt().unwrap().revision(), &current);
    assert_eq!(strings.session().steps_left(), 14);
    assert_eq!(strings.session().work_left(), 14);
    let mut numbers = echo(&[NUMBER]);
    assert!(matches!(
        numbers.call("echo", token),
        Err(CallError::Refused(RolloutError::Input))
    ));
    assert!(numbers.session().receipt().is_none());
    assert_eq!(numbers.session().steps_left(), 15);
    assert_eq!(numbers.session().work_left(), 15);
}

#[test]
fn decimals_in_scalar_and_nested_arguments_reach_the_component() {
    const NUMBER: Parameter = Parameter {
        name: "value",
        kind: ParameterType::Number,
        required: true,
    };
    const OBJECT: Parameter = Parameter {
        kind: ParameterType::Object,
        ..NUMBER
    };
    for (mut tool, input) in [
        (echo(&[NUMBER]), r#"{"value":1.5}"#),
        (echo(&[OBJECT]), r#"{"value":{"n":[-2.5e2,0.25]}}"#),
    ] {
        let expected = serde_json::from_str::<Value>(input).unwrap();
        let receipt = tool.call("echo", input).unwrap().commit().unwrap();
        assert_eq!(
            serde_json::from_str::<Value>(receipt.json()).unwrap(),
            expected["value"]
        );
    }
}

#[test]
fn value_typed_fields_cannot_reinterpret_reserved_keys_at_any_depth() {
    let mut objects = echo(&[Parameter {
        name: "value",
        kind: ParameterType::Object,
        required: true,
    }]);
    let regular = r#"{"value":{"data":[null,{},true,1,"$serde_json::private::RawValue"]}}"#;
    let first = objects.call("echo", regular).unwrap().commit().unwrap();
    assert_eq!(
        serde_json::from_str::<Value>(first.json()).unwrap(),
        json!({"data":[null,{},true,1,"$serde_json::private::RawValue"]})
    );
    let current = first.revision().clone();
    for input in [
        r#"{"value":{"$serde_json::private::RawValue":"[1]"}}"#,
        r#"{"value":{"\u0024serde_json::private::RawValue":"true"}}"#,
        r#"{"value":{"data":[[{"$serde_json::private::Number":"2"}]]}}"#,
        r#"{"value":{"ok":true,"nested":{"$serde_json::private::Future":"7"}}}"#,
    ] {
        assert!(matches!(
            objects.call("echo", input),
            Err(CallError::Refused(RolloutError::Input))
        ));
        assert_eq!(objects.session().receipt().unwrap().revision(), &current);
    }
    assert_eq!(objects.session().steps_left(), 11);
}
