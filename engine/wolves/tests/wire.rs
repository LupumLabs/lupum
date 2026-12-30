//! Every type that 0.1.4 adds, and every type within one, has one written form in JSON. The only other one
//! that is read leaves out a field that is null or an empty list.

#![cfg(feature = "serde")]

mod form;

use form::round_trip;
use serde::{Serialize, de::DeserializeOwned};
use wolves::{
    PolicyGrant,
    lineage::{self, Lineage, SourceName, Sources},
    relay::RelayClaim,
    scope::{LeaseTable, PathScope, ScopePath, ScopeSet, WriteLease},
};

const DECLARED: [(&str, &[&str]); 1] =
    [("ToolAccessMode", &["deny_all", "allow_list", "deny_list"])];

/// `py/tests/test_wire.py` builds the same values from their parts and writes the same lines.
#[test]
fn lines_shared_with_python() {
    fn same<T: DeserializeOwned + Serialize>(json: &str) {
        let value: T = serde_json::from_str(json).unwrap_or_else(|error| panic!("{json}: {error}"));
        assert_eq!(serde_json::to_string(&value).unwrap(), json);
    }
    for line in include_str!("wire.golden").lines() {
        let (name, json) = line.split_once(' ').unwrap();
        match name {
            "Clearance" => same::<lineage::Clearance>(json),
            "LeaseTable" => same::<LeaseTable>(json),
            "Lineage" => same::<Lineage>(json),
            "PolicyGrant" => same::<PolicyGrant>(json),
            "RelayClaim" => same::<RelayClaim>(json),
            "ScopeSet" => same::<ScopeSet>(json),
            "WriteLease" => same::<WriteLease>(json),
            // Of `py/stack`, whose own `tests/wire.rs` refuses a name that neither knows.
            _ => {}
        }
    }
}

#[test]
fn names() {
    round_trip::<ScopePath>(r#""src/lib.rs""#, &[]);
    round_trip::<PathScope>(r#""/""#, &[]);
    round_trip::<ScopeSet>(r#"["docs","src/lib.rs"]"#, &[]);
    round_trip::<SourceName>(r#""mail""#, &[]);
}

#[test]
fn leases() {
    let lease = r#"{"holder":"ada","scopes":["docs","src"]}"#;
    round_trip::<WriteLease>(lease, &["WriteLease"]);
    round_trip::<LeaseTable>("[]", &[]);
    round_trip::<LeaseTable>(
        &format!(r#"[{lease},{{"holder":"bea","scopes":["py"]}}]"#),
        &["WriteLease"],
    );
}

#[test]
fn lineages_and_claims() {
    for sources in [r#"["mail","web"]"#, "[]", "null"] {
        round_trip::<Lineage>(
            &format!(
                r#"{{"confidentiality":"internal","integrity":"untrusted","sources":{sources}}}"#
            ),
            &["DataClassification", "Integrity", "Lineage"],
        );
        round_trip::<lineage::Clearance>(
            &format!(
                r#"{{"max_confidentiality":"internal","min_integrity":"untrusted","barred_sources":{sources},"reach":"external"}}"#
            ),
            &["Clearance", "DataClassification", "Integrity", "Reach"],
        );
        round_trip::<Sources>(sources, &[]);
    }
    for (mode, barred, read) in [
        (
            r#"{"mode":"allow_list","tools":["read","search"]}"#,
            r#"["mail","web"]"#,
            r#"["calendar"]"#,
        ),
        (r#"{"mode":"deny_list","tools":["shell"]}"#, "[]", "null"),
        (r#"{"mode":"deny_all"}"#, "null", "[]"),
    ] {
        let grant = format!(
            r#"{{"principal":"worker","capabilities":["tool_invoke","data_egress"],"max_egress_classification":"internal","tool_policy":{{"mode":{mode},"max_arg_bytes":1024}},"budget":{{"max_cost_micro_usd":1000,"max_tokens":100,"max_tool_calls":4}}}}"#
        );
        round_trip::<RelayClaim>(
            &format!(
                r#"{{"issuer":"lead","bounds":{{"grant":{grant},"writes":["docs","engine"],"clearance":{{"max_confidentiality":"internal","min_integrity":"untrusted","barred_sources":{barred},"reach":"external"}},"floor":{{"confidentiality":"internal","integrity":"trusted","sources":{read}}}}}}}"#
            ),
            &[
                "Bounds",
                "BudgetCeiling",
                "Capability",
                "Clearance",
                "DataClassification",
                "Integrity",
                "Lineage",
                "PolicyGrant",
                "Reach",
                "RelayClaim",
                "ToolAccessMode",
                "ToolPolicy",
            ],
        );
    }
}
