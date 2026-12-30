//! Every type here, and every type within one, has one written form in JSON. The only other one that is
//! read leaves out a field that is null or an empty list.

#![cfg(feature = "serde")]

#[path = "../../../tests/form/mod.rs"]
mod form;

use form::round_trip;
use serde::{Serialize, de::DeserializeOwned};
use wolves_stack::{
    assessment::{Assessment, Completion, Finding, GatePolicy, Location, RuleId, Waiver},
    date::{CalendarDate, DateWindow},
    stack::{
        CapabilityDomain, ExceptionEntry, ExceptionSubject, LicenseClass, OwnershipEntry,
        PackageEntry, PackageName, StackLedger,
    },
};

const DECLARED: [(&str, &[&str]); 1] = [("ExceptionSubject", &["license", "ownership"])];

const WINDOW: &str = r#"{"first":"2026-06-01","last":"2026-06-30"}"#;

/// `py/tests/test_wire.py` builds the same values from their parts and writes the same lines.
#[test]
fn lines_shared_with_python() {
    fn same<T: DeserializeOwned + Serialize>(json: &str) {
        let value: T = serde_json::from_str(json).unwrap_or_else(|error| panic!("{json}: {error}"));
        assert_eq!(serde_json::to_string(&value).unwrap(), json);
    }
    for line in include_str!("../../../tests/wire.golden").lines() {
        let (name, json) = line.split_once(' ').unwrap();
        match name {
            "Assessment" => same::<Assessment>(json),
            "DateWindow" => same::<DateWindow>(json),
            "ExceptionEntry" => same::<ExceptionEntry>(json),
            "Finding" => same::<Finding>(json),
            "GatePolicy" => same::<GatePolicy>(json),
            "OwnershipEntry" => same::<OwnershipEntry>(json),
            "PackageEntry" => same::<PackageEntry>(json),
            "StackLedger" => same::<StackLedger>(json),
            "Waiver" => same::<Waiver>(json),
            // `tests/wire.rs` of `wolves` reads these.
            "Clearance" | "LeaseTable" | "Lineage" | "PolicyGrant" | "RelayClaim" | "ScopeSet"
            | "WriteLease" => {}
            other => panic!("{other}"),
        }
    }
}

#[test]
fn names_dates_and_words() {
    round_trip::<RuleId>(r#""clippy::all""#, &[]);
    round_trip::<PackageName>(r#""wolves""#, &[]);
    round_trip::<CapabilityDomain>(r#""policy""#, &[]);
    round_trip::<CalendarDate>(r#""2026-06-01""#, &[]);
    round_trip::<DateWindow>(WINDOW, &["DateWindow"]);
    for word in ["complete", "incomplete"] {
        round_trip::<Completion>(&format!("{word:?}"), &["Completion"]);
    }
    for word in [
        "permissive",
        "weak_copyleft",
        "strong_copyleft",
        "network_copyleft",
        "proprietary",
        "unknown",
    ] {
        round_trip::<LicenseClass>(&format!("{word:?}"), &["LicenseClass"]);
    }
}

#[test]
fn assessments_and_gates() {
    let at = r#"{"path":"src/lib.rs","line":7}"#;
    round_trip::<Location>(at, &["Location"]);
    round_trip::<Location>(r#"{"path":"src/lib.rs","line":null}"#, &["Location"]);
    let finding = format!(r#"{{"rule":"clippy::all","severity":"high","location":{at}}}"#);
    round_trip::<Finding>(&finding, &["Finding", "Location", "Severity"]);
    round_trip::<Finding>(
        r#"{"rule":"review","severity":"low","location":null}"#,
        &["Finding", "Severity"],
    );
    round_trip::<Assessment>(
        &format!(r#"{{"completion":"complete","findings":[{finding}]}}"#),
        &[
            "Assessment",
            "Completion",
            "Finding",
            "Location",
            "Severity",
        ],
    );
    let waiver = format!(
        r#"{{"rule":"clippy::all","scope":"src","max_severity":"high","window":{WINDOW},"approver":"will"}}"#
    );
    round_trip::<Waiver>(&waiver, &["DateWindow", "Severity", "Waiver"]);
    round_trip::<GatePolicy>(
        &format!(r#"{{"tolerated":"low","waivable":"high","waivers":[{waiver}]}}"#),
        &["DateWindow", "GatePolicy", "Severity", "Waiver"],
    );
}

#[test]
fn stacks() {
    let package = r#"{"name":"wolves","license":"permissive","dependencies":["serde"]}"#;
    round_trip::<PackageEntry>(package, &["LicenseClass", "PackageEntry"]);
    let owner = r#"{"domain":"policy","owner":"wolves"}"#;
    round_trip::<OwnershipEntry>(owner, &["OwnershipEntry"]);
    let license = r#"{"license":{"dependent":"wolves","dependency":"serde"}}"#;
    round_trip::<ExceptionSubject>(license, &["ExceptionSubject"]);
    let ownership = format!(r#"{{"ownership":{owner}}}"#);
    round_trip::<ExceptionSubject>(&ownership, &["ExceptionSubject"]);
    let exception =
        |subject: &str| format!(r#"{{"subject":{subject},"window":{WINDOW},"approver":"will"}}"#);
    let (first, second) = (exception(license), exception(&ownership));
    round_trip::<ExceptionEntry>(
        &first,
        &["DateWindow", "ExceptionEntry", "ExceptionSubject"],
    );
    round_trip::<StackLedger>(
        &format!(
            r#"{{"packages":[{package}],"ownership":[{owner}],"exceptions":[{first},{second}]}}"#
        ),
        &[
            "DateWindow",
            "ExceptionEntry",
            "ExceptionSubject",
            "LicenseClass",
            "OwnershipEntry",
            "PackageEntry",
            "StackLedger",
        ],
    );
}
