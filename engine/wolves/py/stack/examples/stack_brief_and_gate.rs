//! A project declares its packages, licenses, and owners. An agent gets the brief, and one gate
//! judges the audit together with the findings of a review.
//!
//! Run it with `cargo run --example stack_brief_and_gate`.

use std::error::Error;

use wolves::{
    policy::PrincipalId,
    scope::{PathScope, ScopePath},
    security::Severity,
};
use wolves_stack::{
    assessment::{
        Assessment, Completion, Finding, GatePolicy, Location, Outcome, RuleId, Waiver,
        from_priority,
    },
    date::{CalendarDate, DateWindow},
    stack::{
        CapabilityDomain, ExceptionEntry, ExceptionSubject, LicenseClass, OwnershipEntry,
        PackageEntry, PackageName, StackError, StackLedger, render_brief,
    },
};

fn package(name: &str, license: LicenseClass, on: &[&str]) -> Result<PackageEntry, StackError> {
    let on: Result<Vec<_>, _> = on.iter().map(PackageName::new).collect();
    PackageEntry::new(PackageName::new(name)?, license, on?)
}

fn owner(domain: &str, owner: &str) -> Result<OwnershipEntry, StackError> {
    let domain = CapabilityDomain::new(domain)?;
    Ok(OwnershipEntry::new(domain, PackageName::new(owner)?))
}

/// Every step is asserted, so the example fails if it does not hold.
pub fn main() -> Result<(), Box<dyn Error>> {
    // A host reads its own manifests and maps the license texts to classes.
    let packages = [
        package("gateway", LicenseClass::Permissive, &["policy", "scanner"])?,
        package("policy", LicenseClass::Permissive, &[])?,
        package("scanner", LicenseClass::NetworkCopyleft, &["policy"])?,
        package("mcp", LicenseClass::Permissive, &["policy"])?,
    ];
    let owners = [
        owner("secret-scanning", "scanner")?,
        owner("secret-scanning", "mcp")?,
        owner("authorization", "policy")?,
    ];
    let june = |day| CalendarDate::new(2026, 6, day);
    let approver = PrincipalId::new("lead@example")?;

    println!("Without exceptions:\n");
    let bare = StackLedger::new(packages.clone(), owners.clone(), [])?;
    println!("{}", render_brief(&bare, june(1)?));
    let strict = GatePolicy::STRICT;
    let verdict = strict.evaluate(&bare.assess(june(1)?), june(1)?);
    assert_eq!(verdict.outcome(), Outcome::Block);
    assert_eq!(verdict.blocking().len(), 2);

    // Someone answers for both, until the second scanner is gone.
    let window = DateWindow::new(june(1)?, june(14)?)?;
    let accept = |subject| ExceptionEntry::new(subject, window, approver.clone());
    let ledger = StackLedger::new(
        packages,
        owners,
        [
            accept(ExceptionSubject::License {
                dependent: PackageName::new("gateway")?,
                dependency: PackageName::new("scanner")?,
            }),
            accept(ExceptionSubject::Ownership {
                domain: CapabilityDomain::new("secret-scanning")?,
                owner: PackageName::new("mcp")?,
            }),
        ],
    )?;
    println!("With exceptions, on the last day of their window:\n");
    println!("{}", render_brief(&ledger, june(14)?));

    // A review adds its own findings, and one gate judges everything.
    let race = Finding::new(
        RuleId::new("review.data-race")?,
        from_priority("P1").expect("P1 is a priority"),
        Some(Location::new(
            ScopePath::new("mcp/src/session.rs")?,
            core::num::NonZeroU32::new(88),
        )),
    );
    let judge = |gate: &GatePolicy, completion, day| {
        let stack = ledger.assess(day);
        let findings = stack.findings().iter().chain([&race]).cloned();
        // The whole is complete only if both parts are.
        let completion = if stack.completion() == Completion::Complete {
            completion
        } else {
            Completion::Incomplete
        };
        Assessment::new(completion, findings).map(|all| gate.evaluate(&all, day))
    };
    let waived = strict.clone().with_waivers(
        Severity::High,
        [Waiver::new(
            RuleId::new("review.data-race")?,
            PathScope::parse("mcp/src")?,
            Severity::High,
            // Longer than the exceptions of the ledger.
            DateWindow::new(june(1)?, june(30)?)?,
            approver.clone(),
        )],
    )?;

    println!("One gate:\n");
    for (what, gate, completion, day, outcome, blocking) in [
        (
            "no waiver",
            &strict,
            Completion::Complete,
            14,
            Outcome::Block,
            1,
        ),
        (
            "waived",
            &waived,
            Completion::Complete,
            14,
            Outcome::PassWithWaivers,
            0,
        ),
        (
            "waived, review cut short",
            &waived,
            Completion::Incomplete,
            14,
            Outcome::Block,
            0,
        ),
        (
            "waived, but the exceptions of the ledger have ended",
            &waived,
            Completion::Complete,
            15,
            Outcome::Block,
            2,
        ),
    ] {
        let verdict = judge(gate, completion, june(day)?)?;
        println!(
            "- {what}: {:?}, {} blocking",
            verdict.outcome(),
            verdict.blocking().len()
        );
        assert_eq!(verdict.outcome(), outcome);
        assert_eq!(verdict.blocking().len(), blocking);
    }
    Ok(())
}
