//! A lead agent hands work to others. Authority narrows, what was read is not forgotten, and no
//! two agents may write to the same place.
//!
//! Run it with `cargo run --example delegated_swarm`.

use std::error::Error;

use wolves::{
    lineage::{Clearance, Integrity, Lineage, Reach, SourceName, Sources},
    policy::{
        BudgetCeiling, Capability, CapabilitySet, DataClassification, PolicyDecision, PolicyGrant,
        PolicyRequest, PolicyViolation, PrincipalId, ToolPolicy, evaluate,
    },
    relay::{Bounds, Relay, RelayError},
    scope::{LeaseError, LeaseTable, PathScope, ScopeError, ScopeSet},
};

/// Tools, scopes, and tool calls that a principal asks for.
struct Ask<'a>(&'a str, &'a [&'a str], &'a [&'a str], u16);

fn scopes(names: &[&str]) -> Result<ScopeSet, ScopeError> {
    let scopes: Result<Vec<_>, _> = names.iter().map(PathScope::parse).collect();
    ScopeSet::new(scopes?)
}

fn bounds(Ask(name, tools, writes, calls): Ask<'_>) -> Result<Bounds, Box<dyn Error>> {
    let grant = PolicyGrant {
        principal: PrincipalId::new(name)?,
        capabilities: CapabilitySet::from_slice(&[
            Capability::ToolInvoke,
            Capability::DataEgress,
            Capability::StorageWrite,
        ]),
        max_egress_classification: DataClassification::Confidential,
        tool_policy: ToolPolicy::allow_only(tools.iter().copied(), 4096)?,
        budget: BudgetCeiling {
            max_tool_calls: Some(calls),
            ..BudgetCeiling::default()
        },
    };
    // The most that any sink of this principal may accept.
    let clearance = Clearance::new(
        DataClassification::Confidential,
        Integrity::Untrusted,
        Sources::EMPTY,
        Reach::External,
    );
    Ok(Bounds::new(
        grant,
        scopes(writes)?,
        clearance,
        Lineage::PRISTINE,
    )?)
}

/// A first call of one tool, with internal data that stays on this host.
fn call(tool: &str) -> PolicyRequest<'_> {
    let mut request = PolicyRequest::new(
        CapabilitySet::from_slice(&[Capability::ToolInvoke]),
        DataClassification::Internal,
        false,
    );
    request.tool_name = Some(tool);
    request.tool_arg_bytes = Some(64);
    request.tool_call_count = core::num::NonZeroU32::new(1);
    request
}

/// What the grant of a principal says. It knows nothing of what the principal has read.
fn decide(relay: &Relay, request: &PolicyRequest<'_>) -> PolicyDecision {
    evaluate(relay.bounds().grant(), request, None)
}

/// Every step is asserted, so the example fails if it does not hold.
pub fn main() -> Result<(), Box<dyn Error>> {
    // The host trusts these bounds, because it wrote them. Everything below derives from them.
    let tools = ["search", "read_mail", "send_mail", "edit"];
    let lead = Relay::root(bounds(Ask("agent:lead", &tools, &["src", "docs"], 40))?);
    let mut lead_trail = lead.start_trail();

    println!("1. Delegation narrows");
    let coder = lead.delegate(
        &lead_trail,
        &bounds(Ask(
            "agent:coder",
            &["edit", "deploy"],
            &["src/engine", "infra"],
            99,
        ))?,
    )?;
    for scope in coder.bounds().writes().as_slice() {
        println!("   coder may write under {scope}, and call `edit`");
    }
    assert!(coder.bounds().is_within(lead.bounds()));
    assert_eq!(coder.bounds().writes(), &scopes(&["src/engine"])?);
    assert_eq!(coder.bounds().grant().budget.max_tool_calls, Some(40));
    // It asked for `deploy`, which the lead does not have either.
    assert!(decide(&coder, &call("edit")).is_allowed());
    assert!(!decide(&coder, &call("deploy")).is_allowed());

    println!(
        "2. Any two of private data, untrusted content, and a way out are fine. Not all three"
    );
    let from = |name| SourceName::new(name).map(Sources::from);
    let mail = Lineage::new(
        DataClassification::Confidential,
        Integrity::Trusted,
        from("mailbox")?,
    );
    let page = Lineage::new(
        DataClassification::Public,
        Integrity::Untrusted,
        from("web")?,
    );
    // A post is public and may repeat what a page says. A mail may hold private data, so no page
    // may have had a say in it.
    let sink = |level, integrity| Clearance::new(level, integrity, Sources::EMPTY, Reach::External);
    let post = sink(DataClassification::Public, Integrity::Untrusted);
    let send = sink(DataClassification::Confidential, Integrity::Trusted);
    assert!(post.admit(&page).is_ok() && send.admit(&mail).is_ok());
    let note = Clearance::new(
        DataClassification::Confidential,
        Integrity::Untrusted,
        Sources::EMPTY,
        Reach::Local,
    );
    assert!(note.admit(&page.join(&mail)).is_ok());

    lead_trail.raise(&page);
    // The page is part of what the next agent knows, because the lead tells it what to do.
    let clerk = lead.delegate(
        &lead_trail,
        &bounds(Ask(
            "agent:clerk",
            &["read_mail", "send_mail"],
            &["docs"],
            5,
        ))?,
    )?;
    let mut clerk_trail = clerk.start_trail();
    clerk_trail.raise(&mail);
    // A mail takes confidential data off this host, and the request has to say so.
    let mut sending = call("send_mail");
    sending.data_classification = DataClassification::Confidential;
    sending.is_external_egress = true;
    assert_eq!(
        decide(&clerk, &sending).violations(),
        [PolicyViolation::ConfidentialEgressRequiresMasking]
    );
    sending.sensitive_masking_active = true;
    // Now the grant allows it. The trail does not.
    assert!(decide(&clerk, &sending).is_allowed());
    for (name, sink) in [("post", post), ("send_mail", send)] {
        let denial = sink
            .attenuate(clerk.bounds().clearance())
            .admit(clerk_trail.current())
            .expect_err("the clerk has seen a page and the mailbox");
        println!("   {name}: {denial}");
    }

    println!("3. One writer for each place");
    let mut leases = LeaseTable::new();
    leases.grant(coder.bounds().write_lease())?;
    leases.grant(clerk.bounds().write_lease())?;
    let tidier = lead.delegate(
        &lead_trail,
        &bounds(Ask("agent:tidier", &["edit"], &["src"], 5))?,
    )?;
    match leases.grant(tidier.bounds().write_lease()) {
        Err(LeaseError::Conflict(conflict)) => println!("   {conflict}"),
        other => panic!("expected a conflict, not {other:?}"),
    }
    let engine = wolves::scope::ScopePath::new("src/engine/lib.rs")?;
    assert!(leases.permits(coder.bounds().principal(), &engine));
    assert!(!leases.permits(tidier.bounds().principal(), &engine));
    leases.release(coder.bounds().principal());
    leases.grant(tidier.bounds().write_lease())?;
    assert!(leases.permits(tidier.bounds().principal(), &engine));

    println!("4. A result that would outgrow a limit is refused, not cut");
    let denying = |name: &str, letter: char| -> Result<Bounds, Box<dyn Error>> {
        let wide = bounds(Ask(name, &["edit"], &["src"], 5))?;
        let mut grant = wide.grant().clone();
        let tools = (0..200).map(|index| format!("{letter}{index}"));
        grant.tool_policy = ToolPolicy {
            mode: wolves::policy::ToolAccessMode::DenyList(tools.collect()),
            max_arg_bytes: 4096,
        };
        Ok(Bounds::new(
            grant,
            wide.writes().clone(),
            wide.clearance().clone(),
            wide.floor().clone(),
        )?)
    };
    let other = Relay::root(denying("agent:a", 'a')?);
    let refusal = other
        .delegate(&other.start_trail(), &denying("agent:b", 'b')?)
        .expect_err("400 denied tools are more than a policy holds");
    assert_eq!(refusal, RelayError::TooManyTools);
    println!("   {refusal}");
    Ok(())
}
