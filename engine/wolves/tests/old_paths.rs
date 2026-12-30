//! Every path that 0.1.3 had is still there, and leads to the same thing as the one that the docs show.
//!
//! The docs do not show these paths any more, and they go with 0.2.0. Until then, nobody who has written one need know.
//! Those of `security` are the same as before, so they are on the right.
#![cfg(feature = "alloc")]

/// Compiles only if both are one type.
fn same<A: ?Sized + Is<B>, B: ?Sized>() {}

trait Is<T: ?Sized> {}
impl<T: ?Sized> Is<T> for T {}

/// Compiles only if both are one function, since each has a type of its own.
fn same_function<F: Copy>(_: F, _: F) {}

#[test]
fn the_root_leads_to_what_the_docs_show() {
    same::<wolves::BoundedSecurityReport, wolves::security::BoundedSecurityReport>();
    same::<wolves::BudgetCeiling, wolves::policy::BudgetCeiling>();
    same::<wolves::Capability, wolves::policy::Capability>();
    same::<wolves::CapabilitySet, wolves::policy::CapabilitySet>();
    same::<wolves::Clearance, wolves::lineage::compact::Clearance>();
    same::<wolves::DataClassification, wolves::policy::DataClassification>();
    same::<wolves::FindingCategory, wolves::security::FindingCategory>();
    same::<wolves::FlowDenial, wolves::lineage::compact::FlowDenial>();
    same::<wolves::FlowViolation, wolves::lineage::compact::FlowViolation>();
    same::<wolves::Integrity, wolves::lineage::Integrity>();
    same::<wolves::MaskReport, wolves::security::MaskReport>();
    same::<wolves::PolicyDecision, wolves::policy::PolicyDecision>();
    same::<wolves::PolicyGrant, wolves::policy::PolicyGrant>();
    same::<wolves::PolicyRequest<'static>, wolves::policy::PolicyRequest<'static>>();
    same::<wolves::PolicyViolation, wolves::policy::PolicyViolation>();
    same::<wolves::PrincipalId, wolves::policy::PrincipalId>();
    same::<wolves::PrincipalIdError, wolves::policy::PrincipalIdError>();
    same::<wolves::Raiser<'static>, wolves::lineage::compact::Raiser<'static>>();
    same::<wolves::Reach, wolves::lineage::Reach>();
    same::<wolves::RedactionRecord, wolves::security::RedactionRecord>();
    same::<wolves::Rise, wolves::lineage::compact::Rise>();
    same::<wolves::SecurityAction, wolves::security::SecurityAction>();
    same::<wolves::SecurityFinding, wolves::security::SecurityFinding>();
    same::<wolves::SecurityReport, wolves::security::SecurityReport>();
    same::<wolves::SensitiveKind, wolves::security::SensitiveKind>();
    same::<wolves::Severity, wolves::security::Severity>();
    same::<wolves::SourceId, wolves::lineage::compact::SourceId>();
    same::<wolves::SourceSet, wolves::lineage::compact::SourceSet>();
    same::<wolves::Spoor, wolves::lineage::compact::Spoor>();
    same::<wolves::ToolAccessMode, wolves::policy::ToolAccessMode>();
    same::<wolves::ToolPolicy, wolves::policy::ToolPolicy>();
    same::<wolves::ToolPolicyError, wolves::policy::ToolPolicyError>();
    same::<wolves::Trail, wolves::lineage::compact::Trail>();
    same::<wolves::WolfgangConfig, wolves::security::WolfgangConfig>();
    same::<wolves::WolfgangConfigError, wolves::security::WolfgangConfigError>();
    same_function(wolves::evaluate_policy, wolves::policy::evaluate);
    assert_eq!(
        wolves::DEFAULT_MAX_SCAN_BYTES,
        wolves::security::DEFAULT_MAX_SCAN_BYTES
    );
    assert_eq!(
        wolves::DEFAULT_MAX_TOOL_ARG_BYTES,
        wolves::policy::DEFAULT_MAX_TOOL_ARG_BYTES
    );
    assert_eq!(
        wolves::MAX_BOUNDED_SECURITY_FINDINGS,
        wolves::security::MAX_BOUNDED_SECURITY_FINDINGS
    );
    assert_eq!(
        wolves::MAX_BOUNDED_SECURITY_REDACTIONS,
        wolves::security::MAX_BOUNDED_SECURITY_REDACTIONS
    );
    assert_eq!(
        wolves::MAX_PRINCIPAL_ID_BYTES,
        wolves::policy::MAX_PRINCIPAL_ID_BYTES
    );
    assert_eq!(wolves::MAX_SCAN_BYTES, wolves::security::MAX_SCAN_BYTES);
    assert_eq!(wolves::MAX_SOURCES, wolves::lineage::compact::MAX_SOURCES);
    assert_eq!(
        wolves::MAX_TOOL_ARG_BYTES,
        wolves::policy::MAX_TOOL_ARG_BYTES
    );
    assert_eq!(
        wolves::MAX_TOOL_NAME_BYTES,
        wolves::policy::MAX_TOOL_NAME_BYTES
    );
    assert_eq!(wolves::MIN_SCAN_BYTES, wolves::security::MIN_SCAN_BYTES);
}

#[test]
fn capability_leads_to_what_the_docs_show() {
    same::<wolves::capability::BudgetCeiling, wolves::policy::BudgetCeiling>();
    same::<wolves::capability::Capability, wolves::policy::Capability>();
    same::<wolves::capability::CapabilitySet, wolves::policy::CapabilitySet>();
    same::<wolves::capability::DataClassification, wolves::policy::DataClassification>();
    same::<wolves::capability::PolicyGrant, wolves::policy::PolicyGrant>();
    same::<wolves::capability::PrincipalId, wolves::policy::PrincipalId>();
    same::<wolves::capability::PrincipalIdError, wolves::policy::PrincipalIdError>();
    same::<wolves::capability::ToolAccessMode, wolves::policy::ToolAccessMode>();
    same::<wolves::capability::ToolPolicy, wolves::policy::ToolPolicy>();
    same::<wolves::capability::ToolPolicyError, wolves::policy::ToolPolicyError>();
    same_function(
        wolves::capability::is_valid_tool_name,
        wolves::policy::is_valid_tool_name,
    );
    assert_eq!(
        wolves::capability::DEFAULT_MAX_TOOL_ARG_BYTES,
        wolves::policy::DEFAULT_MAX_TOOL_ARG_BYTES
    );
    assert_eq!(
        wolves::capability::MAX_PRINCIPAL_ID_BYTES,
        wolves::policy::MAX_PRINCIPAL_ID_BYTES
    );
    assert_eq!(
        wolves::capability::MAX_TOOL_ARG_BYTES,
        wolves::policy::MAX_TOOL_ARG_BYTES
    );
    assert_eq!(
        wolves::capability::MAX_TOOL_NAME_BYTES,
        wolves::policy::MAX_TOOL_NAME_BYTES
    );
}

#[test]
fn decision_leads_to_what_the_docs_show() {
    same::<wolves::decision::PolicyDecision, wolves::policy::PolicyDecision>();
    same::<wolves::decision::PolicyRequest<'static>, wolves::policy::PolicyRequest<'static>>();
    same::<wolves::decision::PolicyViolation, wolves::policy::PolicyViolation>();
    same_function(wolves::decision::evaluate_policy, wolves::policy::evaluate);
}

#[test]
fn spoor_leads_to_what_the_docs_show() {
    same::<wolves::spoor::Clearance, wolves::lineage::compact::Clearance>();
    same::<wolves::spoor::FlowDenial, wolves::lineage::compact::FlowDenial>();
    same::<wolves::spoor::FlowViolation, wolves::lineage::compact::FlowViolation>();
    same::<wolves::spoor::Integrity, wolves::lineage::Integrity>();
    same::<wolves::spoor::Raiser<'static>, wolves::lineage::compact::Raiser<'static>>();
    same::<wolves::spoor::Reach, wolves::lineage::Reach>();
    same::<wolves::spoor::Rise, wolves::lineage::compact::Rise>();
    same::<wolves::spoor::SourceId, wolves::lineage::compact::SourceId>();
    same::<wolves::spoor::SourceSet, wolves::lineage::compact::SourceSet>();
    same::<wolves::spoor::Spoor, wolves::lineage::compact::Spoor>();
    same::<wolves::spoor::Trail, wolves::lineage::compact::Trail>();
    assert_eq!(
        wolves::spoor::MAX_SOURCES,
        wolves::lineage::compact::MAX_SOURCES
    );
}
