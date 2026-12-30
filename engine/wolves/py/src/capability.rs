//! Classes over `wolves::capability`. A principal is a `str`, and a set of capabilities a
//! `frozenset`.

use std::collections::BTreeSet;

use pyo3::{prelude::*, types::PyFrozenSet};
use wolves::{
    self as kernel, CapabilitySet, DEFAULT_MAX_TOOL_ARG_BYTES, MAX_TOOL_ARG_BYTES,
    MAX_TOOL_NAME_BYTES, PrincipalId, PrincipalIdError, ToolAccessMode, ToolPolicyError,
    relay::{MAX_BOUNDS_TOOLS, MAX_RELAY_BYTES},
};

use crate::{
    convert::{Arg, Argument, Checked, Many, exact_str, from_json, number, text},
    error::{Coded, invalid},
};

impl Coded for ToolPolicyError {
    fn code(&self) -> &'static str {
        match self {
            Self::ArgLimitOutOfRange { .. } => "out_of_range",
            Self::InvalidToolName { .. } => "invalid_tool_name",
        }
    }

    fn message(&self) -> String {
        match self {
            Self::ArgLimitOutOfRange { .. } => format!("expected 1 to {MAX_TOOL_ARG_BYTES}"),
            Self::InvalidToolName { .. } => self.to_string(),
        }
    }
}

impl Coded for PrincipalIdError {
    fn code(&self) -> &'static str {
        match self {
            Self::Empty => "empty",
            Self::TooLong { .. } => "too_long",
            Self::InvalidCharacters => "invalid_character",
        }
    }
}

name!(PrincipalId, kernel::MAX_PRINCIPAL_ID_BYTES);

impl Argument for CapabilitySet {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        let atoms = Many::<_, { wolves::Capability::ALL.len() }>::read(object)?.0;
        Ok(Self::from_slice(&atoms))
    }
}

choice! {
    /// Atomic authority over one kind of operation.
    Capability(kernel::Capability) in "wolves" {
        ModelRoute = "model_route",
        ToolInvoke = "tool_invoke",
        DataEgress = "data_egress",
        StorageRead = "storage_read",
        StorageWrite = "storage_write",
        PolicyMutate = "policy_mutate",
        AgentLoop = "agent_loop",
        DomainPlugin = "domain_plugin",
    }
}

choice! {
    /// Sensitivity of data, in order. Restricted data never leaves the trust boundary.
    ord DataClassification(kernel::DataClassification) in "wolves" {
        Public = "public",
        Internal = "internal",
        Confidential = "confidential",
        Restricted = "restricted",
    }
}

pub(crate) fn atoms(py: Python<'_>, set: CapabilitySet) -> PyResult<Bound<'_, PyFrozenSet>> {
    PyFrozenSet::new(py, set.iter().map(Capability::from))
}

pub(crate) struct ToolName(pub(crate) String);

impl Argument for ToolName {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        // The policy checks the rest.
        text(object, MAX_TOOL_NAME_BYTES).map(|name| Self(name.to_owned()))
    }
}

/// Name of a tool that somebody asks for, which is untrusted. One that is too long for any tool is
/// read as an empty one. The kernel denies both.
pub(crate) fn asked_tool<'a>(name: &'a Bound<'_, PyAny>) -> PyResult<&'a str> {
    if exact_str(name)?.len()? > MAX_TOOL_NAME_BYTES {
        return Ok("");
    }
    text(name, MAX_TOOL_NAME_BYTES)
}

type Tools = Arg<Many<ToolName, MAX_BOUNDS_TOOLS>>;

/// Refuses more tools than a [`Many`] gives. With this, the JSON of every grant is within its limit.
fn few_tools(policy: &kernel::ToolPolicy) -> PyResult<()> {
    match &policy.mode {
        ToolAccessMode::AllowList(tools) | ToolAccessMode::DenyList(tools)
            if tools.len() > MAX_BOUNDS_TOOLS =>
        {
            let message = format!("more than {MAX_BOUNDS_TOOLS} tools");
            Err(invalid("too_many", message))
        }
        _ => Ok(()),
    }
}

/// Limit on argument bytes. The kernel refuses what is an integer but not a limit.
struct ArgLimit(usize);

impl Argument for ArgLimit {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        number(object, |bytes| Some(Self(bytes)), 1, MAX_TOOL_ARG_BYTES)
    }
}

fn policy(
    mode: fn(BTreeSet<String>) -> ToolAccessMode,
    tools: Tools,
    max_arg_bytes: usize,
) -> PyResult<ToolPolicy> {
    let policy = kernel::ToolPolicy {
        mode: mode(tools.0.0.into_iter().map(|name| name.0).collect()),
        max_arg_bytes,
    };
    policy.validate().checked()?;
    Ok(ToolPolicy(policy))
}

value! {
    /// Which tools may be called, and how large their arguments may be.
    ToolPolicy(kernel::ToolPolicy) in "wolves";

    /// Permit no tool.
    #[staticmethod]
    fn deny_all() -> Self {
        Self(kernel::ToolPolicy::deny_all())
    }

    /// Permit these tools and no others.
    #[staticmethod]
    #[pyo3(signature = (tools, *, max_arg_bytes = Arg(ArgLimit(DEFAULT_MAX_TOOL_ARG_BYTES))))]
    fn allow_only(tools: Tools, max_arg_bytes: Arg<ArgLimit>) -> PyResult<Self> {
        policy(ToolAccessMode::AllowList, tools, max_arg_bytes.0.0)
    }

    /// Permit every tool but these.
    #[staticmethod]
    #[pyo3(signature = (tools, *, max_arg_bytes = Arg(ArgLimit(DEFAULT_MAX_TOOL_ARG_BYTES))))]
    fn deny_only(tools: Tools, max_arg_bytes: Arg<ArgLimit>) -> PyResult<Self> {
        policy(ToolAccessMode::DenyList, tools, max_arg_bytes.0.0)
    }

    #[getter]
    fn mode(&self) -> &'static str {
        match self.0.mode {
            ToolAccessMode::DenyAll => "deny_all",
            ToolAccessMode::AllowList(_) => "allow_list",
            ToolAccessMode::DenyList(_) => "deny_list",
        }
    }

    #[getter]
    fn tools<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyFrozenSet>> {
        match &self.0.mode {
            ToolAccessMode::DenyAll => PyFrozenSet::empty(py),
            ToolAccessMode::AllowList(tools) | ToolAccessMode::DenyList(tools) => {
                PyFrozenSet::new(py, tools)
            }
        }
    }

    #[getter]
    fn max_arg_bytes(&self) -> usize {
        self.0.max_arg_bytes
    }

    fn is_tool_allowed(&self, name: &Bound<'_, PyAny>) -> PyResult<bool> {
        Ok(self.0.is_tool_allowed(asked_tool(name)?))
    }

    /// Permit what both permit. Two denylists are refused if they hold more than 256 tools together.
    fn attenuate(&self, other: Arg<Py<ToolPolicy>>) -> PyResult<Self> {
        let policy = self.0.attenuate(&other.0.get().0).checked()?;
        few_tools(&policy)?;
        Ok(Self(policy))
    }
}

value! {
    /// Ceilings on what an operation may spend. `None` is no ceiling.
    BudgetCeiling(kernel::BudgetCeiling) in "wolves";

    #[new]
    #[pyo3(signature = (*, max_cost_micro_usd = Arg(None), max_tokens = Arg(None), max_tool_calls = Arg(None)))]
    fn new(
        max_cost_micro_usd: Arg<Option<u64>>,
        max_tokens: Arg<Option<u32>>,
        max_tool_calls: Arg<Option<u16>>,
    ) -> Self {
        Self(kernel::BudgetCeiling {
            max_cost_micro_usd: max_cost_micro_usd.0,
            max_tokens: max_tokens.0,
            max_tool_calls: max_tool_calls.0,
        })
    }

    #[getter]
    fn max_cost_micro_usd(&self) -> Option<u64> {
        self.0.max_cost_micro_usd
    }

    #[getter]
    fn max_tokens(&self) -> Option<u32> {
        self.0.max_tokens
    }

    #[getter]
    fn max_tool_calls(&self) -> Option<u16> {
        self.0.max_tool_calls
    }

    fn attenuate(&self, other: Arg<kernel::BudgetCeiling>) -> Self {
        Self(self.0.attenuate(&other.0))
    }
}

value! {
    /// What one principal may do. By default it has no capability and may call no tool. Without a
    /// ceiling for egress, `DATA_EGRESS` lets public data leave. Without a budget, spending has no
    /// limit.
    PolicyGrant(kernel::PolicyGrant) in "wolves";

    #[new]
    #[pyo3(signature = (
        principal,
        *,
        capabilities = Arg(CapabilitySet::EMPTY),
        max_egress_classification = Arg(kernel::DataClassification::Public),
        tool_policy = Arg(kernel::ToolPolicy::deny_all()),
        budget = Arg(kernel::BudgetCeiling::default()),
    ))]
    fn new(
        principal: Arg<PrincipalId>,
        capabilities: Arg<CapabilitySet>,
        max_egress_classification: Arg<kernel::DataClassification>,
        tool_policy: Arg<kernel::ToolPolicy>,
        budget: Arg<kernel::BudgetCeiling>,
    ) -> Self {
        Self(kernel::PolicyGrant {
            principal: principal.0,
            capabilities: capabilities.0,
            max_egress_classification: max_egress_classification.0,
            tool_policy: tool_policy.0,
            budget: budget.0,
        })
    }

    /// Decode a grant of at most 131072 bytes and 256 different tools. The bytes are counted before
    /// anything is read. Names are checked, and repeated tools dropped, after they are copied.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        let grant: kernel::PolicyGrant = from_json(json, MAX_RELAY_BYTES)?;
        few_tools(&grant.tool_policy)?;
        Ok(Self(grant))
    }

    #[getter]
    fn principal(&self) -> &str {
        self.0.principal.as_str()
    }

    #[getter]
    fn capabilities<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyFrozenSet>> {
        atoms(py, self.0.capabilities)
    }

    #[getter]
    fn max_egress_classification(&self) -> DataClassification {
        self.0.max_egress_classification.into()
    }

    #[getter]
    fn tool_policy(&self) -> ToolPolicy {
        self.0.tool_policy.clone().into()
    }

    #[getter]
    fn budget(&self) -> BudgetCeiling {
        self.0.budget.into()
    }

    /// The most that both grants permit, for the principal of `narrower`. Two denylists are refused
    /// if they hold more than 256 tools together.
    fn attenuate(&self, narrower: Arg<Py<PolicyGrant>>) -> PyResult<Self> {
        let grant = self.0.attenuate(&narrower.0.get().0).checked()?;
        few_tools(&grant.tool_policy)?;
        Ok(Self(grant))
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Capability>()?;
    m.add_class::<DataClassification>()?;
    m.add_class::<ToolPolicy>()?;
    m.add_class::<BudgetCeiling>()?;
    m.add_class::<PolicyGrant>()
}
