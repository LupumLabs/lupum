//! Classes over `wolves::decision`.

use std::num::NonZeroU32;

use pyo3::{
    exceptions::PyTypeError,
    prelude::*,
    types::{PyFrozenSet, PyString, PyTuple},
};
use wolves::{self as kernel, CapabilitySet};

use crate::{
    capability::{DataClassification, PolicyGrant, asked_tool, atoms},
    class::kind,
    convert::{Arg, Argument, exact_str, number, tuple},
};

impl Argument for NonZeroU32 {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        number(object, Self::new, 1, u32::MAX)
    }
}

/// Untrusted text of any length. It stays the caller's own string and is not copied.
struct ToolName(Py<PyString>);

impl Argument for ToolName {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        asked_tool(object)?;
        Ok(Self(exact_str(object)?.clone().unbind()))
    }
}

/// One operation, as its caller describes it.
#[pyclass(frozen, module = "wolves")]
pub(crate) struct PolicyRequest {
    // Without its tool name, which it would borrow.
    request: kernel::PolicyRequest<'static>,
    tool_name: Option<ToolName>,
}

impl PolicyRequest {
    fn tool<'a>(&'a self, py: Python<'a>) -> PyResult<Option<&'a str>> {
        let name = self.tool_name.as_ref();
        name.map(|name| asked_tool(name.0.bind(py))).transpose()
    }
}

#[pymethods]
impl PolicyRequest {
    #[new]
    #[pyo3(signature = (
        required_capabilities,
        data_classification,
        is_external_egress,
        *,
        sensitive_masking_active = Arg(false),
        tool_name = Arg(None),
        tool_arg_bytes = Arg(None),
        estimated_cost_micro_usd = Arg(None),
        estimated_tokens = Arg(None),
        tool_call_count = Arg(None),
    ))]
    #[expect(clippy::too_many_arguments, reason = "They are keywords in Python")]
    fn new(
        required_capabilities: Arg<CapabilitySet>,
        data_classification: Arg<kernel::DataClassification>,
        is_external_egress: Arg<bool>,
        sensitive_masking_active: Arg<bool>,
        tool_name: Arg<Option<ToolName>>,
        tool_arg_bytes: Arg<Option<usize>>,
        estimated_cost_micro_usd: Arg<Option<u64>>,
        estimated_tokens: Arg<Option<u32>>,
        tool_call_count: Arg<Option<NonZeroU32>>,
    ) -> Self {
        Self {
            request: kernel::PolicyRequest {
                required_capabilities: required_capabilities.0,
                data_classification: data_classification.0,
                is_external_egress: is_external_egress.0,
                sensitive_masking_active: sensitive_masking_active.0,
                tool_name: None,
                tool_arg_bytes: tool_arg_bytes.0,
                estimated_cost_micro_usd: estimated_cost_micro_usd.0,
                estimated_tokens: estimated_tokens.0,
                tool_call_count: tool_call_count.0,
            },
            tool_name: tool_name.0,
        }
    }

    #[getter]
    fn required_capabilities<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyFrozenSet>> {
        atoms(py, self.request.required_capabilities)
    }

    #[getter]
    fn data_classification(&self) -> DataClassification {
        self.request.data_classification.into()
    }

    #[getter]
    fn is_external_egress(&self) -> bool {
        self.request.is_external_egress
    }

    #[getter]
    fn sensitive_masking_active(&self) -> bool {
        self.request.sensitive_masking_active
    }

    #[getter]
    fn tool_name<'py>(&self, py: Python<'py>) -> Option<Bound<'py, PyString>> {
        let name = self.tool_name.as_ref()?;
        Some(name.0.bind(py).clone())
    }

    #[getter]
    fn tool_arg_bytes(&self) -> Option<usize> {
        self.request.tool_arg_bytes
    }

    #[getter]
    fn estimated_cost_micro_usd(&self) -> Option<u64> {
        self.request.estimated_cost_micro_usd
    }

    #[getter]
    fn estimated_tokens(&self) -> Option<u32> {
        self.request.estimated_tokens
    }

    #[getter]
    fn tool_call_count(&self) -> Option<u32> {
        self.request.tool_call_count.map(NonZeroU32::get)
    }

    fn __eq__(&self, py: Python<'_>, other: PyRef<'_, Self>) -> PyResult<bool> {
        let same_tool = match (self.tool_name(py), other.tool_name(py)) {
            // As Python compares them, which encodes neither.
            (Some(name), Some(other)) => PyAnyMethods::eq(name.as_any(), other)?,
            (None, None) => true,
            _ => false,
        };
        Ok(same_tool && self.request == other.request)
    }

    // The tool name is untrusted text, so it is not shown.
    fn __repr__(&self) -> String {
        format!("PolicyRequest(tool={})", self.tool_name.is_some())
    }

    fn __copy__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    fn __deepcopy__(slf: Py<Self>, _memo: &Bound<'_, PyAny>) -> Py<Self> {
        slf
    }
}

value! {
    /// One reason why an operation is denied. It never holds untrusted text.
    PolicyViolation(kernel::PolicyViolation) in "wolves";

    #[getter]
    fn kind(&self) -> PyResult<String> {
        kind(&self.0)
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }
}

value! {
    /// Answer to a request. Ask `is_allowed`, because the object itself is not a truth value.
    PolicyDecision(kernel::PolicyDecision) in "wolves";

    #[getter]
    fn is_allowed(&self) -> bool {
        self.0.is_allowed()
    }

    #[getter]
    fn violations<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.violations().iter().cloned().map(PolicyViolation))
    }

    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err("a PolicyDecision has no truth value, use is_allowed"))
    }
}

/// Decide whether `grant` permits `request`. Lists every violation, in a fixed order.
#[pyfunction]
fn evaluate_policy(
    grant: Arg<Py<PolicyGrant>>,
    request: Arg<Py<PolicyRequest>>,
    py: Python<'_>,
) -> PyResult<PolicyDecision> {
    let described = request.0.get();
    let request = kernel::PolicyRequest {
        tool_name: described.tool(py)?,
        ..described.request.clone()
    };
    Ok(PolicyDecision(kernel::evaluate_policy(
        &grant.0.get().0,
        &request,
        None,
    )))
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<PolicyRequest>()?;
    m.add_class::<PolicyViolation>()?;
    m.add_class::<PolicyDecision>()?;
    m.add_function(wrap_pyfunction!(evaluate_policy, m)?)
}
