//! Classes over `wolves_stack::assessment`, and the severity it shares with `wolves::security`. A
//! rule is a `str`. A location is the `path` and `line` of its finding.

use std::num::NonZeroU32;

use pyo3::{exceptions::PyTypeError, prelude::*, types::PyTuple};
use wolves::{
    self as root, PrincipalId,
    scope::{PathScope, ScopePath},
};
use wolves_stack::{
    assessment::{
        self as kernel, AssessmentError, Completion, Location, MAX_FINDINGS, MAX_WAIVERS, RuleId,
    },
    date::{self, CalendarDate},
};

use crate::{
    convert::{Arg, Checked, MAX_JSON_BYTES, MAX_VARIANT_CHARS, Many, from_json, text, tuple},
    date::DateWindow,
    error::{Coded, invalid},
};

impl Coded for AssessmentError {
    fn code(&self) -> &'static str {
        match self {
            Self::EmptyRule => "empty",
            Self::RuleTooLong { .. } => "too_long",
            Self::InvalidRuleByte { .. } => "invalid_character",
            Self::TooManyFindings | Self::TooManyWaivers => "too_many",
        }
    }
}

name!(RuleId, kernel::MAX_RULE_ID_BYTES);

choice! {
    /// How serious a finding is, in order.
    ord Severity(root::Severity) in "wolves" {
        Low = "low",
        Medium = "medium",
        High = "high",
        Critical = "critical",
    }

    /// Its name in review vocabulary: `P0`, `P1`, `P2`, or `note`.
    #[getter]
    fn priority(&self) -> &'static str {
        kernel::priority((*self).into())
    }

    /// The level that `priority` names exactly so.
    #[staticmethod]
    fn from_priority(name: &Bound<'_, PyAny>) -> PyResult<Self> {
        kernel::from_priority(text(name, MAX_VARIANT_CHARS)?)
            .map(Self::from)
            .ok_or_else(|| invalid("unknown_name", "not the name of a priority"))
    }
}

choice! {
    /// What a verdict comes to. Compare it, because the object itself is not a truth value.
    Outcome(kernel::Outcome) in "wolves.assessment" {
        Pass = "pass",
        PassWithWaivers = "pass_with_waivers",
        Block = "block",
    }

    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err("an Outcome has no truth value, compare it"))
    }
}

value! {
    /// One violation of a rule, with or without a place.
    hash Finding(kernel::Finding) in "wolves.assessment";

    #[new]
    #[pyo3(signature = (rule, severity, *, path = Arg(None), line = Arg(None)))]
    fn new(
        rule: Arg<RuleId>,
        severity: Arg<root::Severity>,
        path: Arg<Option<ScopePath>>,
        line: Arg<Option<NonZeroU32>>,
    ) -> PyResult<Self> {
        let location = match (path.0, line.0) {
            (Some(path), line) => Some(Location::new(path, line)),
            (None, None) => None,
            (None, Some(_)) => return Err(invalid("line_without_path", "a line needs a path")),
        };
        Ok(Self(kernel::Finding::new(rule.0, severity.0, location)))
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn rule(&self) -> &str {
        self.0.rule().as_str()
    }

    #[getter]
    fn severity(&self) -> Severity {
        self.0.severity().into()
    }

    #[getter]
    fn path(&self) -> Option<&str> {
        self.0.location().map(|location| location.path().as_str())
    }

    #[getter]
    fn line(&self) -> Option<u32> {
        self.0.location()?.line().map(NonZeroU32::get)
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }
}

value! {
    /// Findings, and whether whoever looked for them got to the end.
    hash Assessment(kernel::Assessment) in "wolves.assessment";

    #[new]
    #[pyo3(signature = (findings, *, complete))]
    fn new(
        findings: Arg<Many<kernel::Finding, MAX_FINDINGS>>,
        complete: Arg<bool>,
    ) -> PyResult<Self> {
        let completion = if complete.0 {
            Completion::Complete
        } else {
            Completion::Incomplete
        };
        kernel::Assessment::new(completion, findings.0.0).checked().map(Self)
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn complete(&self) -> bool {
        self.0.completion() == Completion::Complete
    }

    /// The findings, the most severe first.
    #[getter]
    fn findings<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.findings().iter().cloned().map(Finding))
    }
}

value! {
    /// Accepted exception to one rule in one scope, for a window of days.
    hash Waiver(kernel::Waiver) in "wolves.assessment";

    #[new]
    #[pyo3(signature = (rule, *, scope, max_severity, window, approver))]
    fn new(
        rule: Arg<RuleId>,
        scope: Arg<PathScope>,
        max_severity: Arg<root::Severity>,
        window: Arg<date::DateWindow>,
        approver: Arg<PrincipalId>,
    ) -> Self {
        Self(kernel::Waiver::new(rule.0, scope.0, max_severity.0, window.0, approver.0))
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn rule(&self) -> &str {
        self.0.rule().as_str()
    }

    #[getter]
    fn scope(&self) -> &str {
        self.0.scope().as_str()
    }

    #[getter]
    fn max_severity(&self) -> Severity {
        self.0.max_severity().into()
    }

    #[getter]
    fn window(&self) -> DateWindow {
        self.0.window().into()
    }

    #[getter]
    fn approver(&self) -> &str {
        self.0.approver().as_str()
    }

    /// Whether this is a waiver of `finding` on the day `today`.
    fn covers(&self, finding: Arg<Py<Finding>>, today: Arg<CalendarDate>) -> bool {
        self.0.covers(&finding.0.get().0, today.0)
    }
}

value! {
    /// What a gate lets through. By default, no finding.
    hash GatePolicy(kernel::GatePolicy) in "wolves.assessment";

    #[new]
    #[pyo3(signature = (*, tolerated = Arg(None), waivable = Arg(None), waivers = Arg(Many::default())))]
    fn new(
        tolerated: Arg<Option<root::Severity>>,
        waivable: Arg<Option<root::Severity>>,
        waivers: Arg<Many<kernel::Waiver, MAX_WAIVERS>>,
    ) -> PyResult<Self> {
        let gate = tolerated.0.map_or(kernel::GatePolicy::STRICT, kernel::GatePolicy::tolerating);
        match waivable.0 {
            Some(waivable) => gate.with_waivers(waivable, waivers.0.0).checked().map(Self),
            None if waivers.0.0.is_empty() => Ok(Self(gate)),
            // They would excuse nothing. The decoder refuses them for the same reason.
            None => Err(invalid(
                "waivers_without_waivable",
                "waivers without a waivable severity",
            )),
        }
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    /// The highest severity that passes without a waiver.
    #[getter]
    fn tolerated(&self) -> Option<Severity> {
        self.0.tolerated().map(Severity::from)
    }

    /// The highest severity that a waiver can excuse.
    #[getter]
    fn waivable(&self) -> Option<Severity> {
        self.0.waivable().map(Severity::from)
    }

    #[getter]
    fn waivers<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.waivers().iter().cloned().map(Waiver))
    }

    /// Judge `assessment` on the day `today`, which the caller supplies.
    fn evaluate(&self, assessment: Arg<Py<Assessment>>, today: Arg<CalendarDate>) -> Verdict {
        Verdict(self.0.evaluate(&assessment.0.get().0, today.0))
    }
}

value! {
    /// Judgment of a gate. Ask `passes`, because the object itself is not a truth value.
    hash Verdict(kernel::Verdict) in "wolves.assessment";

    #[getter]
    fn outcome(&self) -> Outcome {
        self.0.outcome().into()
    }

    /// Whether the assessment is complete and nothing blocks.
    #[getter]
    fn passes(&self) -> bool {
        self.0.passes()
    }

    #[getter]
    fn complete(&self) -> bool {
        self.0.completion() == Completion::Complete
    }

    #[getter]
    fn blocking<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        tuple(py, self.0.blocking().iter().cloned().map(Finding))
    }

    /// How many findings pass only because they are waived.
    #[getter]
    fn waived(&self) -> usize {
        self.0.waived()
    }

    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err("a Verdict has no truth value, use passes"))
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Severity>()?;
    m.add_class::<Outcome>()?;
    m.add_class::<Finding>()?;
    m.add_class::<Assessment>()?;
    m.add_class::<Waiver>()?;
    m.add_class::<GatePolicy>()?;
    m.add_class::<Verdict>()
}
