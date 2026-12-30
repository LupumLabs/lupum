//! Validation at the Python trust boundary and shared enum renderings.
//!
//! Integers reject `bool` (a Python `int` subclass) with `TypeError` and map overflow to
//! `ValueError`; booleans must be exact `bool`; names go through `ValidatedName`.

use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use lupum::{
    loopem::{AutopilotState, HaltReason},
    loup::{ModelMessage, Role, ValidatedName},
    lupo::RejectionReason,
};
use pyo3::{
    PyClass,
    exceptions::{PyImportError, PyOSError, PyOverflowError, PyTypeError, PyValueError},
    ffi,
    prelude::*,
    pyclass::boolean_struct::True,
    sync::PyOnceLock,
    types::{
        PyBool, PyBoolMethods, PyByteArray, PyBytes, PyDict, PyFloat, PyInt, PyList, PySequence,
        PyString,
    },
};
use tokio::runtime::Runtime;

/// Hard upper bound on items materialized by [`map_sequence`].
const MAX_SEQUENCE_ITEMS: usize = 65_536;

/// Hard upper bound on total JSON nodes visited in one [`py_to_json`] call.
const MAX_JSON_NODES: usize = 65_536;

macro_rules! define_int_extractors {
    ($($fn_name:ident => $ty:ty),* $(,)?) => {$(
        #[doc = concat!("Extracts a `", stringify!($ty), "`, rejecting `bool` and out-of-range values.")]
        pub(crate) fn $fn_name(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<$ty> {
            if obj.is_instance_of::<PyBool>() {
                return Err(PyTypeError::new_err(format!("{name} must be an int, not bool")));
            }
            obj.extract::<$ty>().map_err(|err| {
                if err.is_instance_of::<PyOverflowError>(obj.py()) {
                    PyValueError::new_err(format!(
                        "{name} must be in {}..={}",
                        <$ty>::MIN,
                        <$ty>::MAX
                    ))
                } else {
                    err
                }
            })
        }
    )*};
}

define_int_extractors! {
    extract_u32 => u32,
    extract_u64 => u64,
    extract_u128 => u128,
    extract_usize => usize,
    extract_i32 => i32,
    extract_i64 => i64,
}

/// Extracts an optional integer, substituting `default` when the argument was omitted.
pub(crate) fn extract_or<T>(
    obj: Option<&Bound<'_, PyAny>>,
    name: &str,
    default: T,
    extract: fn(&Bound<'_, PyAny>, &str) -> PyResult<T>,
) -> PyResult<T> {
    obj.map_or(Ok(default), |obj| extract(obj, name))
}

/// Extracts an exact `bool`; truthy non-bool values are rejected.
pub(crate) fn extract_bool(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<bool> {
    Ok(obj
        .cast_exact::<PyBool>()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be a bool")))?
        .is_true())
}

/// Maps every item of a Python sequence lazily with a bounded item cap.
/// `str`, `bytes`, and `bytearray` are rejected.
///
/// `expected` completes the sentence "`{name}` must be a sequence of ...".
pub(crate) fn map_sequence<'py, T>(
    obj: &Bound<'py, PyAny>,
    name: &str,
    expected: &str,
    mut item: impl FnMut(&Bound<'py, PyAny>) -> PyResult<T>,
) -> PyResult<Vec<T>> {
    if obj.is_instance_of::<PyString>()
        || obj.is_instance_of::<PyBytes>()
        || obj.is_instance_of::<PyByteArray>()
    {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a sequence of {expected}, not str or bytes"
        )));
    }
    let seq = obj
        .cast::<PySequence>()
        .map_err(|_| PyTypeError::new_err(format!("{name} must be a sequence of {expected}")))?;
    let mut out = Vec::new();
    for value in seq.try_iter()? {
        if out.len() >= MAX_SEQUENCE_ITEMS {
            return Err(PyValueError::new_err(format!(
                "{name} exceeds maximum sequence length ({MAX_SEQUENCE_ITEMS})"
            )));
        }
        out.push(item(&value?)?);
    }
    Ok(out)
}

/// Clones the Rust payload out of every `T` in a sequence of frozen pyclass instances.
pub(crate) fn extract_class_seq<T, U>(
    obj: &Bound<'_, PyAny>,
    name: &str,
    expected: &str,
    project: impl Fn(&T) -> U,
) -> PyResult<Vec<U>>
where
    T: PyClass<Frozen = True> + Sync,
{
    map_sequence(obj, name, expected, |item| {
        Ok(project(item.cast::<T>()?.get()))
    })
}

/// Extracts a sequence of exact `bool`s.
pub(crate) fn extract_bool_seq(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<bool>> {
    map_sequence(obj, name, "bools", |item| extract_bool(item, name))
}

/// Validates a route, provider, model, verifier, tool, or task-group identifier.
pub(crate) fn parse_name(raw: &str, field: &str) -> PyResult<ValidatedName> {
    ValidatedName::new(raw).map_err(|err| PyValueError::new_err(format!("invalid {field}: {err}")))
}

/// Validates an optional identifier.
pub(crate) fn parse_optional_name(
    raw: Option<&str>,
    field: &str,
) -> PyResult<Option<ValidatedName>> {
    raw.map(|raw| parse_name(raw, field)).transpose()
}

/// Validates a sequence of identifier strings.
pub(crate) fn parse_name_seq(
    obj: &Bound<'_, PyAny>,
    field: &str,
    expected: &str,
) -> PyResult<Vec<ValidatedName>> {
    map_sequence(obj, field, expected, |item| {
        parse_name(&item.extract::<String>()?, field)
    })
}

fn parse_role(raw: &str) -> PyResult<Role> {
    match raw {
        "system" => Ok(Role::System),
        "user" => Ok(Role::User),
        "assistant" => Ok(Role::Assistant),
        "tool" => Ok(Role::Tool),
        _ => Err(PyValueError::new_err(format!(
            "unknown role {raw:?}; expected 'system', 'user', 'assistant', or 'tool'"
        ))),
    }
}

/// Wire name of a chat role; inverse of the role accepted by `parse_messages`.
pub(crate) fn role_name(role: Role) -> &'static str {
    match role {
        Role::System => "system",
        Role::User => "user",
        Role::Assistant => "assistant",
        Role::Tool => "tool",
    }
}

/// Parses a sequence of `(role, content)` string pairs.
pub(crate) fn parse_messages(messages: &Bound<'_, PyAny>) -> PyResult<Vec<ModelMessage>> {
    map_sequence(messages, "messages", "(role, content) tuples", |item| {
        let (role, content): (String, String) = item.extract().map_err(|_| {
            PyTypeError::new_err("each message must be a (role: str, content: str) pair")
        })?;
        Ok(ModelMessage::new(parse_role(&role)?, content))
    })
}

/// Stable name of an autopilot state.
pub(crate) fn state_name(state: AutopilotState) -> &'static str {
    match state {
        AutopilotState::Ready => "ready",
        AutopilotState::AwaitingTurn { .. } => "awaiting_turn",
        AutopilotState::Cancelling { .. } => "cancelling",
        AutopilotState::AwaitingBillingSettlement { .. } => "awaiting_billing_settlement",
        AutopilotState::Completed { .. } => "completed",
        AutopilotState::Halted(_) => "halted",
    }
}

/// Stable rendering of an autopilot halt reason, including its diagnostic fields.
pub(crate) fn halt_reason_name(reason: HaltReason) -> String {
    match reason {
        HaltReason::MaxTurnsReached => "max_turns_reached".to_owned(),
        HaltReason::TokenBudgetExhausted => "token_budget_exhausted".to_owned(),
        HaltReason::CostBudgetExhausted => "cost_budget_exhausted".to_owned(),
        HaltReason::WorkBudgetExceeded(exceeded) => format!("work_budget_exceeded({exceeded})"),
        HaltReason::ConsecutiveFailuresTripped => "consecutive_failures_tripped".to_owned(),
        HaltReason::OscillationDetected { fingerprint } => {
            format!("oscillation_detected(0x{fingerprint:016x})")
        }
        HaltReason::LeaseExpired {
            expires_at,
            now_tick,
        } => format!(
            "lease_expired(expires_at={}, now_tick={})",
            expires_at.get(),
            now_tick.get()
        ),
        HaltReason::EpochFenced {
            lease_epoch,
            current_epoch,
        } => format!(
            "epoch_fenced(lease_epoch={}, current_epoch={})",
            lease_epoch.get(),
            current_epoch.get()
        ),
        HaltReason::LeaseRevoked => "lease_revoked".to_owned(),
        HaltReason::DispatchFailed => "dispatch_failed".to_owned(),
        HaltReason::Cancelled => "cancelled".to_owned(),
        HaltReason::IndeterminateSpend {
            partition,
            session,
            request_id,
            cancelled,
        } => format!(
            "indeterminate_spend(partition={}, session={}, request_id={}, cancelled={})",
            partition.get(),
            session.get(),
            request_id.get(),
            cancelled
        ),
    }
}

/// Stable rendering of a policy-promotion rejection, including its diagnostic fields.
pub(crate) fn rejection_reason_str(reason: RejectionReason) -> String {
    match reason {
        RejectionReason::NoEpisodes => "no_episodes".to_owned(),
        RejectionReason::InsufficientTotalSamples { observed, required } => {
            format!("insufficient_total_samples(observed={observed}, required={required})")
        }
        RejectionReason::PassRateBelowFloor {
            observed_bps,
            floor_bps,
        } => format!("pass_rate_below_floor(observed_bps={observed_bps}, floor_bps={floor_bps})"),
        RejectionReason::ProjectedPassRateBelowFloor {
            projected_bps,
            floor_bps,
        } => format!(
            "projected_pass_rate_below_floor(projected_bps={projected_bps}, floor_bps={floor_bps})"
        ),
        RejectionReason::MissingEligibilityEvidence => "missing_eligibility_evidence".to_owned(),
        RejectionReason::NoWeightChange => "no_weight_change".to_owned(),
        RejectionReason::UtilityRegression => "utility_regression".to_owned(),
    }
}

/// Maps any displayable kernel or pipeline error to `ValueError`.
pub(crate) fn value_err(err: impl std::fmt::Display) -> PyErr {
    PyValueError::new_err(err.to_string())
}

/// Extracts a finite `f64`, rejecting `bool`.
pub(crate) fn extract_f64(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<f64> {
    if obj.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a float, not bool"
        )));
    }
    let val: f64 = obj.extract()?;
    if !val.is_finite() {
        return Err(PyValueError::new_err(format!("{name} must be finite")));
    }
    Ok(val)
}

/// Converts a [`serde_json::Value`] directly into native Python objects (`dict`, `list`, `int`,
/// `float`, `str`, `bool`, `None`) with zero JSON re-parsing overhead.
pub(crate) fn json_to_py(py: Python<'_>, val: &serde_json::Value) -> PyResult<Py<PyAny>> {
    match val {
        serde_json::Value::Null => Ok(py.None()),
        serde_json::Value::Bool(b) => Ok(PyBool::new(py, *b).to_owned().into_any().unbind()),
        serde_json::Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Ok(i.into_pyobject(py)?.into_any().unbind())
            } else if let Some(u) = n.as_u64() {
                Ok(u.into_pyobject(py)?.into_any().unbind())
            } else if let Some(f) = n.as_f64() {
                Ok(f.into_pyobject(py)?.into_any().unbind())
            } else {
                Ok(py.None())
            }
        }
        serde_json::Value::String(s) => Ok(PyString::new(py, s).into_any().unbind()),
        serde_json::Value::Array(arr) => {
            let list = PyList::empty(py);
            for item in arr {
                list.append(json_to_py(py, item)?)?;
            }
            Ok(list.into_any().unbind())
        }
        serde_json::Value::Object(map) => {
            let dict = PyDict::new(py);
            for (k, v) in map {
                dict.set_item(k, json_to_py(py, v)?)?;
            }
            Ok(dict.into_any().unbind())
        }
    }
}

/// Converts a native Python object (`dict`, `list`, `tuple`, `str`, `int`, `float`, `bool`, `None`)
/// into a [`serde_json::Value`] (bounded to nesting depth 16 and total node budget).
pub(crate) fn py_to_json(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<serde_json::Value> {
    let mut budget = MAX_JSON_NODES;
    py_to_json_depth(obj, name, 0, &mut budget)
}

fn py_to_json_depth(
    obj: &Bound<'_, PyAny>,
    name: &str,
    depth: usize,
    budget: &mut usize,
) -> PyResult<serde_json::Value> {
    if depth > 16 {
        return Err(PyValueError::new_err(format!(
            "{name} exceeds maximum nesting depth (16)"
        )));
    }
    if *budget == 0 {
        return Err(PyValueError::new_err(format!(
            "{name} exceeds maximum JSON node budget ({MAX_JSON_NODES})"
        )));
    }
    *budget -= 1;
    if obj.is_none() {
        return Ok(serde_json::Value::Null);
    }
    if obj.is_instance_of::<PyBool>() {
        return Ok(serde_json::Value::Bool(obj.extract::<bool>()?));
    }
    if obj.is_instance_of::<PyInt>() {
        if let Ok(i) = obj.extract::<i64>() {
            return Ok(serde_json::Value::Number(i.into()));
        }
        if let Ok(u) = obj.extract::<u64>() {
            return Ok(serde_json::Value::Number(u.into()));
        }
        return Err(PyValueError::new_err(format!(
            "{name} contains an integer outside 64-bit JSON range"
        )));
    }
    if obj.is_instance_of::<PyFloat>() {
        let f = obj.extract::<f64>()?;
        let Some(num) = serde_json::Number::from_f64(f) else {
            return Err(PyValueError::new_err(format!(
                "{name} contains non-finite float"
            )));
        };
        return Ok(serde_json::Value::Number(num));
    }
    if obj.is_instance_of::<PyString>() {
        return Ok(serde_json::Value::String(obj.extract::<String>()?));
    }
    if obj.is_instance_of::<PyBytes>() || obj.is_instance_of::<PyByteArray>() {
        return Err(PyTypeError::new_err(format!(
            "{name} contains bytes or bytearray, which is not valid JSON"
        )));
    }
    if let Ok(dict) = obj.cast::<PyDict>() {
        let mut map = serde_json::Map::with_capacity(dict.len().min(*budget));
        for (k, v) in dict.iter() {
            let key: String = k
                .extract()
                .map_err(|_| PyTypeError::new_err(format!("{name} dict keys must be str")))?;
            map.insert(key, py_to_json_depth(&v, name, depth + 1, budget)?);
        }
        return Ok(serde_json::Value::Object(map));
    }
    if let Ok(seq) = obj.cast::<PySequence>() {
        let mut out = Vec::new();
        for item in seq.try_iter()? {
            out.push(py_to_json_depth(&item?, name, depth + 1, budget)?);
        }
        return Ok(serde_json::Value::Array(out));
    }
    Err(PyTypeError::new_err(format!(
        "{name} contains unsupported Python object type"
    )))
}

/// Starts the Tokio runtime owned by one `Gateway` or `LuposClient`.
pub(crate) fn build_runtime() -> PyResult<Arc<Runtime>> {
    let rt = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .thread_name("lupum-py-rt")
        .enable_all()
        .build()
        .map_err(|err| PyOSError::new_err(format!("failed to start Tokio runtime: {err}")))?;
    Ok(Arc::new(rt))
}

/// Refuses subinterpreters and imports after CPython finalization.
#[expect(
    unsafe_code,
    reason = "CPython's Stable ABI exposes interpreter ownership and finalization"
)]
pub(crate) fn require_main_interpreter(py: Python<'_>) -> PyResult<()> {
    static FINALIZED: AtomicBool = AtomicBool::new(false);
    static REGISTERED: PyOnceLock<()> = PyOnceLock::new();

    extern "C" fn mark_finalized() {
        FINALIZED.store(true, Ordering::Release);
    }

    // SAFETY: `py` witnesses an attached thread. CPython returns its live interpreter state.
    let id = unsafe { ffi::PyInterpreterState_GetID(ffi::PyInterpreterState_Get()) };
    if id == -1 {
        return Err(PyErr::fetch(py));
    }
    if id != 0 {
        return Err(PyImportError::new_err(
            "lupum requires the main CPython interpreter",
        ));
    }
    if FINALIZED.load(Ordering::Acquire) {
        return Err(PyImportError::new_err(
            "lupum cannot be imported after CPython finalization",
        ));
    }
    REGISTERED.get_or_try_init(py, || {
        // SAFETY: CPython retains loaded extensions through finalization.
        // The callback uses process-lifetime state and calls no Python API.
        if unsafe { ffi::Py_AtExit(Some(mark_finalized)) } != 0 {
            return Err(PyImportError::new_err(
                "lupum could not register its CPython finalization guard",
            ));
        }
        Ok(())
    })?;
    Ok(())
}
