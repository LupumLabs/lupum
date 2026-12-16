//! CPython extension `lupum._native`: the `lupum` gateway plus kernel and monitor submodules.
//!
//! Submodules (`loup`, `lupe`, `lupo`, `loopem`, `lupi`) live in one extension so shared
//! domain classes (see [`types`]) are single type objects across every submodule.

mod convert;
mod gateway;
mod loopem;
mod loup;
mod lupe;
mod lupi;
mod lupo;
mod types;

use pyo3::{exceptions::PyValueError, prelude::*, types::PyDict};

use crate::types::{EpisodeRecord, RouteTarget, VerifierSignal};

/// Analyzes a UTF-8 source document (Typst, AsciiDoc, Markdown, LaTeX) and returns JSON.
#[pyfunction]
#[pyo3(signature = (content, filename=None, format=None))]
fn analyze_document_json(
    content: String,
    filename: Option<String>,
    format: Option<String>,
) -> PyResult<String> {
    let req = lupum::KalosDocumentRequest {
        filename,
        format,
        content,
        archive_to_plethos: false,
    };
    let report = lupum::analyze_document(&req).map_err(PyValueError::new_err)?;
    serde_json::to_string(&report).map_err(|e| PyValueError::new_err(e.to_string()))
}

/// Analyzes bounded binary media bytes (MP4, PNG, JPEG, WebP, PDF, DOCX) and returns JSON.
#[pyfunction]
fn analyze_media_bytes_json(filename: &str, data: &[u8]) -> PyResult<String> {
    let report = lupum::analyze_media_bytes(filename, data).map_err(PyValueError::new_err)?;
    serde_json::to_string(&report).map_err(|e| PyValueError::new_err(e.to_string()))
}

/// Runs Wolfgang sensitive-data masking, prompt-injection, and exploit scanning and returns JSON.
#[pyfunction]
fn inspect_security_json(text: &str) -> PyResult<String> {
    let inspector = lupum::wolfgang::WolfgangInspector::new(
        lupum::wolfgang::WolfgangConfig::audit_preset(),
    )
    .map_err(|e| PyValueError::new_err(e.to_string()))?;
    let (sanitized, report) = inspector.inspect_text(text);
    let out = serde_json::json!({
        "sanitized_text": sanitized,
        "clean": report.findings.is_empty() && report.redactions.is_empty(),
        "finding_count": report.findings.len(),
        "redaction_count": report.redactions.len(),
        "report": report,
    });
    serde_json::to_string(&out).map_err(|e| PyValueError::new_err(e.to_string()))
}

/// Runs automated unified-diff patch safety review with Wolfgang scanning and returns JSON.
#[pyfunction]
fn review_patch_json(diff: &str) -> PyResult<String> {
    let inspector = lupum::wolfgang::WolfgangInspector::new(
        lupum::wolfgang::WolfgangConfig::audit_preset(),
    )
    .map_err(|e| PyValueError::new_err(e.to_string()))?;
    let report = lupum::review::review_unified_patch(diff, Some(&inspector))
        .map_err(PyValueError::new_err)?;
    serde_json::to_string(&report).map_err(|e| PyValueError::new_err(e.to_string()))
}

/// Runs Ethos behavioral misalignment detection on candidate agent text and returns JSON.
#[pyfunction]
#[pyo3(signature = (text, prompt="", verifier_passed=None))]
fn audit_decision_text_json(
    text: &str,
    prompt: &str,
    verifier_passed: Option<bool>,
) -> PyResult<String> {
    let audit = lupum::audit_decision_text(
        lupum::EthicalPosition::Truthfulness,
        prompt,
        text,
        verifier_passed,
    );
    serde_json::to_string(&audit).map_err(|e| PyValueError::new_err(e.to_string()))
}

/// Creates `lupum._native.<name>`, attaches it to `parent`, and registers it in `sys.modules`
/// so `from lupum._native.<name> import ...` resolves without a package `__path__`.
fn add_submodule(
    parent: &Bound<'_, PyModule>,
    name: &str,
    populate: fn(&Bound<'_, PyModule>) -> PyResult<()>,
) -> PyResult<()> {
    let py = parent.py();
    let qualified = format!("lupum._native.{name}");
    let module = PyModule::new(py, &qualified)?;
    populate(&module)?;
    parent.add_submodule(&module)?;
    py.import("sys")?
        .getattr("modules")?
        .cast_into::<PyDict>()?
        .set_item(qualified, module)?;
    Ok(())
}

/// Axum agentic model-routing gateway and RLVR service pipeline from Lupum.
#[pymodule(name = "_native", gil_used = true)]
fn native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    let py = module.py();
    convert::require_main_interpreter(py)?;

    module.add_class::<gateway::Gateway>()?;
    module.add_class::<gateway::GatewayServer>()?;
    module.add_class::<gateway::RoutedOutcome>()?;
    module.add_class::<gateway::AutopilotRunReport>()?;
    module.add_class::<gateway::GatewayMetrics>()?;
    module.add_class::<gateway::OptimizerEvaluation>()?;
    module.add_class::<EpisodeRecord>()?;
    // Gateway-facing names for the shared kernel classes.
    module.add("RouteInfo", py.get_type::<RouteTarget>())?;
    module.add("VerifierResult", py.get_type::<VerifierSignal>())?;
    module.add_function(wrap_pyfunction!(analyze_document_json, module)?)?;
    module.add_function(wrap_pyfunction!(analyze_media_bytes_json, module)?)?;
    module.add_function(wrap_pyfunction!(inspect_security_json, module)?)?;
    module.add_function(wrap_pyfunction!(review_patch_json, module)?)?;
    module.add_function(wrap_pyfunction!(audit_decision_text_json, module)?)?;

    add_submodule(module, "loup", loup::register)?;
    add_submodule(module, "lupe", lupe::register)?;
    add_submodule(module, "lupo", lupo::register)?;
    add_submodule(module, "loopem", loopem::register)?;
    add_submodule(module, "lupi", lupi::register)?;
    Ok(())
}
