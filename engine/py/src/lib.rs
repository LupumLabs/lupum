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

use pyo3::{prelude::*, types::PyDict};

use crate::types::{EpisodeRecord, RouteTarget, VerifierSignal};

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
    module.add_class::<gateway::RolloutCohortReport>()?;
    module.add_class::<gateway::AutopilotRunReport>()?;
    module.add_class::<gateway::AutopilotReconcileReport>()?;
    module.add_class::<gateway::PendingBillingSession>()?;
    module.add_class::<gateway::GatewayMetrics>()?;
    module.add_class::<gateway::OptimizerEvaluation>()?;
    module.add_class::<EpisodeRecord>()?;
    module.add(
        "SpoorFlowDeniedError",
        py.get_type::<gateway::SpoorFlowDeniedError>(),
    )?;
    // Gateway-facing names for the shared kernel classes.
    module.add("RouteInfo", py.get_type::<RouteTarget>())?;
    module.add("VerifierResult", py.get_type::<VerifierSignal>())?;

    add_submodule(module, "loup", loup::register)?;
    add_submodule(module, "lupe", lupe::register)?;
    add_submodule(module, "lupo", lupo::register)?;
    add_submodule(module, "loopem", loopem::register)?;
    add_submodule(module, "lupi", lupi::register)?;
    Ok(())
}
