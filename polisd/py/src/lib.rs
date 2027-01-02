//! CPython extension `polisd._native`: typed wire codecs and private Unix-socket client.

mod client;
mod error;
mod wire;

use pyo3::prelude::*;

/// Native Python bindings for `polisd` (`polis.local.v2`).
#[pymodule(name = "_native", gil_used = true)]
fn native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    error::register(module)?;
    wire::register(module)?;
    client::register(module)?;
    Ok(())
}
