//! CPython owners for Rhapsode text and Rhapsody byte collections.

use std::sync::{
    OnceLock,
    atomic::{AtomicBool, Ordering},
};

use pyo3::{exceptions::PyImportError, ffi, prelude::*};

mod collections;
mod convert;
#[cfg(unix)]
mod durable;
mod error;
mod text;

// PyO3 type objects are cached for the lifetime of the extension library.
// They must never be shared with a second interpreter or a restarted runtime.
static RETIRED: AtomicBool = AtomicBool::new(false);

extern "C" fn retire() {
    RETIRED.store(true, Ordering::Release);
}

#[expect(
    unsafe_code,
    reason = "Interpreter lifecycle checks use the CPython stable ABI"
)]
fn check_interpreter(py: Python<'_>) -> PyResult<()> {
    static GUARDED: OnceLock<bool> = OnceLock::new();

    if RETIRED.load(Ordering::Acquire) {
        return Err(PyImportError::new_err(
            "cannot reuse Rhapsode after CPython finalization",
        ));
    }
    // SAFETY: An attached Python thread always has a current interpreter.
    match unsafe { ffi::PyInterpreterState_GetID(ffi::PyInterpreterState_Get()) } {
        0 => (),
        -1 => return Err(PyErr::fetch(py)),
        _ => {
            return Err(PyImportError::new_err(
                "Rhapsode requires the main CPython interpreter",
            ));
        }
    }
    // SAFETY: CPython keeps the extension loaded. The callback only writes a
    // static atomic and never calls into the finalizing interpreter.
    if !*GUARDED.get_or_init(|| unsafe { ffi::Py_AtExit(Some(retire)) == 0 }) {
        return Err(PyImportError::new_err(
            "cannot guard Rhapsode interpreter lifetime",
        ));
    }
    Ok(())
}

#[pymodule(name = "_native", gil_used = true)]
fn native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    let py = module.py();
    check_interpreter(py)?;
    module.add("RhapsodeError", py.get_type::<error::RhapsodeError>())?;
    module.add_class::<text::Text>()?;
    collections::register(module)?;
    #[cfg(unix)]
    durable::register(module)?;
    Ok(())
}
