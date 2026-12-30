//! CPython classes over the `wolves` policy kernel. Every rule lives in the kernel. This crate
//! converts values, and refuses those that Python can express and the kernel cannot.

use std::sync::{
    OnceLock,
    atomic::{AtomicBool, Ordering},
};

use pyo3::{exceptions::PyImportError, ffi, prelude::*};

#[macro_use]
mod class;
mod affordance;
mod assessment;
mod capability;
mod convert;
mod date;
mod decision;
mod error;
mod gang;
mod lineage;
mod relay;
mod release;
mod scope;
mod spoor;
mod stack;

// PyO3 caches type objects for as long as the library is loaded. A second interpreter, or a
// restarted one, must not see them.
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
            "cannot reuse wolves after CPython finalization",
        ));
    }
    // SAFETY: An attached Python thread always has a current interpreter.
    match unsafe { ffi::PyInterpreterState_GetID(ffi::PyInterpreterState_Get()) } {
        0 => (),
        -1 => return Err(PyErr::fetch(py)),
        _ => {
            return Err(PyImportError::new_err(
                "wolves requires the main CPython interpreter",
            ));
        }
    }
    // SAFETY: CPython keeps the extension loaded. The callback only writes a static atomic and
    // never calls into the finalizing interpreter.
    if !*GUARDED.get_or_init(|| unsafe { ffi::Py_AtExit(Some(retire)) == 0 }) {
        return Err(PyImportError::new_err(
            "cannot guard the interpreter lifetime of wolves",
        ));
    }
    Ok(())
}

#[pymodule(name = "_native", gil_used = true)]
fn native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    check_interpreter(module.py())?;
    error::register(module)?;
    capability::register(module)?;
    decision::register(module)?;
    spoor::register(module)?;
    lineage::register(module)?;
    affordance::register(module)?;
    scope::register(module)?;
    gang::register(module)?;
    date::register(module)?;
    assessment::register(module)?;
    relay::register(module)?;
    stack::register(module)
}
