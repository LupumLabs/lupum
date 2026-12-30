//! Refusals carry a stable `code`, and never the refused value.

use pyo3::{
    create_exception,
    exceptions::{PyException, PyValueError},
    prelude::*,
    sync::PyOnceLock,
    types::{PyDict, PyType},
};

create_exception!(
    wolves,
    WolvesError,
    PyException,
    "A refusal. `code` is a stable name for its reason."
);
static INVALID_INPUT: PyOnceLock<Py<PyType>> = PyOnceLock::new();

/// `InvalidInput` is a `WolvesError` and also a `ValueError`. The macro takes one base only.
fn invalid_input(py: Python<'_>) -> PyResult<&Bound<'_, PyType>> {
    let class = INVALID_INPUT.get_or_try_init(py, || {
        let bases = (py.get_type::<WolvesError>(), py.get_type::<PyValueError>());
        let dict = PyDict::new(py);
        dict.set_item("__module__", "wolves")?;
        dict.set_item("__doc__", "A constructor or decoder refused its input.")?;
        let class = py
            .get_type::<PyType>()
            .call1(("InvalidInput", bases, dict))?;
        Ok::<_, PyErr>(class.cast_into::<PyType>()?.unbind())
    })?;
    Ok(class.bind(py))
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    let py = m.py();
    m.add("WolvesError", py.get_type::<WolvesError>())?;
    m.add("InvalidInput", invalid_input(py)?)
}

pub(crate) fn coded(error: PyErr, code: &'static str) -> PyErr {
    Python::attach(|py| match error.value(py).setattr("code", code) {
        Ok(()) => error,
        Err(error) => error,
    })
}

/// A refusal that is not about an argument.
pub(crate) fn refused(code: &'static str, message: impl ToString) -> PyErr {
    coded(WolvesError::new_err(message.to_string()), code)
}

/// A refusal of an argument.
pub(crate) fn invalid(code: &'static str, message: impl ToString) -> PyErr {
    let message = message.to_string();
    Python::attach(|py| match invalid_input(py) {
        Ok(class) => coded(PyErr::from_type(class.clone(), message), code),
        Err(error) => error,
    })
}

/// Kernel error as an exception.
pub(crate) trait Coded: ToString {
    fn code(&self) -> &'static str;

    /// Says what is wrong. To be replaced if `Display` repeats the refused value.
    fn message(&self) -> String {
        self.to_string()
    }
}

pub(crate) fn refuse(error: impl Coded) -> PyErr {
    invalid(error.code(), error.message())
}
