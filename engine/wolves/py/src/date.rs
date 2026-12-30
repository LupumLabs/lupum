//! Class over `wolves_stack::date`. A day is a `datetime.date`.

use pyo3::{exceptions::PyTypeError, intern, prelude::*, sync::PyOnceLock, types::PyType};
use wolves_stack::date::{self as kernel, CalendarDate, DateError};

use crate::{
    convert::{Arg, Argument, Checked, MAX_JSON_BYTES, from_json},
    error::Coded,
};

impl Coded for DateError {
    fn code(&self) -> &'static str {
        match self {
            Self::Malformed => "malformed",
            Self::NoSuchDay => "no_such_day",
            Self::InvertedWindow => "inverted_window",
        }
    }
}

/// The class `datetime.date`, imported when the package loads. That of PyO3 is not used, because it
/// panics if the import fails, and its getters drop errors.
fn date_class<'py>(py: Python<'py>) -> PyResult<&'py Bound<'py, PyType>> {
    static CLASS: PyOnceLock<Py<PyType>> = PyOnceLock::new();
    CLASS.import(py, "datetime", "date")
}

impl Argument for CalendarDate {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        // A `datetime.datetime` is a `date` too, but its day depends on a time zone.
        let py = object.py();
        if !object.get_type().is(date_class(py)?) {
            return Err(PyTypeError::new_err("expected an exact datetime.date"));
        }
        let year = object.getattr(intern!(py, "year"))?.extract()?;
        let month = object.getattr(intern!(py, "month"))?.extract()?;
        let day = object.getattr(intern!(py, "day"))?.extract()?;
        Self::new(year, month, day).checked()
    }
}

fn day(py: Python<'_>, day: CalendarDate) -> PyResult<Bound<'_, PyAny>> {
    date_class(py)?.call1((day.year(), day.month(), day.day()))
}

value! {
    /// Days from `first` to `last`, both included.
    hash DateWindow(kernel::DateWindow) in "wolves.date";

    #[new]
    fn new(first: Arg<CalendarDate>, last: Arg<CalendarDate>) -> PyResult<Self> {
        kernel::DateWindow::new(first.0, last.0).checked().map(Self)
    }

    /// Decode at most 2097152 bytes.
    #[staticmethod]
    fn from_json(json: &Bound<'_, PyAny>) -> PyResult<Self> {
        from_json(json, MAX_JSON_BYTES).map(Self)
    }

    #[getter]
    fn first<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyAny>> {
        day(py, self.0.first())
    }

    #[getter]
    fn last<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyAny>> {
        day(py, self.0.last())
    }

    fn contains(&self, day: Arg<CalendarDate>) -> bool {
        self.0.contains(day.0)
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    date_class(m.py())?;
    m.add_class::<DateWindow>()
}
