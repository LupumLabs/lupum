//! Class over `wolves::lineage::Parcel`.

use pyo3::{
    PyTraverseError, PyVisit,
    exceptions::{PyException, PyTypeError},
    prelude::*,
    types::{PyGenericAlias, PyType},
};
use wolves::lineage as kernel;

use super::{Lineage, Trail};
use crate::{
    convert::{Arg, tuple},
    error::refused,
    release::release,
};

/// A value, and its lineage, which is what it descends from. `open` gives the value, and raises a trail to the
/// lineage first. Apart from that, only the work of `map` and a delivery get to see it.
///
/// Nothing here compares the value or copies it. It is the very object that was given, so put in what nobody
/// changes. It is not a secret: whoever can read the memory can read it.
#[pyclass(frozen, module = "wolves.lineage")]
pub(crate) struct Parcel {
    /// The lineage, under the rules of the kernel. There is no value in it, because the garbage collector
    /// has to see what is held.
    pub(crate) parcel: kernel::Parcel<()>,
    /// `None` if the work of `map` or a delivery failed. The exception is not kept: it may quote the value,
    /// everybody who opens the parcel would share it, and its class can run code.
    pub(crate) value: Option<Py<PyAny>>,
}

impl Drop for Parcel {
    fn drop(&mut self) {
        if let Some(value) = self.value.take() {
            release(value);
        }
    }
}

#[pymethods]
impl Parcel {
    /// Keep `value` together with its `lineage`. This is for a value that comes from elsewhere, and the host says
    /// what it descends from. What an agent hands to another has the lineage of its trail, which is `trail.current`.
    #[new]
    fn new(lineage: Arg<kernel::Lineage>, value: Py<PyAny>) -> Self {
        Self {
            parcel: kernel::Parcel::new(lineage.0, ()),
            value: Some(value),
        }
    }

    /// The lineage, which anybody may see.
    #[getter]
    fn lineage(&self) -> Lineage {
        self.parcel.lineage().clone().into()
    }

    /// Raise `trail` to the lineage, and return the value. If the work of `map` or a delivery failed there is
    /// none, and this raises a `WolvesError` with the code `work_failed`.
    ///
    /// `trail` is that of whoever gets to see the value. A new one would forget what they had read before.
    fn open(&self, py: Python<'_>, trail: Arg<Py<Trail>>) -> PyResult<Py<PyAny>> {
        let parcel = self.parcel.clone();
        parcel.open(&mut trail.0.bind(py).try_borrow_mut()?.0);
        let value = self.value.as_ref().map(|value| value.clone_ref(py));
        value.ok_or_else(|| {
            let message =
                "the function given to `map` or `send` raised, and could return a code or a text instead";
            refused("work_failed", message)
        })
    }

    /// Call `f` on the value, and give the result the same lineage. If `f` raises an `Exception`, that is
    /// dropped, because it may quote the value. The result is then a parcel without a value, which the next
    /// `map` passes on without a call. Any other exception, such as a `KeyboardInterrupt`, goes through.
    ///
    /// To keep the reason in the parcel, let `f` return a code or a text that it makes from the value alone.
    /// Never return the exception itself: it refers to its frames, and to whatever the caller was handling, of
    /// which this lineage knows nothing.
    ///
    /// `f` gets the value itself, and nothing sees whether it keeps or shows it. So give only work that does
    /// neither. Nor does the lineage know what else `f` puts into the result. If that has a lineage too, `zip`
    /// the two first.
    fn map(&self, f: &Bound<'_, PyAny>) -> PyResult<Self> {
        if !f.is_callable() {
            return Err(PyTypeError::new_err("expected a callable"));
        }
        let result = self.value.as_ref().map(|value| f.call1((value,)));
        let value = match result.transpose() {
            Ok(result) => result.map(Bound::unbind),
            Err(error) if error.is_instance_of::<PyException>(f.py()) => None,
            Err(error) => return Err(error),
        };
        Ok(Self {
            parcel: self.parcel.clone(),
            value,
        })
    }

    /// Join `by` into the lineage.
    fn raised(&self, py: Python<'_>, by: Arg<Py<Lineage>>) -> Self {
        Self {
            parcel: self.parcel.clone().raised(&by.0.get().0),
            value: self.value.as_ref().map(|value| value.clone_ref(py)),
        }
    }

    /// Put two values into one tuple, with the join of their lineages. If one of them is missing, so is the
    /// tuple.
    fn zip(&self, py: Python<'_>, other: Arg<Py<Parcel>>) -> PyResult<Self> {
        let other = other.0.get();
        let value = match (&self.value, &other.value) {
            (Some(first), Some(second)) => Some(tuple(py, [first, second])?.into_any().unbind()),
            _ => None,
        };
        let both = self.parcel.clone().zip(other.parcel.clone());
        let parcel = both.map(|_| ());
        Ok(Self { parcel, value })
    }

    /// For annotations, such as `Parcel[str]`.
    #[classmethod]
    #[pyo3(signature = (item, /))]
    fn __class_getitem__<'py>(
        cls: &Bound<'py, PyType>,
        item: &Bound<'py, PyAny>,
    ) -> PyResult<Bound<'py, PyGenericAlias>> {
        PyGenericAlias::new(cls.py(), cls.as_any(), item)
    }

    /// It does not say whether there is a value.
    fn __repr__(&self) -> String {
        format!("{:?}", self.parcel)
    }

    // There is no `__clear__`, as for a tuple: any cycle also passes an object that can change.
    fn __traverse__(&self, visit: PyVisit<'_>) -> Result<(), PyTraverseError> {
        visit.call(self.value.as_ref())
    }
}
