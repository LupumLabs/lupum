//! Arguments are exact built-in types, and are bounded before the kernel copies them.

use std::fmt::Display;

use pyo3::{
    Borrowed, PyClass,
    conversion::FromPyObjectOwned,
    exceptions::{PyTypeError, PyUnicodeEncodeError},
    intern,
    prelude::*,
    types::{PyBool, PyBytes, PyInt, PyList, PySequence, PyString, PyTuple},
};
use serde::de::DeserializeOwned;

use crate::error::{Coded, invalid, refuse};

/// Bytes that the JSON of a value with bounded lists never exceeds (2 MiB).
pub(crate) const MAX_JSON_BYTES: usize = 2 * 1024 * 1024;

/// Kernel value that a Python object stands for.
pub(crate) trait Argument: Sized {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self>;
}

/// An [`Argument`] in the signature of a Python function.
pub(crate) struct Arg<T>(pub(crate) T);

impl<'a, 'py, T: Argument> FromPyObject<'a, 'py> for Arg<T> {
    type Error = PyErr;

    fn extract(object: Borrowed<'a, 'py, PyAny>) -> PyResult<Self> {
        T::read(&object).map(Self)
    }
}

/// An iterable of at most `MAX` arguments. It is read to one past that, so an endless one ends.
pub(crate) struct Many<T, const MAX: usize>(pub(crate) Vec<T>);

impl<T, const MAX: usize> Default for Many<T, MAX> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T: Argument, const MAX: usize> Argument for Many<T, MAX> {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        each(object, MAX, T::read).map(Self)
    }
}

/// Reads an iterable of at most `most` elements, and stops at the first that `read` refuses.
pub(crate) fn each<T>(
    object: &Bound<'_, PyAny>,
    most: usize,
    mut read: impl FnMut(&Bound<'_, PyAny>) -> PyResult<T>,
) -> PyResult<Vec<T>> {
    // It would be read letter by letter.
    if object.is_instance_of::<PyString>() {
        return Err(PyTypeError::new_err("expected an iterable, not one str"));
    }
    let mut items = Vec::new();
    for item in object.try_iter()? {
        let item = item?;
        if items.len() == most {
            return Err(invalid("too_many", format!("more than {most} elements")));
        }
        items.push(read(&item)?);
    }
    Ok(items)
}

/// Characters that no name of a variant exceeds.
pub(crate) const MAX_VARIANT_CHARS: usize = 64;

/// Casts to a class of this package. The error of PyO3 would repeat the name of the type of `object`, which can be of
/// any length. This one says which class it takes with its module, because two modules have a `Trail`.
pub(crate) fn instance<'a, 'py, T: PyClass>(
    object: &'a Bound<'py, PyAny>,
) -> PyResult<&'a Bound<'py, T>> {
    object.cast().map_err(|_| {
        let module = T::MODULE.unwrap_or("wolves");
        PyTypeError::new_err(format!("expected a {module}.{}", T::NAME))
    })
}

/// An object of this package that is not copied.
impl<T: PyClass> Argument for Py<T> {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        instance(object).cloned().map(Bound::unbind)
    }
}

pub(crate) fn exact_str<'a, 'py>(
    object: &'a Bound<'py, PyAny>,
) -> PyResult<&'a Bound<'py, PyString>> {
    object
        .cast_exact()
        .map_err(|_| PyTypeError::new_err("expected an exact str"))
}

/// Reads an exact `str` of at most `most` characters. Its length is checked first, because CPython
/// encodes text that is not ASCII, and keeps the bytes. A lone surrogate is refused without quoting it.
pub(crate) fn text<'a>(object: &'a Bound<'_, PyAny>, most: usize) -> PyResult<&'a str> {
    let text = exact_str(object)?;
    if text.len()? > most {
        return Err(too_long(most));
    }
    text.to_str()
        .map_err(|error| not_unicode(object.py(), error))
}

/// Replaces the error of an encoder, which has the text in it.
pub(crate) fn not_unicode(py: Python<'_>, error: PyErr) -> PyErr {
    if error.is_instance_of::<PyUnicodeEncodeError>(py) {
        invalid("not_unicode", "text has a lone surrogate")
    } else {
        error
    }
}

impl Argument for bool {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        let flag = object.cast_exact::<PyBool>();
        flag.map(|flag| flag.is_true())
            .map_err(|_| PyTypeError::new_err("expected an exact bool"))
    }
}

fn too_long(most: usize) -> PyErr {
    invalid("too_long", format!("longer than {most}"))
}

/// Reads an exact `int` that `make` accepts, which are those from `least` to `most`.
pub(crate) fn number<'py, T: FromPyObjectOwned<'py>, U>(
    object: &Bound<'py, PyAny>,
    make: impl FnOnce(T) -> Option<U>,
    least: impl Display,
    most: impl Display,
) -> PyResult<U> {
    // Refuses bool, subclasses, and whatever else defines `__index__`.
    if !object.is_exact_instance_of::<PyInt>() {
        return Err(PyTypeError::new_err("expected an exact int"));
    }
    let number = object.extract().ok().and_then(make);
    number.ok_or_else(|| invalid("out_of_range", format!("expected {least} to {most}")))
}

macro_rules! integers {
    ($($int:ty),*) => {$(
        impl Argument for $int {
            fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
                number(object, Some, 0, <$int>::MAX)
            }
        }
    )*};
}
integers!(u16, u32, u64, usize);

/// Builds a tuple from calls that report a lack of memory. `PyTuple::new` would panic.
pub(crate) fn tuple<'py, T: IntoPyObject<'py>>(
    py: Python<'py>,
    items: impl IntoIterator<Item = T>,
) -> PyResult<Bound<'py, PyTuple>> {
    let list = py.get_type::<PyList>().call0()?.cast_into::<PyList>()?;
    for item in items {
        list.append(item)?;
    }
    list.as_any().cast::<PySequence>()?.to_tuple()
}

/// Decodes at most `most` bytes of JSON, given as an exact `str` or `bytes`. The error says where it
/// failed and not on what.
pub(crate) fn from_json<T: DeserializeOwned>(json: &Bound<'_, PyAny>, most: usize) -> PyResult<T> {
    let bytes = match json.cast_exact::<PyBytes>() {
        Ok(bytes) => bytes.as_bytes(),
        Err(_) => {
            let text = exact_str(json)?;
            if text.len()? > most {
                return Err(too_long(most));
            }
            // All JSON that decodes is ASCII. CPython would encode other text, and keep the bytes.
            if !text
                .call_method0(intern!(json.py(), "isascii"))?
                .is_truthy()?
            {
                return Err(invalid("malformed_json", "expected ASCII"));
            }
            text.to_str()?.as_bytes()
        }
    };
    if bytes.len() > most {
        return Err(too_long(most));
    }
    serde_json::from_slice(bytes).map_err(|error| {
        let (line, column) = (error.line(), error.column());
        invalid(
            "malformed_json",
            format!("refused at line {line}, column {column}"),
        )
    })
}

impl<T: Argument> Argument for Option<T> {
    fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
        (!object.is_none()).then(|| T::read(object)).transpose()
    }
}

/// Refuses a kernel error as an invalid argument.
pub(crate) trait Checked<T> {
    fn checked(self) -> PyResult<T>;
}

impl<T, E: Coded> Checked<T> for Result<T, E> {
    fn checked(self) -> PyResult<T> {
        self.map_err(refuse)
    }
}
