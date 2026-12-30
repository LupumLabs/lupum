//! What every class shares. PyO3 takes one `#[pymethods]` block for each class, so the shared
//! methods join a class's own inside a macro.

use pyo3::prelude::*;
use serde::Serialize;

use crate::error;

/// Compact JSON of a kernel value, which is the same in Rust.
pub(crate) fn json(value: &impl Serialize) -> PyResult<String> {
    serde_json::to_string(value).map_err(|_| error::refused("unserializable", "value has no JSON"))
}

/// The variant that a kernel enum writes under `kind`.
pub(crate) fn kind(value: &impl Serialize) -> PyResult<String> {
    let json = serde_json::to_value(value).ok();
    json.as_ref()
        .and_then(|json| json.get("kind")?.as_str())
        .map(str::to_owned)
        .ok_or_else(|| error::refused("unserializable", "value has no kind"))
}

/// Immutable class around a kernel value. It is its own copy, and it is shown as its JSON.
///
/// `hash` is for the kernel types that have one, and `unwritten` for those that are not shown as their JSON,
/// which bring their own `__repr__`. PyO3 needs its options spelled out here, or the methods that it derives could
/// not see their own arguments.
macro_rules! value {
    ($(#[$meta:meta])* hash $name:ident($kernel:ty) in $module:literal; $($method:item)*) => {
        $(#[$meta])*
        #[pyclass(frozen, eq, hash, module = $module)]
        #[derive(Clone, PartialEq, Hash)]
        pub(crate) struct $name(pub(crate) $kernel);

        value!(@written $name($kernel); $($method)*);
    };
    ($(#[$meta:meta])* unwritten $name:ident($kernel:ty) in $module:literal; $($method:item)*) => {
        $(#[$meta])*
        #[pyclass(frozen, eq, module = $module)]
        #[derive(Clone, PartialEq)]
        pub(crate) struct $name(pub(crate) $kernel);

        value!(@shared $name($kernel); $($method)*);
    };
    ($(#[$meta:meta])* $name:ident($kernel:ty) in $module:literal; $($method:item)*) => {
        $(#[$meta])*
        #[pyclass(frozen, eq, module = $module)]
        #[derive(Clone, PartialEq)]
        pub(crate) struct $name(pub(crate) $kernel);

        value!(@written $name($kernel); $($method)*);
    };
    (@written $name:ident($kernel:ty); $($method:item)*) => {
        value! {
            @shared $name($kernel);
            $($method)*

            fn to_json(&self) -> PyResult<String> {
                $crate::class::json(&self.0)
            }

            fn __repr__(&self) -> PyResult<String> {
                Ok(format!(concat!(stringify!($name), "({})"), self.to_json()?))
            }
        }
    };
    (@shared $name:ident($kernel:ty); $($method:item)*) => {
        impl From<$kernel> for $name {
            fn from(value: $kernel) -> Self {
                Self(value)
            }
        }

        impl $crate::convert::Argument for $kernel {
            fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
                Ok($crate::convert::instance::<$name>(object)?.get().0.clone())
            }
        }

        #[pymethods]
        impl $name {
            $($method)*

            fn __copy__(slf: Py<Self>) -> Py<Self> {
                slf
            }

            fn __deepcopy__(slf: Py<Self>, _memo: &Bound<'_, PyAny>) -> Py<Self> {
                slf
            }
        }
    };
}

/// Class around a kernel enum without fields. `value` is the name that JSON uses.
///
/// `ord` is for those whose order means something to a caller, and `open` for those that may get more variants. A
/// value of these only goes to the kernel, because one that comes from there could have no name here.
macro_rules! choice {
    (
        $(#[$meta:meta])* ord $name:ident($kernel:ty) in $module:literal
        { $($variant:ident = $value:literal),* $(,)? }
        $($method:item)*
    ) => {
        $(#[$meta])*
        #[pyclass(
            frozen, eq, ord, hash,
            module = $module, rename_all = "SCREAMING_SNAKE_CASE"
        )]
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd)]
        pub(crate) enum $name {
            $($variant),*
        }

        choice!(@closed $name($kernel) { $($variant),* });
        choice!(@shared $name($kernel) { $($variant = $value),* } $($method)*);
    };
    (
        $(#[$meta:meta])* open $name:ident($kernel:ty) in $module:literal
        { $($variant:ident = $value:literal),* $(,)? }
        $($method:item)*
    ) => {
        $(#[$meta])*
        #[pyclass(
            frozen, eq, hash,
            module = $module, rename_all = "SCREAMING_SNAKE_CASE"
        )]
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        pub(crate) enum $name {
            $($variant),*
        }

        choice!(@shared $name($kernel) { $($variant = $value),* } $($method)*);
    };
    (
        $(#[$meta:meta])* $name:ident($kernel:ty) in $module:literal
        { $($variant:ident = $value:literal),* $(,)? }
        $($method:item)*
    ) => {
        choice! {
            $(#[$meta])* open $name($kernel) in $module { $($variant = $value),* }
            $($method)*
        }
        choice!(@closed $name($kernel) { $($variant),* });
    };
    (@closed $name:ident($kernel:ty) { $($variant:ident),* }) => {
        impl From<$kernel> for $name {
            fn from(value: $kernel) -> Self {
                match value {
                    $(<$kernel>::$variant => Self::$variant),*
                }
            }
        }
    };
    (
        @shared $name:ident($kernel:ty) { $($variant:ident = $value:literal),* }
        $($method:item)*
    ) => {
        impl From<$name> for $kernel {
            fn from(value: $name) -> Self {
                match value {
                    $($name::$variant => Self::$variant),*
                }
            }
        }

        impl $crate::convert::Argument for $kernel {
            fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
                Ok((*$crate::convert::instance::<$name>(object)?.get()).into())
            }
        }

        #[pymethods]
        impl $name {
            #[new]
            fn new(value: &Bound<'_, PyAny>) -> PyResult<Self> {
                match $crate::convert::text(value, $crate::convert::MAX_VARIANT_CHARS)? {
                    $($value => Ok(Self::$variant),)*
                    _ => Err($crate::error::invalid(
                        "unknown_name",
                        concat!("not the name of a ", stringify!($name)),
                    )),
                }
            }

            #[getter]
            fn value(&self) -> &'static str {
                match self {
                    $(Self::$variant => $value),*
                }
            }

            fn __copy__(slf: Py<Self>) -> Py<Self> {
                slf
            }

            fn __deepcopy__(slf: Py<Self>, _memo: &Bound<'_, PyAny>) -> Py<Self> {
                slf
            }

            $($method)*
        }
    };
}

/// Kernel name of at most `$most` bytes that is a plain `str` in Python.
macro_rules! name {
    ($name:ty, $most:expr) => {
        impl $crate::convert::Argument for $name {
            fn read(object: &Bound<'_, PyAny>) -> PyResult<Self> {
                Self::new($crate::convert::text(object, $most)?).map_err($crate::error::refuse)
            }
        }
    };
}
