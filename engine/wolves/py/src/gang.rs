//! Classes over `wolves::gang`: its names, its texts, and two of its small words. The messages between a program and an
//! engine come with the calls.

use std::str::FromStr;

use pyo3::{
    exceptions::PyTypeError,
    prelude::*,
    types::{PyBytes, PyString},
};
use wolves::{
    gang::{self as kernel, TextError},
    policy::MAX_PRINCIPAL_ID_BYTES,
};

use crate::{
    convert::{self, Checked, exact_str},
    error::Coded,
};

impl Coded for TextError {
    fn code(&self) -> &'static str {
        match self {
            Self::Blank => "blank",
            Self::TooLong { .. } => "too_long",
            Self::NotOneLine => "not_one_line",
            Self::HiddenCharacter => "hidden_character",
            Self::NotUtf8 => "not_utf8",
            Self::NotAName { .. } => "not_a_name",
            // The kernel may get more reasons.
            _ => "refused",
        }
    }
}

/// Characters that no name exceeds. The longest is that of a start, which has an agent and two numbers.
const MAX_NAME_CHARS: usize = 2 * MAX_PRINCIPAL_ID_BYTES;

/// Reads a name. One that is too long for any is read as an empty one. The kernel refuses both alike.
fn parsed<T: FromStr<Err = TextError>>(name: &Bound<'_, PyAny>) -> PyResult<T> {
    let raw = if exact_str(name)?.len()? > MAX_NAME_CHARS {
        ""
    } else {
        convert::text(name, MAX_NAME_CHARS)?
    };
    raw.parse().checked()
}

fn agent(name: &Bound<'_, PyAny>) -> PyResult<kernel::AgentId> {
    kernel::AgentId::new(convert::text(name, MAX_PRINCIPAL_ID_BYTES)?).checked()
}

/// Immutable class around a name, which is made from its text by `$read`, and is shown as that. Rust writes no JSON
/// of it.
macro_rules! named {
    ($(#[$meta:meta])* $name:ident by $read:ident; $($method:item)*) => {
        $(#[$meta])*
        #[pyclass(frozen, eq, ord, hash, module = "wolves.gang")]
        #[derive(Clone, PartialEq, PartialOrd, Hash)]
        pub(crate) struct $name(pub(crate) kernel::$name);

        value! {
            @shared $name(kernel::$name);

            #[new]
            fn new(name: &Bound<'_, PyAny>) -> PyResult<Self> {
                $read(name).map(Self)
            }

            $($method)*

            fn __str__(&self) -> String {
                self.0.to_string()
            }

            fn __repr__(&self) -> String {
                format!(concat!(stringify!($name), "({:?})"), self.0.to_string())
            }
        }
    };
}

named! {
    /// One life of the gang, such as `E1`. An engine that starts over may count from 1 again, and this keeps what it
    /// counts then apart from what it counted before. A later one is greater.
    GangEpoch by parsed;

    #[getter]
    fn number(&self) -> u64 {
        self.0.number().get()
    }
}

named! {
    /// Name of an agent: 1 to 128 bytes of `[a-z0-9._-]`, of which the first is a letter or a digit. Its `str` is the
    /// principal of the agent's `PolicyGrant`.
    AgentId by agent;
}

named! {
    /// A task, such as `E1:T1`.
    TaskId by parsed;

    /// The life of the gang that it belongs to.
    #[getter]
    fn epoch(&self) -> GangEpoch {
        self.0.epoch().into()
    }

    #[getter]
    fn number(&self) -> u64 {
        self.0.number().get()
    }
}

named! {
    /// What shuts a place where a write may be half done, such as `E1:B1`. It is a name and no proof.
    Barrier by parsed;

    /// The life of the gang that it belongs to.
    #[getter]
    fn epoch(&self) -> GangEpoch {
        self.0.epoch().into()
    }

    #[getter]
    fn number(&self) -> u64 {
        self.0.number().get()
    }
}

named! {
    /// One start of one agent, such as `E1:ada:g1`. A worker that was cut off may still be at work while another runs
    /// under the same name, and this tells the two apart. It is a name and no proof.
    Incarnation by parsed;

    /// The life of the gang that the start belongs to.
    #[getter]
    fn epoch(&self) -> GangEpoch {
        self.0.epoch().into()
    }

    /// Whose start it is.
    #[getter]
    fn agent(&self) -> AgentId {
        self.0.agent().clone().into()
    }

    /// Its number. A later start of the agent has a higher one, and there may be none with a number in between.
    #[getter]
    fn generation(&self) -> u64 {
        self.0.generation().get()
    }
}

named! {
    /// A point in the history of the gang, such as `E1:42`. It also stands for the state that a file was in then.
    Revision by parsed;

    /// The life of the gang that the history belongs to.
    #[getter]
    fn epoch(&self) -> GangEpoch {
        self.0.epoch().into()
    }

    /// How many entries there are up to here. 0 is before the first.
    #[getter]
    fn count(&self) -> u64 {
        self.0.count()
    }
}

/// Immutable class around what somebody wrote. A property gives it. Python takes `repr` for `str` too, and that is the
/// `Debug` of the kernel, which shows only how long it is.
macro_rules! closed {
    ($(#[$meta:meta])* $name:ident; $($method:item)*) => {
        $(#[$meta])*
        #[pyclass(frozen, eq, hash, module = "wolves.gang")]
        #[derive(Clone, PartialEq, Hash)]
        pub(crate) struct $name(pub(crate) kernel::$name);

        value! {
            @shared $name(kernel::$name);

            $($method)*

            fn __repr__(&self) -> String {
                format!("{:?}", self.0)
            }
        }
    };
}

macro_rules! texts {
    ($($(#[$meta:meta])* $name:ident;)+) => {$(
        closed! {
            $(#[$meta])*
            $name;

            #[new]
            fn new(text: &Bound<'_, PyAny>) -> PyResult<Self> {
                let raw = convert::text(text, kernel::$name::MAX_BYTES)?;
                kernel::$name::new(raw).checked().map(Self)
            }

            // `PyString::new` would panic if there is no memory, and so would `PyBytes::new` below.
            #[getter]
            fn text<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyString>> {
                PyString::from_bytes(py, self.0.as_ref())
            }
        }
    )+};
}

texts! {
    /// What a task is called: one line of at most 256 bytes. Something in it shows, and nothing hides. `str` and `repr`
    /// say only how long it is.
    TaskTitle;
    /// What is said to an agent, in at most 4096 bytes. Something in it shows. `str` and `repr` say only how long it
    /// is.
    Prompt;
    /// What an agent said in return, in at most 131072 bytes, possibly nothing. `str` and `repr` say only how long it
    /// is.
    Answer;
}

closed! {
    /// All that a file is to have in it, possibly nothing: at most 1048576 bytes of UTF-8. `str` and `repr` say only
    /// how many. A later version may take any bytes, so this gives `bytes` also for a `str`.
    Contents;

    #[new]
    fn new(data: &Bound<'_, PyAny>) -> PyResult<Self> {
        let raw = if let Ok(bytes) = data.cast_exact::<PyBytes>() {
            bytes.as_bytes()
        } else if data.is_exact_instance_of::<PyString>() {
            convert::text(data, kernel::Contents::MAX_BYTES)?.as_bytes()
        } else {
            return Err(PyTypeError::new_err("expected an exact str or bytes"));
        };
        kernel::Contents::new(raw).checked().map(Self)
    }

    #[getter]
    fn data<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyBytes>> {
        let bytes: &[u8] = self.0.as_ref();
        PyBytes::new_with(py, bytes.len(), |room| {
            room.copy_from_slice(bytes);
            Ok(())
        })
    }
}

choice! {
    /// How a task ended: what it asked for is there, or is not there although it was tried, or nobody wants it any
    /// more. There may be more ways in a later version.
    open TaskEnd(kernel::TaskEnd) in "wolves.gang" {
        Completed = "completed",
        Failed = "failed",
        Cancelled = "cancelled",
    }
}

choice! {
    /// Why there is no answer: the prompt was refused before it left, or no answer came, or one that could not be read
    /// or was too long, or one that came too late. There may be more reasons in a later version.
    open Silence(kernel::Silence) in "wolves.gang" {
        NotSent = "not_sent",
        Failed = "failed",
        Unusable = "unusable",
        Late = "late",
    }
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<GangEpoch>()?;
    m.add_class::<AgentId>()?;
    m.add_class::<TaskId>()?;
    m.add_class::<Barrier>()?;
    m.add_class::<Incarnation>()?;
    m.add_class::<Revision>()?;
    m.add_class::<TaskTitle>()?;
    m.add_class::<Prompt>()?;
    m.add_class::<Answer>()?;
    m.add_class::<Contents>()?;
    m.add_class::<TaskEnd>()?;
    m.add_class::<Silence>()
}
