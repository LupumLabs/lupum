//! CPython bindings for Vav's admitted Boolean functions.

use std::{
    sync::atomic::{AtomicBool, Ordering},
    thread,
};

use proc_macro2::{Span, TokenStream, TokenTree};
use pyo3::{
    exceptions::{PyImportError, PyOSError, PyRuntimeError, PyTypeError, PyValueError},
    ffi,
    prelude::*,
    sync::PyOnceLock,
    types::{PyBool, PyBoolMethods, PyString, PyStringMethods, PyTuple, PyTupleMethods},
};
use vav::{
    admission::MAX_INPUTS,
    boolean::{ArityError, Term},
    syntax::PARSER_STACK_BYTES,
};

const MAX_SOURCE_BYTES: usize = 16 * 1024;
const MAX_IDENTIFIERS: usize = 64;
const MAX_DELIMITER_GROUPS: usize = 32;

/// An admitted Boolean Rust function with inputs in declaration order.
#[pyclass(frozen, module = "vav")]
struct Program {
    term: Term,
}

#[pymethods]
impl Program {
    /// Parse a complete Boolean Rust function subject to Vav's source limits.
    #[staticmethod]
    fn parse(source: &Bound<'_, PyString>) -> PyResult<Self> {
        // Bound UTF-8 conversion before requesting it from CPython.
        if source.code_point_len()? > MAX_SOURCE_BYTES {
            return Err(source_limit());
        }
        let source = source.to_str()?;
        if source.len() > MAX_SOURCE_BYTES {
            return Err(source_limit());
        }

        // The parser borrows the UTF-8 bytes until join. Holding the GIL
        // limits us to one parser thread at a time.
        thread::scope(|scope| {
            let parser = thread::Builder::new()
                .stack_size(PARSER_STACK_BYTES)
                .spawn_scoped(scope, move || parse_term(source))
                .map_err(|error| {
                    PyOSError::new_err(format!("could not start Vav parser ({error})"))
                })?;
            let term = parser
                .join()
                .map_err(|_| PyRuntimeError::new_err("Vav parser thread panicked"))?
                .map_err(PyValueError::new_err)?;
            Ok(Self { term })
        })
    }

    /// The number of declared Boolean inputs.
    #[getter]
    fn arity(&self) -> usize {
        self.term.arity()
    }

    /// Evaluate positional bools in declaration order.
    #[pyo3(signature = (*inputs))]
    fn __call__(&self, inputs: &Bound<'_, PyTuple>) -> PyResult<bool> {
        let expected = self.arity();
        let actual = inputs.len();
        if actual != expected {
            return Err(PyTypeError::new_err(
                ArityError { expected, actual }.to_string(),
            ));
        }
        let mut values = [false; MAX_INPUTS];
        let values = &mut values[..expected];
        for (index, (input, value)) in inputs.iter().zip(values.iter_mut()).enumerate() {
            *value = input
                .cast_exact::<PyBool>()
                .map_err(|_| {
                    PyTypeError::new_err(format!("Program expects a bool for input {}", index + 1))
                })?
                .is_true();
        }
        self.term
            .apply(values)
            .map_err(|error| PyTypeError::new_err(error.to_string()))
    }
}

fn source_limit() -> PyErr {
    PyValueError::new_err(format!("Vav source exceeds {MAX_SOURCE_BYTES} UTF-8 bytes"))
}

fn parse_term(source: &str) -> Result<Term, String> {
    // proc-macro2 lexes and drops nested token groups iteratively.
    let tokens = source
        .parse()
        .map_err(|error: proc_macro2::LexError| diagnostic(&error, error.span()))?;
    check_token_budgets(&tokens)?;
    let program =
        vav::boolean::Program::parse(tokens).map_err(|error| diagnostic(&error, error.span()))?;
    Ok(program.lower())
}

fn check_token_budgets(tokens: &TokenStream) -> Result<(), String> {
    // Keywords and sibling delimiter groups can produce deeply nested syntax
    // trees. Bound both before recursive parsing or diagnostic rendering.
    let mut pending = vec![tokens.clone().into_iter()];
    let mut identifiers = 0;
    let mut groups = 0;
    while let Some(stream) = pending.last_mut() {
        match stream.next() {
            Some(TokenTree::Group(group)) => {
                groups += 1;
                if groups > MAX_DELIMITER_GROUPS {
                    return Err(diagnostic(
                        &format!("syntax exceeds {MAX_DELIMITER_GROUPS} delimiter groups"),
                        group.span_open(),
                    ));
                }
                pending.push(group.stream().into_iter());
            }
            Some(TokenTree::Ident(ident)) => {
                identifiers += 1;
                if identifiers > MAX_IDENTIFIERS {
                    return Err(diagnostic(
                        &format!("syntax exceeds {MAX_IDENTIFIERS} identifier tokens"),
                        ident.span(),
                    ));
                }
            }
            Some(_) => {}
            None => {
                pending.pop();
            }
        }
    }
    Ok(())
}

fn diagnostic(error: &impl std::fmt::Display, span: Span) -> String {
    // Lexer errors can point to a real source position with an empty range.
    if span.byte_range().is_empty() && span.source_text().is_none() {
        return error.to_string();
    }
    let start = span.start();
    format!("{error} (line {}, column {})", start.line, start.column + 1)
}

#[expect(
    unsafe_code,
    reason = "CPython's Stable ABI exposes interpreter ownership and finalization"
)]
fn require_main_interpreter(py: Python<'_>) -> PyResult<()> {
    static FINALIZED: AtomicBool = AtomicBool::new(false);
    static REGISTERED: PyOnceLock<()> = PyOnceLock::new();

    extern "C" fn mark_finalized() {
        FINALIZED.store(true, Ordering::Release);
    }

    // SAFETY: `py` witnesses an attached thread. CPython returns its live interpreter state.
    let id = unsafe { ffi::PyInterpreterState_GetID(ffi::PyInterpreterState_Get()) };
    if id == -1 {
        return Err(PyErr::fetch(py));
    }
    if id != 0 {
        return Err(PyImportError::new_err(
            "Vav requires the main CPython interpreter",
        ));
    }
    if FINALIZED.load(Ordering::Acquire) {
        return Err(PyImportError::new_err(
            "Vav cannot be imported after CPython finalization",
        ));
    }
    REGISTERED.get_or_try_init(py, || {
        // SAFETY: CPython retains loaded extensions through finalization.
        // The callback uses process-lifetime state and calls no Python API.
        if unsafe { ffi::Py_AtExit(Some(mark_finalized)) } != 0 {
            return Err(PyImportError::new_err(
                "Vav could not register its CPython finalization guard",
            ));
        }
        Ok(())
    })?;
    Ok(())
}

/// Admitted Boolean Rust functions for Python.
#[pymodule(name = "_native", gil_used = true)]
fn native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    require_main_interpreter(module.py())?;
    module.add_class::<Program>()
}
