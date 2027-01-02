//! Typed Python exception hierarchy mirroring `polisd::wire::ProtocolError`
//! and `polisd::client::{DeliveryError, Fault, Error}`.

use std::io::ErrorKind;

use polisd::{
    client::{DeliveryError as CoreDeliveryError, Error as CoreClientError, Fault},
    wire::{ProtocolError as CoreProtocolError, Refusal as CoreRefusal},
};
use pyo3::{create_exception, exceptions::PyException, prelude::*, types::PyDict};

use crate::wire::{Refusal, json_to_py};

create_exception!(
    polisd,
    PolisdError,
    PyException,
    "Base exception for all polisd wire and client errors."
);
create_exception!(
    polisd,
    ProtocolError,
    PolisdError,
    "Local wire validation, framing, or canonical encoding error."
);
create_exception!(
    polisd,
    DeliveryError,
    PolisdError,
    "Transport delivery error before confirmation."
);
create_exception!(
    polisd,
    NotTakenError,
    DeliveryError,
    "The daemon cannot have applied this request; safe to abandon or reissue."
);
create_exception!(
    polisd,
    UnansweredError,
    DeliveryError,
    "A complete delimited request may have reached the daemon; reconcile or retry only with the original envelope and idempotency identity."
);
create_exception!(
    polisd,
    RefusalError,
    PolisdError,
    "The peer returned a structured refusal."
);

/// Register all exception types and default attribute descriptors on `module`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    let py = module.py();

    let base = py.get_type::<PolisdError>();
    let proto = py.get_type::<ProtocolError>();
    proto.setattr("code", py.None())?;

    let delivery = py.get_type::<DeliveryError>();
    delivery.setattr("fault", py.None())?;
    delivery.setattr("protocol_code", py.None())?;
    delivery.setattr("io_kind", py.None())?;
    delivery.setattr("not_taken", false)?;
    delivery.setattr("unanswered", false)?;

    let not_taken = py.get_type::<NotTakenError>();
    not_taken.setattr("not_taken", true)?;
    not_taken.setattr("unanswered", false)?;

    let unanswered = py.get_type::<UnansweredError>();
    unanswered.setattr("not_taken", false)?;
    unanswered.setattr("unanswered", true)?;

    let refused = py.get_type::<RefusalError>();
    refused.setattr("refusal", py.None())?;
    refused.setattr("code", py.None())?;
    refused.setattr("text", py.None())?;
    refused.setattr("first", py.None())?;
    refused.setattr("state", py.None())?;

    module.add("PolisdError", base)?;
    module.add("ProtocolError", proto)?;
    module.add("DeliveryError", delivery)?;
    module.add("NotTakenError", not_taken)?;
    module.add("UnansweredError", unanswered)?;
    module.add("RefusalError", refused)?;
    Ok(())
}

/// Stable machine-readable code for `polisd::wire::ProtocolError`.
pub(crate) fn protocol_code(err: CoreProtocolError) -> &'static str {
    match err {
        CoreProtocolError::Limit => "limit",
        CoreProtocolError::Encoding => "encoding",
        CoreProtocolError::Version => "version",
        CoreProtocolError::Principal => "principal",
        CoreProtocolError::Envelope => "envelope",
        CoreProtocolError::Operation => "operation",
        CoreProtocolError::Effect => "effect",
        CoreProtocolError::Identity => "identity",
        CoreProtocolError::Capabilities => "capabilities",
        CoreProtocolError::Unsupported => "unsupported",
        CoreProtocolError::Payload => "payload",
        CoreProtocolError::Answer => "answer",
        _ => "unknown",
    }
}

/// Stable machine-readable label for `polisd::client::Fault`.
pub(crate) fn fault_name(fault: Fault) -> &'static str {
    match fault {
        Fault::Timeout => "timeout",
        Fault::Offline => "offline",
        Fault::Identity => "identity",
        Fault::Busy => "busy",
        Fault::Protocol(_) => "protocol",
        Fault::Io(_) => "io",
        _ => "unknown",
    }
}

fn io_kind_name(kind: ErrorKind) -> &'static str {
    match kind {
        ErrorKind::NotFound => "not_found",
        ErrorKind::PermissionDenied => "permission_denied",
        ErrorKind::ConnectionRefused => "connection_refused",
        ErrorKind::ConnectionReset => "connection_reset",
        ErrorKind::ConnectionAborted => "connection_aborted",
        ErrorKind::NotConnected => "not_connected",
        ErrorKind::BrokenPipe => "broken_pipe",
        ErrorKind::WouldBlock => "would_block",
        ErrorKind::TimedOut => "timed_out",
        ErrorKind::Interrupted => "interrupted",
        ErrorKind::WriteZero => "write_zero",
        ErrorKind::UnexpectedEof => "unexpected_eof",
        ErrorKind::InvalidInput => "invalid_input",
        ErrorKind::InvalidData => "invalid_data",
        _ => "other",
    }
}

/// Convert a `polisd::wire::ProtocolError` into a typed Python `ProtocolError`.
pub(crate) fn protocol_err(err: CoreProtocolError) -> PyErr {
    let py_err = ProtocolError::new_err(err.to_string());
    let code = protocol_code(err);
    Python::attach(|py| match py_err.value(py).setattr("code", code) {
        Ok(()) => py_err,
        Err(attr_err) => attr_err,
    })
}

/// Convert a `polisd::client::Fault` into a `NotTakenError` (used for pre-handoff
/// operations such as `UnixDoor.open` and `UnixDoor.listens`).
pub(crate) fn not_taken_fault(fault: Fault) -> PyErr {
    delivery_err(CoreDeliveryError::NotTaken(fault))
}

/// Convert a `polisd::client::DeliveryError` into `NotTakenError` or `UnansweredError`.
pub(crate) fn delivery_err(err: CoreDeliveryError) -> PyErr {
    let (is_not_taken, fault, py_err) = match err {
        CoreDeliveryError::NotTaken(fault) => {
            (true, fault, NotTakenError::new_err(err.to_string()))
        }
        CoreDeliveryError::Unanswered(fault) => {
            (false, fault, UnansweredError::new_err(err.to_string()))
        }
    };
    let fault_str = fault_name(fault);
    let proto_code = match fault {
        Fault::Protocol(why) => Some(protocol_code(why)),
        _ => None,
    };
    let io_kind = match fault {
        Fault::Io(kind) => Some(io_kind_name(kind)),
        _ => None,
    };
    Python::attach(|py| {
        let value = py_err.value(py);
        let apply = || -> PyResult<()> {
            value.setattr("fault", fault_str)?;
            value.setattr("protocol_code", proto_code)?;
            value.setattr("io_kind", io_kind)?;
            value.setattr("not_taken", is_not_taken)?;
            value.setattr("unanswered", !is_not_taken)?;
            Ok(())
        };
        match apply() {
            Ok(()) => py_err,
            Err(attr_err) => attr_err,
        }
    })
}

/// Convert a `polisd::wire::Refusal` into a typed Python `RefusalError`.
pub(crate) fn refusal_err(refusal: CoreRefusal) -> PyErr {
    let msg = format!("{}: {}", refusal.code(), refusal.text());
    let py_err = RefusalError::new_err(msg);
    Python::attach(|py| {
        let value = py_err.value(py);
        let apply = || -> PyResult<()> {
            let code = refusal.code().to_owned();
            let text = refusal.text().to_owned();
            let first = match refusal.first() {
                Some(coord) => {
                    let dict = PyDict::new(py);
                    dict.set_item("thread", coord.thread.as_str())?;
                    dict.set_item("entry", coord.entry)?;
                    dict.into_any().unbind()
                }
                None => py.None(),
            };
            let state = match refusal.state() {
                Some(body) => {
                    let val: serde_json::Value =
                        serde_json::from_slice(&body.encode()).unwrap_or(serde_json::Value::Null);
                    json_to_py(py, &val)?
                }
                None => py.None(),
            };
            let py_refusal = Py::new(py, Refusal::from_core(refusal))?;
            value.setattr("refusal", py_refusal)?;
            value.setattr("code", code)?;
            value.setattr("text", text)?;
            value.setattr("first", first)?;
            value.setattr("state", state)?;
            Ok(())
        };
        match apply() {
            Ok(()) => py_err,
            Err(attr_err) => attr_err,
        }
    })
}

/// Convert any `polisd::client::Error` into its corresponding typed Python exception.
pub(crate) fn client_err(err: CoreClientError) -> PyErr {
    match err {
        CoreClientError::Invalid(why) => protocol_err(why),
        CoreClientError::Delivery(why) => delivery_err(why),
        CoreClientError::Refused(refusal) => refusal_err(refusal),
        _ => PolisdError::new_err(err.to_string()),
    }
}
