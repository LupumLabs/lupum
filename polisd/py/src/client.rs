//! Python wrappers for `polisd::client::UnixDoor` and `polisd::client::Client`.

use std::path::PathBuf;
use std::time::{Duration, Instant};

#[cfg(any(target_os = "linux", target_os = "macos"))]
use std::sync::{Arc, Mutex};

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
use polisd::client::Fault;
#[cfg(any(target_os = "linux", target_os = "macos"))]
use polisd::client::{Client as CoreClient, DeliveryError, Fault, Frame, UnixDoor as CoreUnixDoor};

use pyo3::{
    exceptions::{PyTypeError, PyValueError},
    prelude::*,
    types::{PyBool, PyBytes},
};

use crate::{
    error::{client_err, delivery_err, not_taken_fault, protocol_err},
    wire::{
        Capabilities, Envelope, Principal, Query, Reply, Retry, Write, extract_bytes,
        extract_principal,
    },
};

const MAX_TIMEOUT_SECS: f64 = 86_400.0 * 365.0;

fn deadline_from_secs(timeout_secs: &Bound<'_, PyAny>) -> PyResult<Instant> {
    if timeout_secs.is_instance_of::<PyBool>() {
        return Err(PyTypeError::new_err(
            "timeout_secs must be a float or int, not bool",
        ));
    }
    let secs: f64 = timeout_secs.extract()?;
    if !secs.is_finite() || secs < 0.0 || secs > MAX_TIMEOUT_SECS {
        return Err(PyValueError::new_err(
            "timeout_secs must be finite and between 0 and 31536000 seconds",
        ));
    }
    Ok(Instant::now() + Duration::from_secs_f64(secs))
}

/// Private local Unix-socket transport anchored to an open `0o700` state directory.
#[pyclass(frozen, module = "polisd")]
pub(crate) struct UnixDoor {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Arc<Mutex<Option<CoreUnixDoor>>>,
}

#[pymethods]
impl UnixDoor {
    /// Open and verify a private `0o700` Polis state directory without creating it.
    #[staticmethod]
    fn open(state_dir: PathBuf) -> PyResult<Self> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let door = CoreUnixDoor::open(&state_dir).map_err(not_taken_fault)?;
            Ok(Self {
                inner: Arc::new(Mutex::new(Some(door))),
            })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = state_dir;
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Check daemon reachability within `timeout_secs` without delivering a request.
    #[pyo3(signature = (timeout_secs = None))]
    fn listens(&self, py: Python<'_>, timeout_secs: Option<&Bound<'_, PyAny>>) -> PyResult<()> {
        let until = match timeout_secs {
            Some(v) => deadline_from_secs(v)?,
            None => Instant::now() + Duration::from_secs(5),
        };
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let inner = Arc::clone(&self.inner);
            py.detach(move || {
                let guard = inner.try_lock().map_err(|_| Fault::Busy)?;
                let door = guard.as_ref().ok_or(Fault::Offline)?;
                door.listens(until)
            })
            .map_err(not_taken_fault)
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (py, until);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Exchange one validated single-line frame and return the reply bytes (without newline).
    #[pyo3(signature = (frame, timeout_secs = None))]
    fn exchange<'py>(
        &self,
        py: Python<'py>,
        frame: &Bound<'py, PyAny>,
        timeout_secs: Option<&Bound<'py, PyAny>>,
    ) -> PyResult<Bound<'py, PyBytes>> {
        let bytes = extract_bytes(frame, "frame")?;
        let until = match timeout_secs {
            Some(v) => deadline_from_secs(v)?,
            None => Instant::now() + Duration::from_secs(5),
        };
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            // Validate framing before detaching.
            let _ = Frame::new(&bytes).map_err(protocol_err)?;
            let inner = Arc::clone(&self.inner);
            let answer = py
                .detach(move || {
                    let validated = Frame::new(&bytes).expect("already validated");
                    let guard = inner
                        .try_lock()
                        .map_err(|_| DeliveryError::NotTaken(Fault::Busy))?;
                    let door = guard
                        .as_ref()
                        .ok_or(DeliveryError::NotTaken(Fault::Offline))?;
                    door.exchange(validated, until)
                })
                .map_err(delivery_err)?;
            Ok(PyBytes::new(py, &answer))
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (bytes, until, protocol_err, delivery_err);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Release the pinned directory file descriptor.
    fn close(&self) -> PyResult<()> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let mut guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            guard.take();
            Ok(())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            Ok(())
        }
    }

    fn __enter__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    fn __exit__(
        &self,
        _exc_type: Option<&Bound<'_, PyAny>>,
        _exc_val: Option<&Bound<'_, PyAny>>,
        _exc_tb: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<bool> {
        self.close()?;
        Ok(false)
    }

    fn __repr__(&self) -> &'static str {
        "UnixDoor(..)"
    }
}

/// Synchronous, deadline-bounded Polis client enforcing one in-flight request.
#[pyclass(frozen, module = "polisd")]
pub(crate) struct Client {
    caller: Principal,
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    inner: Arc<Mutex<Option<CoreClient<CoreUnixDoor>>>>,
}

#[pymethods]
impl Client {
    /// Discover capabilities over an opened `UnixDoor` or a private state directory path.
    #[staticmethod]
    #[pyo3(signature = (door, caller, timeout_secs = None))]
    fn connect(
        py: Python<'_>,
        door: &Bound<'_, PyAny>,
        caller: &Bound<'_, PyAny>,
        timeout_secs: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let principal = extract_principal(caller)?;
        let until = match timeout_secs {
            Some(v) => deadline_from_secs(v)?,
            None => Instant::now() + Duration::from_secs(5),
        };
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let core_door = if let Ok(py_door) = door.cast::<UnixDoor>() {
                let mut guard = py_door
                    .get()
                    .inner
                    .try_lock()
                    .map_err(|_| not_taken_fault(Fault::Busy))?;
                guard
                    .take()
                    .ok_or_else(|| not_taken_fault(Fault::Offline))?
            } else {
                let path: PathBuf = door.extract()?;
                CoreUnixDoor::open(&path).map_err(not_taken_fault)?
            };
            let caller_clone = principal.clone();
            let client = py
                .detach(move || CoreClient::connect(core_door, caller_clone, until))
                .map_err(client_err)?;
            Ok(Self {
                caller: Principal::from_core(principal),
                inner: Arc::new(Mutex::new(Some(client))),
            })
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (py, door, principal, until, client_err);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Principal bound to this client session.
    #[getter]
    fn caller(&self) -> Principal {
        self.caller.clone()
    }

    /// Latest discovered capabilities snapshot.
    #[getter]
    fn capabilities(&self) -> PyResult<Capabilities> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            let client = guard
                .as_ref()
                .ok_or_else(|| not_taken_fault(Fault::Offline))?;
            Ok(Capabilities::from_core(client.capabilities().clone()))
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Submit an original or retried `Envelope` within `timeout_secs`.
    #[pyo3(signature = (envelope, timeout_secs = None))]
    fn submit(
        &self,
        py: Python<'_>,
        envelope: &Envelope,
        timeout_secs: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Reply> {
        let until = match timeout_secs {
            Some(v) => deadline_from_secs(v)?,
            None => Instant::now() + Duration::from_secs(5),
        };
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let env = envelope.inner.clone();
            let inner = Arc::clone(&self.inner);
            let reply = py
                .detach(move || {
                    let mut guard = inner.try_lock().map_err(|_| {
                        polisd::client::Error::Delivery(DeliveryError::NotTaken(Fault::Busy))
                    })?;
                    let client = guard.as_mut().ok_or(polisd::client::Error::Delivery(
                        DeliveryError::NotTaken(Fault::Offline),
                    ))?;
                    client.submit(&env, until)
                })
                .map_err(client_err)?;
            Ok(Reply::from_core(reply))
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (py, envelope, until);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Execute a typed read or stream `Query` within `timeout_secs`.
    #[pyo3(signature = (query, timeout_secs = None))]
    fn query(
        &self,
        py: Python<'_>,
        query: &Query,
        timeout_secs: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Reply> {
        let until = match timeout_secs {
            Some(v) => deadline_from_secs(v)?,
            None => Instant::now() + Duration::from_secs(5),
        };
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let q = query.inner.clone();
            let inner = Arc::clone(&self.inner);
            let reply = py
                .detach(move || {
                    let mut guard = inner.try_lock().map_err(|_| {
                        polisd::client::Error::Delivery(DeliveryError::NotTaken(Fault::Busy))
                    })?;
                    let client = guard.as_mut().ok_or(polisd::client::Error::Delivery(
                        DeliveryError::NotTaken(Fault::Offline),
                    ))?;
                    client.query(&q, until)
                })
                .map_err(client_err)?;
            Ok(Reply::from_core(reply))
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (py, query, until);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Execute a typed `Write` with an explicit caller-owned `Retry` identity within `timeout_secs`.
    #[pyo3(signature = (write, identity, timeout_secs = None))]
    fn write(
        &self,
        py: Python<'_>,
        write: &Write,
        identity: &Retry,
        timeout_secs: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Reply> {
        let until = match timeout_secs {
            Some(v) => deadline_from_secs(v)?,
            None => Instant::now() + Duration::from_secs(5),
        };
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let w = write.inner.clone();
            let id = identity.inner.clone();
            let inner = Arc::clone(&self.inner);
            let reply = py
                .detach(move || {
                    let mut guard = inner.try_lock().map_err(|_| {
                        polisd::client::Error::Delivery(DeliveryError::NotTaken(Fault::Busy))
                    })?;
                    let client = guard.as_mut().ok_or(polisd::client::Error::Delivery(
                        DeliveryError::NotTaken(Fault::Offline),
                    ))?;
                    client.write(&w, &id, until)
                })
                .map_err(client_err)?;
            Ok(Reply::from_core(reply))
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = (py, write, identity, until);
            Err(not_taken_fault(Fault::Offline))
        }
    }

    /// Close the client and release its underlying `UnixDoor`.
    fn close(&self) -> PyResult<()> {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            let mut guard = self
                .inner
                .try_lock()
                .map_err(|_| not_taken_fault(Fault::Busy))?;
            guard.take();
            Ok(())
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            Ok(())
        }
    }

    fn __enter__(slf: Py<Self>) -> Py<Self> {
        slf
    }

    fn __exit__(
        &self,
        _exc_type: Option<&Bound<'_, PyAny>>,
        _exc_val: Option<&Bound<'_, PyAny>>,
        _exc_tb: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<bool> {
        self.close()?;
        Ok(false)
    }

    fn __repr__(&self) -> &'static str {
        "Client(..)"
    }
}

/// Register client classes on `module`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<UnixDoor>()?;
    module.add_class::<Client>()?;
    Ok(())
}
