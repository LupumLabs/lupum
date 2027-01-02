//! One owner, one in-flight request, one absolute deadline.
//!
//! Capability discovery precedes application operations. Only the caller
//! decides whether to retry, preserving its original envelope and identity.

use alloc::vec::Vec;
use core::fmt;
use std::{io::ErrorKind, time::Instant};

use crate::wire::{
    self, Capabilities, Effect, Envelope, MAX_REQUEST_BYTES, Payload, Principal, ProtocolError,
    Query, Refusal, Reply, ReplyBody, Retry, Verb, Write,
};

#[cfg(any(target_os = "linux", target_os = "macos"))]
mod unix;
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use unix::UnixDoor;

#[cfg(test)]
mod tests;

/// A single validated request body, before transport framing.
#[derive(Clone, Copy)]
pub struct Frame<'a>(&'a [u8]);

impl<'a> Frame<'a> {
    /// Validate framing independently of the application dialect.
    ///
    /// # Errors
    ///
    /// Rejects empty, multiline and oversized requests.
    pub fn new(bytes: &'a [u8]) -> Result<Self, ProtocolError> {
        if bytes.len() >= MAX_REQUEST_BYTES {
            return Err(ProtocolError::Limit);
        }
        if bytes.is_empty() || bytes.contains(&b'\n') {
            return Err(ProtocolError::Encoding);
        }
        Ok(Self(bytes))
    }

    /// Exact bytes to transmit.
    #[must_use]
    pub const fn bytes(self) -> &'a [u8] {
        self.0
    }
}

impl fmt::Debug for Frame<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Frame({} bytes)", self.0.len())
    }
}

/// A transport failure without ambient paths, payloads or subprocess diagnostics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Fault {
    /// The deadline elapsed.
    Timeout,
    /// No server is listening.
    Offline,
    /// The local peer or its state directory failed an identity check.
    Identity,
    /// A bounded resource or the peer is busy.
    Busy,
    /// A frame or reply was incomplete or contradictory.
    Protocol(ProtocolError),
    /// A system call failed.
    Io(ErrorKind),
}

impl From<ErrorKind> for Fault {
    fn from(value: ErrorKind) -> Self {
        match value {
            ErrorKind::TimedOut => Self::Timeout,
            other => Self::Io(other),
        }
    }
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Timeout => f.write_str("deadline expired"),
            Self::Offline => f.write_str("daemon unavailable"),
            Self::Identity => f.write_str("unverified endpoint"),
            Self::Busy => f.write_str("endpoint busy"),
            Self::Protocol(why) => why.fmt(f),
            Self::Io(kind) => kind.fmt(f),
        }
    }
}

impl core::error::Error for Fault {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Protocol(why) => Some(why),
            _ => None,
        }
    }
}

/// The request's possible effect determines whether a fresh attempt is safe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeliveryError {
    /// The kernel cannot have applied this request.
    NotTaken(Fault),
    /// A complete request might have reached the kernel. Reconcile it
    /// or retry only with the original idempotency identity.
    Unanswered(Fault),
}

impl fmt::Display for DeliveryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotTaken(why) => write!(f, "request not taken: {why}"),
            Self::Unanswered(why) => write!(f, "outcome unknown: {why}"),
        }
    }
}

impl core::error::Error for DeliveryError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::NotTaken(why) | Self::Unanswered(why) => Some(why),
        }
    }
}

/// A synchronous, deadline-bound connection. The transport must bound reply
/// bytes and discard or drain a desynchronized session before reuse.
///
/// Report `NotTaken` only with positive evidence that the kernel could not
/// apply the frame. Never retry a write in the transport.
pub trait Transport {
    /// Exchange one frame. The reply excludes transport delimiters.
    ///
    /// # Errors
    ///
    /// Report the possible effect of this request on failure.
    fn ask(&mut self, request: Frame<'_>, until: Instant) -> Result<Vec<u8>, DeliveryError>;

    /// Pull one bounded event. A single-frame transport can use the same
    /// exchange as `ask`. Each pull applies backpressure and may be the last.
    ///
    /// # Errors
    ///
    /// Report the possible effect of this pull on failure.
    fn watch(&mut self, request: Frame<'_>, until: Instant) -> Result<Vec<u8>, DeliveryError> {
        self.ask(request, until)
    }
}

/// An application owns the schema behind its registered capability.
pub trait Extension {
    /// Input to the operation.
    type Request: ?Sized;
    /// Checked result of the operation.
    type Response;

    /// Registered extension contract for this request (wire verb, required
    /// capabilities, and legal effect).
    fn slot(input: &Self::Request) -> wire::Extension;

    /// Construct a bounded payload without caller, proofs, or routing.
    ///
    /// # Errors
    ///
    /// Return a protocol error if the request is invalid.
    fn encode(input: &Self::Request) -> Result<Payload, ProtocolError>;

    /// Validate application fields before treating a reply as success.
    ///
    /// # Errors
    ///
    /// Return a protocol error for a mismatched or malformed response.
    fn decode(input: &Self::Request, body: ReplyBody) -> Result<Self::Response, ProtocolError>;
}

/// A prepared extension call binding its original input to its encoded
/// [`Envelope`], so retries preserve exact wire bytes and cannot decode a
/// reply against an unrelated input.
pub struct PreparedExtension<'a, E: Extension + ?Sized> {
    input: &'a E::Request,
    envelope: Envelope,
}

impl<E: Extension + ?Sized> PreparedExtension<'_, E> {
    /// The canonical envelope bound to this extension call.
    #[must_use]
    pub const fn envelope(&self) -> &Envelope {
        &self.envelope
    }
}

impl<E: Extension + ?Sized> fmt::Debug for PreparedExtension<'_, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PreparedExtension")
            .field("envelope", &self.envelope)
            .finish_non_exhaustive()
    }
}

/// Local validation, delivery and peer replies have different retry semantics.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// The request was rejected before transport.
    Invalid(ProtocolError),
    /// The operation could not be confirmed.
    Delivery(DeliveryError),
    /// A peer supplied a structured refusal. In particular `open` may
    /// describe a write that committed despite a secondary failure.
    Refused(Refusal),
}

impl From<ProtocolError> for Error {
    fn from(why: ProtocolError) -> Self {
        Self::Invalid(why)
    }
}

impl From<DeliveryError> for Error {
    fn from(why: DeliveryError) -> Self {
        Self::Delivery(why)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid(why) => why.fmt(f),
            Self::Delivery(why) => why.fmt(f),
            Self::Refused(_) => f.write_str("the peer refused the request"),
        }
    }
}

impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Invalid(why) => Some(why),
            Self::Delivery(why) => Some(why),
            Self::Refused(_) => None,
        }
    }
}

fn malformed(why: ProtocolError) -> Error {
    DeliveryError::Unanswered(Fault::Protocol(why)).into()
}

fn exchange_prepared(
    transport: &mut impl Transport,
    envelope: &Envelope,
    frame: Frame<'_>,
    until: Instant,
) -> Result<Reply, Error> {
    let response = match envelope.verb().effect() {
        Effect::Read | Effect::Write => transport.ask(frame, until)?,
        Effect::Stream => transport.watch(frame, until)?,
    };
    if Instant::now() >= until {
        return Err(DeliveryError::Unanswered(Fault::Timeout).into());
    }
    match Reply::decode(envelope, &response).map_err(malformed)? {
        Reply::Refused(failure) => Err(Error::Refused(failure)),
        reply => Ok(reply),
    }
}

fn exchange(
    transport: &mut impl Transport,
    envelope: &Envelope,
    until: Instant,
) -> Result<Reply, Error> {
    let bytes = envelope.encode();
    let frame = Frame::new(&bytes)?;
    if Instant::now() >= until {
        return Err(DeliveryError::NotTaken(Fault::Timeout).into());
    }
    exchange_prepared(transport, envelope, frame, until)
}

/// A negotiated transport for one reader or writer. No implicit retries,
/// background work or shared connection pool.
pub struct Client<T> {
    caller: Principal,
    capabilities: Capabilities,
    transport: T,
}

impl<T> fmt::Debug for Client<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Client")
            .field("capabilities", &self.capabilities.as_slice().len())
            .finish_non_exhaustive()
    }
}

impl<T> Client<T> {
    /// Reader or writer bound to this client.
    #[must_use]
    pub const fn caller(&self) -> &Principal {
        &self.caller
    }

    /// Discovery snapshot. Each request still names its required features.
    #[must_use]
    pub const fn capabilities(&self) -> &Capabilities {
        &self.capabilities
    }

    /// Borrow the underlying transport without ending the session.
    #[must_use]
    pub const fn transport(&self) -> &T {
        &self.transport
    }

    /// Return ownership of the connection.
    #[must_use]
    pub fn into_transport(self) -> T {
        self.transport
    }
}

impl<T: Transport> Client<T> {
    /// Discover the peer's capabilities using this exact connection.
    ///
    /// # Errors
    ///
    /// Rejects unavailable or incompatible peers. No fallback to v1.
    pub fn connect(mut transport: T, caller: Principal, until: Instant) -> Result<Self, Error> {
        let hello = Query::Capabilities.prepare(caller.clone())?;
        let Reply::Capabilities(capabilities) = exchange(&mut transport, &hello, until)? else {
            return Err(malformed(ProtocolError::Answer));
        };
        Ok(Self {
            caller,
            capabilities,
            transport,
        })
    }

    /// Submit an original or retried envelope for this principal.
    ///
    /// # Errors
    ///
    /// Rejects unsupported capabilities, another caller and malformed
    /// core payloads before delivery. Distinguishes delivery from refusal.
    pub fn submit(&mut self, envelope: &Envelope, until: Instant) -> Result<Reply, Error> {
        self.submit_at(envelope, until, Instant::now)
    }

    fn submit_at(
        &mut self,
        envelope: &Envelope,
        until: Instant,
        now: impl FnOnce() -> Instant,
    ) -> Result<Reply, Error> {
        if envelope.caller() != &self.caller {
            return Err(ProtocolError::Principal.into());
        }
        self.capabilities.supports(envelope)?;
        match envelope.verb() {
            Verb::Extension(_) => {}
            verb if verb.effect() == Effect::Write => {
                Write::decode(envelope)?;
            }
            _ => {
                Query::decode(envelope)?;
            }
        }
        // Encode and perform the final pre-handoff deadline check before
        // invalidating cached capabilities so a pre-handoff timeout never
        // discards a usable capability snapshot.
        let bytes = envelope.encode();
        let frame = Frame::new(&bytes)?;
        if now() >= until {
            return Err(DeliveryError::NotTaken(Fault::Timeout).into());
        }
        // Once rediscovery enters transport handoff, a failed or narrower
        // response must not leave an old capability grant usable on a replaced session.
        if matches!(envelope.verb(), Verb::Capabilities) {
            self.capabilities = Capabilities::default();
        }
        let reply = exchange_prepared(&mut self.transport, envelope, frame, until)?;
        if let Reply::Capabilities(advertised) = &reply {
            self.capabilities = advertised.clone();
        }
        Ok(reply)
    }

    /// Read one page or pull one event for a stream selection.
    ///
    /// # Errors
    ///
    /// As for [`Self::submit`], including unsupported capabilities.
    pub fn query(&mut self, query: &Query, until: Instant) -> Result<Reply, Error> {
        self.submit(&query.prepare(self.caller.clone())?, until)
    }

    /// Submit one publication or read receipt while letting the caller retain
    /// ownership of its retry identity across uncertain outcomes.
    ///
    /// # Errors
    ///
    /// As for [`Self::submit`]. A lost response never triggers a retry.
    pub fn write(&mut self, write: &Write, id: &Retry, until: Instant) -> Result<Reply, Error> {
        self.submit(&write.prepare(self.caller.clone(), id.clone())?, until)
    }

    /// Prepare a typed extension call binding `input` to its encoded envelope
    /// so the caller can retain and retry it verbatim via [`Self::submit_ext`]
    /// across uncertain delivery outcomes without risking input/envelope skew.
    ///
    /// # Errors
    ///
    /// Rejects invalid extension payloads, incompatible retry identities, or
    /// oversized envelopes before transport handoff.
    pub fn prepare_ext<'a, E: Extension>(
        &self,
        input: &'a E::Request,
        identity: Option<&Retry>,
    ) -> Result<PreparedExtension<'a, E>, ProtocolError> {
        let operation = Verb::Extension(E::slot(input));
        let envelope = Envelope::new(
            self.caller.clone(),
            operation,
            identity.cloned(),
            E::encode(input)?,
        )?;
        Ok(PreparedExtension { input, envelope })
    }

    /// Submit a previously prepared typed extension call (from
    /// [`Self::prepare_ext`]) and decode the response against its bound input.
    ///
    /// # Errors
    ///
    /// Rejects unsupported capabilities, delivery faults, refusals, or replies
    /// inconsistent with the bound input.
    pub fn submit_ext<E: Extension>(
        &mut self,
        prepared: &PreparedExtension<'_, E>,
        until: Instant,
    ) -> Result<E::Response, Error> {
        let Reply::Data(body) = self.submit(&prepared.envelope, until)? else {
            return Err(malformed(ProtocolError::Answer));
        };
        E::decode(prepared.input, body).map_err(malformed)
    }

    /// Execute a typed application operation while letting the caller retain
    /// ownership of any retry identity. Stream slots pull one event.
    ///
    /// # Errors
    ///
    /// Application encoding failures precede delivery. Application decoding
    /// failures leave the outcome unanswered; for retryable or non-deterministic
    /// extension encoders, prefer [`Self::prepare_ext`] with [`Self::submit_ext`].
    pub fn ext<E: Extension>(
        &mut self,
        input: &E::Request,
        identity: Option<&Retry>,
        until: Instant,
    ) -> Result<E::Response, Error> {
        let prepared = self.prepare_ext::<E>(input, identity)?;
        self.submit_ext(&prepared, until)
    }
}
