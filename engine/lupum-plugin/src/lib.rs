//! In-process bindings for embedding lupum in IDEs and agent harnesses.
//!
//! Each adapter owns one explicitly authorized rollout. The surrounding
//! application supplies transport, authentication, cancellation and egress
//! checks. No operation registers itself or runs during discovery.
//!
//! [`Adapter::list_tools`] returns a tools/list result for a local harness.
//! [`Adapter::call`] accepts the original arguments object as JSON. A call
//! stays pending until the host finishes preparation and commits it.
//!
//! The `viewport` feature exposes accepted scenes through [`Adapter::session`].
//! Only the local host can stage renderer interactions.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod binding;

pub use binding::{BindError, Binding, Parameter, ParameterType};
pub use lupum;

use alloc::string::String;
use core::fmt;
use lupum::{CancelSignal, Operation, PendingSettlement, Rollout, RolloutError};
#[cfg(feature = "viewport")]
use lupum::{Revision, viewport::Action};
use serde::{Serialize, de::DeserializeOwned};

/// An exact external name bound to one host-approved operation.
pub struct Adapter<C: Operation> {
    session: Rollout<C>,
    binding: Binding,
    listing: String,
}

impl<C: Operation> Adapter<C> {
    /// Consume one approved session. Client requests can never supply a
    /// grant, choose a different operation or change the published schema.
    pub fn bind(session: Rollout<C>, binding: Binding) -> Result<Self, BindError> {
        if session.manifest().name() != binding.operation {
            return Err(BindError::Operation);
        }
        let listing = binding.listing()?;
        Ok(Self {
            session,
            binding,
            listing,
        })
    }

    /// Bounded discovery result for this binding, containing no session data.
    pub fn list_tools(&self) -> &str {
        &self.listing
    }

    /// Borrow the accepted view, receipt and effective limits through the session.
    pub fn session(&self) -> &Rollout<C> {
        &self.session
    }
}

impl<C> Adapter<C>
where
    C: Operation,
    C::Input: DeserializeOwned,
    C::Observation: Serialize,
    C::Refusal: Serialize,
{
    /// Stage a local tools/call request without reserializing its arguments.
    /// A wrong name cannot dispatch. Once resolved, malformed requests count
    /// against the same budget as calls from a native host.
    /// Use [`Self::call_checked`] for cancellation through publication.
    pub fn call(
        &mut self,
        name: &str,
        arguments: &str,
    ) -> Result<PendingSettlement<'_, C>, CallError<C::Error>> {
        self.call_checked(name, arguments, CancelSignal::NEVER)
    }

    /// Keep the host cancellation signal live through the final commit check.
    pub fn call_checked<'a>(
        &'a mut self,
        name: &str,
        arguments: &str,
        cancel: CancelSignal<'a>,
    ) -> Result<PendingSettlement<'a, C>, CallError<C::Error>> {
        if name != self.binding.name {
            return Err(CallError::UnknownTool);
        }
        self.session
            .prepare_checked(arguments, |json| self.binding.accepts(json), cancel)
            .map_err(CallError::Refused)
    }

    /// Stage a typed control against the current local display grant.
    #[cfg(feature = "viewport")]
    pub fn interact<'a>(
        &'a mut self,
        revision: &Revision,
        control: u8,
        action: Action,
        cancel: CancelSignal<'a>,
    ) -> Result<PendingSettlement<'a, C>, RolloutError<C::Error>> {
        self.session
            .interact_checked(revision, control, action, cancel)
    }
}

/// Environment errors remain typed locally. Domain decisions settle as
/// checked receipts, separate from dispatch failures.
#[derive(Debug, PartialEq, Eq)]
pub enum CallError<E> {
    /// No binding has this exact external name.
    UnknownTool,
    /// The bound rollout rejected the call.
    Refused(RolloutError<E>),
}

impl<E> fmt::Display for CallError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownTool => f.write_str("unknown tool"),
            Self::Refused(error) => error.fmt(f),
        }
    }
}

impl<E: fmt::Debug> core::error::Error for CallError<E> {}

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
