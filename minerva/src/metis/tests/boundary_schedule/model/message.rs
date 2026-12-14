//! In-flight boundary protocol messages.

use crate::metis::VersionVector;

#[derive(Clone, Debug)]
pub(super) enum Payload {
    Advertisement(VersionVector),
    Declaration(VersionVector),
}

/// A generation-stamped message with its emitter's monotone sequence.
#[derive(Clone, Debug)]
pub(super) struct Message {
    pub(super) generation: u64,
    pub(super) counter: u64,
    /// Generation-independent emission order used by the fence oracle.
    pub(super) position: usize,
    pub(super) payload: Payload,
}
