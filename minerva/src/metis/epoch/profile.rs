//! Epoch lifecycle protocol profiles.

/// The immutable trust profile selected for one lifecycle machine.
///
/// The carrier negotiates this value from stable configuration. It is not a
/// per-message choice: allowing a declaration to select the crash-only path
/// would make omitting a recorded eviction a downgrade.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EpochProfile {
    /// Crash-only peers. Departure substitution comes from the caller's
    /// stability tracker, as in the original lifecycle contract.
    CrashOnly,
    /// Byzantine-aware recorded membership. Departures require a completed
    /// machine-held round and ride the declaration and seal.
    Recorded,
}
