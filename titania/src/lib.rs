//! Deterministic RFC 8785 canonicalization and RFC 9162 history trees.
//!
//! [`jcs`] admits the ledger's integer-only JSON domain under explicit depth,
//! node, and output limits. Its opaque values own canonical UTF-8 and expose
//! bounded usage metadata. [`tree`] binds a Merkle root to its leaf count and
//! verifies bounded proofs between strict tree snapshots.
//!
//! Titania performs no I/O and owns no ledger policy. Minerva composes
//! entries, enforces sequence laws, and persists checkpoints.

pub mod jcs;
pub mod tree;
