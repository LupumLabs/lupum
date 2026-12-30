//! The same with numbers for the sources, for decisions of a host inside of one process.
//!
//! Take these where a [`SourceRegistry`](super::SourceRegistry) gives out the numbers and speed counts: up to 128
//! sources are one integer, so a [`Spoor`] is copied and compared without touching the heap. A number means nothing
//! outside of its registry. So whatever leaves the process, and every other module of this crate, takes a
//! [`Lineage`](super::Lineage), which has names.
//!
//! Invariants:
//! - A [`Spoor`] only rises, by [`Spoor::join`]. To lower one is a decision of the host, and nothing here does it.
//! - A [`Trail`] is raised and never set or cloned. Whoever owns it can lend a [`Raiser`], which can do no more than
//!   read it and raise it.
//! - A [`Clearance`] admits exactly what is at or below its [`ceiling`](Clearance::ceiling). So it admits the join of
//!   two exactly if it admits both.
//!
//! A registry translates at the edge:
//!
//! ```
//! use wolves::lineage::compact::{Spoor, Trail};
//! use wolves::lineage::{Integrity, SourceName, SourceRegistry};
//! use wolves::policy::DataClassification;
//!
//! let names = |names: &[&str]| names.iter().map(SourceName::new).collect::<Result<Vec<_>, _>>();
//! let sender = SourceRegistry::new(names(&["mail", "web"])?)?;
//! let mut receiver = SourceRegistry::new(names(&["calendar", "drive", "web"])?)?;
//!
//! // The sender has read its mail and the web, and says so by name.
//! let sources = sender.select(["mail", "web"])?;
//! let sent = sender.describe(Spoor::new(DataClassification::Internal, Integrity::Untrusted, sources));
//!
//! // The receiver has other numbers for them, and learns the name that is new to it.
//! receiver.learn(sent.sources().names().unwrap_or_default());
//! let mut trail = Trail::new(Spoor::PRISTINE);
//! trail.raise(receiver.resolve(&sent));
//! assert_eq!(trail.current().sources(), receiver.select(["mail", "web"])?);
//! // So it can pass on what the sender said.
//! assert_eq!(receiver.describe(trail.current()), sent);
//! # Ok::<(), wolves::lineage::LineageError>(())
//! ```

#[doc(inline)]
pub use crate::spoor::{
    Clearance, FlowDenial, FlowViolation, MAX_SOURCES, Raiser, Rise, SourceId, SourceSet, Spoor,
    Trail,
};
