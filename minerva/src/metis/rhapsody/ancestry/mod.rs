//! Rooted exact ancestry over the effective identity plane.
//!
//! The coordinate owns one stable node per woven dot and one synthetic root.
//! Dot lookup follows the identity plane's station/page/slot factoring, so no
//! per-dot key map accompanies the arena. Unplaced dots keep their reserved
//! nodes detached until the effective topology repairs them.

mod address;
mod coordinate;
mod error;
#[cfg(any(test, feature = "instrumentation"))]
mod profile;

pub(super) use coordinate::Coordinate;
pub use error::{AncestryQueryError, AncestryRelation, CoordinateError};
pub(super) use error::{QueryError, Relation};
#[cfg(feature = "instrumentation")]
pub use profile::AncestryProfile;
