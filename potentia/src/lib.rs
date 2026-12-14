//! Finite quivers, source-bound free paths, and their budgeted nerve.
//!
//! [`Quiv`] keeps parallel arrows and loops. Vertex labels annotate distinct
//! object slots; they do not supply type equality or coercions. Paths retain
//! exact arrow words and borrow their immutable carrier. Capacity limits are
//! operational admission: a finite quiver can have infinitely many paths.
//!
//! [`QuivMap`] checks generator maps; [`PathMap`] admits identities and composite
//! paths as generator images, backed by owned [`WordSubstitution`] data. [`Nerve`]
//! reuses Affectus's simplex indexing with a shared total generator budget.
//! These are foundations for directed semantics, not a directed type theory,
//! a quotient by relations, or a linear representation/path algebra.
//!
//! ```
//! use potentia::{Incidence, Quiv, Nerve};
//! use affectus::SimplexMap;
//! let q = Quiv::new(["Input", "Middle", "Output"], [
//!     Incidence::new(0, 1), Incidence::new(0, 1), Incidence::new(1, 2),
//! ])?;
//! let f = q.path::<4>(0, &[0])?;
//! let g = q.path::<4>(1, &[2])?;
//! let fg = f.then(&g)?;
//! assert_eq!(fg.arrow_indices(), &[0, 2]);
//! assert_ne!(fg, q.path::<4>(0, &[1, 2])?);
//! let spine = Nerve::new(fg, [0, 1, 2])?;
//! let inner_face = spine.reindex(SimplexMap::<2, 3>::coface(1)?);
//! assert_eq!(inner_face.morphism(0), Some(fg));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! A path cannot outlive its quiver:
//!
//! ```compile_fail
//! use potentia::Quiv;
//! let path = {
//!     let q = Quiv::new([()], []).unwrap();
//!     q.path::<0>(0, &[]).unwrap()
//! };
//! let _ = path.source();
//! ```

#![no_std]
#![cfg_attr(potentia_direct_extraction, feature(register_tool))]
#![cfg_attr(potentia_direct_extraction, register_tool(charon))]

mod error;
mod mapping;
mod nerve;
mod path;
mod path_mapping;
mod quiver;
mod word_substitution;

pub use error::{Endpoint, MapError, NerveError, PathError, QuivError};
pub use mapping::QuivMap;
pub use nerve::Nerve;
pub use path::Path;
pub use path_mapping::{PathMap, PathMapError};
pub use quiver::{Arrow, Incidence, Quiv, Vertex};
pub use word_substitution::{ExpandedWord, ImageError, WordSubstitution};
