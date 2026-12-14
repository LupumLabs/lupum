//! Finite indexing geometry: the simplex category Δ, the Cartesian cube
//! category □, and the nerve that compares them.
//!
//! [`SimplexMap`] counts **vertices**, so `SimplexMap<2, 3>` maps `[1]` to
//! `[2]`. [`CubeMap`] is a substitution `I^S → I^T` with one endpoint or
//! source axis per target axis. [`CubeSimplex`] is a simplex of the nerve
//! `N({0 < 1}^D)`: simplex maps select its vertices contravariantly and cube
//! maps act on each vertex covariantly. These are indexing maps with no
//! effectful payloads and no allocation. `then` composes forward everywhere.
//!
//! ```
//! use affectus::SimplexMap;
//! let face = SimplexMap::<2, 3>::coface(1).unwrap();
//! assert_eq!(face.images(), &[0, 2]);
//! let collapse = SimplexMap::<3, 2>::codegeneracy(0).unwrap();
//! assert_eq!(face.then(collapse), SimplexMap::identity().unwrap());
//! ```

#![no_std]

mod cube;
mod nerve;
mod simplex;

pub use cube::{Coordinate, CubeError, CubeMap};
pub use nerve::{CubeSimplex, CubeSimplexError};
pub use simplex::{SimplexError, SimplexMap};
