//! A façade over finite indexing geometry and the affine execution boundary.
//!
//! Every item here is re-exported unchanged. `affectus` owns [`SimplexMap`],
//! [`CubeMap`], and the nerve [`CubeSimplex`] that compares them. `affectio`
//! owns [`Computation`] and the sealed [`Substitution`] that admits only
//! `CubeMap`. Diagonals copy Boolean coordinates, never computations or
//! resource handles.
//!
//! Evaluation is at Boolean vertices only. This is not a fibrant cubical
//! universe, path transport, or Kan composition.

#![no_std]

pub use affectio::{Computation, Substitution};
pub use affectus::{
    Coordinate, CubeError, CubeMap, CubeSimplex, CubeSimplexError, SimplexError, SimplexMap,
};
