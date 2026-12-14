use core::fmt;

use crate::{CubeMap, SimplexMap};

/// A refused simplex in the nerve of the Boolean cube poset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CubeSimplexError {
    /// A simplex must have at least one vertex.
    Empty,
    /// Some coordinate changes from true back to false along the chain.
    NotMonotone,
}

impl fmt::Display for CubeSimplexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Empty => "cube simplex must have at least one vertex",
            Self::NotMonotone => "cube simplex must be a componentwise monotone chain",
        })
    }
}

impl core::error::Error for CubeSimplexError {}

/// A chain of `VERTICES` Boolean vertices in a `DIMENSIONS`-cube.
///
/// This is a `(VERTICES - 1)`-simplex of `N({0 < 1}^DIMENSIONS)`. Repeated
/// vertices are allowed and encode degeneracy. This concrete nerve supplies a
/// comparison of the two geometries; it is not a cubical/simplicial equivalence.
/// [`Self::reindex`] is contravariant in [`SimplexMap`]; [`Self::map_cube`] is
/// covariant in [`CubeMap`]. The nerve is a functor `□ × Δᵒᵖ → Set`, not a
/// presheaf on `□ × Δ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubeSimplex<const VERTICES: usize, const DIMENSIONS: usize> {
    vertices: [[bool; DIMENSIONS]; VERTICES],
}

impl<const VERTICES: usize, const DIMENSIONS: usize> CubeSimplex<VERTICES, DIMENSIONS> {
    /// Check nonemptiness and componentwise monotonicity of adjacent vertices.
    pub fn new(vertices: [[bool; DIMENSIONS]; VERTICES]) -> Result<Self, CubeSimplexError> {
        if VERTICES == 0 {
            return Err(CubeSimplexError::Empty);
        }
        if vertices.windows(2).any(|pair| {
            pair[0]
                .iter()
                .zip(pair[1])
                .any(|(&before, after)| before && !after)
        }) {
            return Err(CubeSimplexError::NotMonotone);
        }
        Ok(Self { vertices })
    }

    /// Read the ordered geometric vertices.
    pub const fn vertices(&self) -> &[[bool; DIMENSIONS]; VERTICES] {
        &self.vertices
    }

    /// Contravariant simplex action: select vertices along `map`.
    pub fn reindex<const SOURCE: usize>(
        &self,
        map: SimplexMap<SOURCE, VERTICES>,
    ) -> CubeSimplex<SOURCE, DIMENSIONS> {
        CubeSimplex {
            vertices: map.images().map(|index| self.vertices[index]),
        }
    }

    /// Apply a cube substitution to every geometric vertex.
    ///
    /// Constants and projections preserve order, so the result is a chain.
    /// This commutes with [`Self::reindex`] without touching effectful values.
    pub fn map_cube<const TARGET: usize>(
        &self,
        map: CubeMap<DIMENSIONS, TARGET>,
    ) -> CubeSimplex<VERTICES, TARGET> {
        CubeSimplex {
            vertices: self.vertices.map(|vertex| map.apply(vertex)),
        }
    }
}
