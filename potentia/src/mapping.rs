use crate::{Arrow, MapError, Nerve, Path, PathMap, Quiv, Vertex, WordSubstitution};
use core::ptr;

/// A checked quiver map, sending object slots to objects and generators to
/// generators while preserving incidence. It need not be injective.
///
/// This extends to free paths by word substitution, preserving identities and
/// admitted compositions. It is a concrete mapping into another free category;
/// it is not a linear representation or a general category-valued functor API.
/// Use [`PathMap`] to send generators to composite paths or identities.
pub struct QuivMap<'q, T, U, const V: usize, const A: usize, const W: usize, const B: usize> {
    source: &'q Quiv<T, V, A>,
    target: &'q Quiv<U, W, B>,
    vertices: [usize; V],
    arrows: [usize; A],
}
impl<'q, T, U, const V: usize, const A: usize, const W: usize, const B: usize>
    QuivMap<'q, T, U, V, A, W, B>
{
    /// Validate images and the two source/target incidence squares.
    /// Labels carry no extra preservation policy.
    pub fn new(
        source: &'q Quiv<T, V, A>,
        target: &'q Quiv<U, W, B>,
        vertices: [usize; V],
        arrows: [usize; A],
    ) -> Result<Self, MapError> {
        for (vertex, &image) in vertices.iter().enumerate() {
            if image >= W {
                return Err(MapError::VertexImageOutOfBounds { vertex, image });
            }
        }
        for (arrow, &image) in arrows.iter().enumerate() {
            let mapped = target
                .incidences()
                .get(image)
                .ok_or(MapError::ArrowImageOutOfBounds { arrow, image })?;
            let original = source.incidences()[arrow];
            if vertices[original.source()] != mapped.source()
                || vertices[original.target()] != mapped.target()
            {
                return Err(MapError::Incidence { arrow });
            }
        }
        Ok(Self {
            source,
            target,
            vertices,
            arrows,
        })
    }
    /// Exact source carrier.
    pub const fn source(&self) -> &'q Quiv<T, V, A> {
        self.source
    }
    /// Exact target carrier.
    pub const fn target(&self) -> &'q Quiv<U, W, B> {
        self.target
    }
    /// Checked object images.
    pub const fn vertex_images(&self) -> &[usize; V] {
        &self.vertices
    }
    /// Checked generating-arrow images.
    pub const fn arrow_images(&self) -> &[usize; A] {
        &self.arrows
    }
    /// Include this map as singleton generator words with the same carriers.
    pub fn to_path_map(&self) -> PathMap<'q, T, U, V, A, W, B, 1> {
        let substitution = WordSubstitution::new(self.arrows.map(|arrow| [arrow]), [1; A])
            .expect("singleton images fit");
        PathMap::new(self.source, self.target, self.vertices, substitution)
            .expect("checked quiver map preserves singleton incidence")
    }
    /// Map a source-bound object, refusing another carrier instance.
    pub fn map_vertex(&self, vertex: Vertex<'_, T, V, A>) -> Result<Vertex<'q, U, W, B>, MapError> {
        if !ptr::eq(self.source, vertex.quiv()) {
            return Err(MapError::WrongQuiv);
        }
        Ok(Vertex {
            quiv: self.target,
            index: self.vertices[vertex.index()],
        })
    }
    /// Map a source-bound generator, refusing another carrier instance.
    pub fn map_arrow(&self, arrow: Arrow<'_, T, V, A>) -> Result<Arrow<'q, U, W, B>, MapError> {
        if !ptr::eq(self.source, arrow.quiv()) {
            return Err(MapError::WrongQuiv);
        }
        Ok(Arrow {
            quiv: self.target,
            index: self.arrows[arrow.index()],
        })
    }
    /// Extend to paths by replacing every generator once. Length and capacity
    /// are preserved; incidence validation makes the result composable.
    pub fn map_path<const CAP: usize>(
        &self,
        path: &Path<'_, T, V, A, CAP>,
    ) -> Result<Path<'q, U, W, B, CAP>, MapError> {
        if !ptr::eq(self.source, path.quiv()) {
            return Err(MapError::WrongQuiv);
        }
        let mut word = [0; CAP];
        for (position, &arrow) in path.arrow_indices().iter().enumerate() {
            word[position] = self.arrows[arrow];
        }
        // Checked incidence and equal word length discharge Path::new's refusals.
        Ok(self
            .target
            .path(self.vertices[path.source().index()], &word[..path.len()])
            .expect("checked quiver map preserves paths"))
    }
    /// Apply the path extension to a nerve spine. This commutes with simplex
    /// reindexing and preserves its total generator budget.
    pub fn map_nerve<const POINTS: usize, const CAP: usize>(
        &self,
        nerve: &Nerve<'_, T, V, A, POINTS, CAP>,
    ) -> Result<Nerve<'q, U, W, B, POINTS, CAP>, MapError> {
        Ok(Nerve {
            path: self.map_path(&nerve.path)?,
            cuts: nerve.cuts,
        })
    }
    /// Forward composition through the exact intermediate carrier.
    pub fn then<X, const Z: usize, const C: usize>(
        &self,
        next: &QuivMap<'q, U, X, W, B, Z, C>,
    ) -> Result<QuivMap<'q, T, X, V, A, Z, C>, MapError> {
        if !ptr::eq(self.target, next.source) {
            return Err(MapError::WrongQuiv);
        }
        Ok(QuivMap {
            source: self.source,
            target: next.target,
            vertices: self.vertices.map(|index| next.vertices[index]),
            arrows: self.arrows.map(|index| next.arrows[index]),
        })
    }
}
impl<'q, T, const V: usize, const A: usize> QuivMap<'q, T, T, V, A, V, A> {
    /// The identity map on the exact carrier.
    pub fn identity(quiv: &'q Quiv<T, V, A>) -> Self {
        Self {
            source: quiv,
            target: quiv,
            vertices: core::array::from_fn(|index| index),
            arrows: core::array::from_fn(|index| index),
        }
    }
}
