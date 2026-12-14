use core::{fmt, ptr};

use crate::{Endpoint, Path, PathError, QuivError};

/// Proposed source and target object slots, validated by [`Quiv::new`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Incidence {
    source: usize,
    target: usize,
}
impl Incidence {
    /// Describe a generator's endpoints without yet claiming membership.
    pub const fn new(source: usize, target: usize) -> Self {
        Self { source, target }
    }
    /// Proposed source slot.
    pub const fn source(self) -> usize {
        self.source
    }
    /// Proposed target slot.
    pub const fn target(self) -> usize {
        self.target
    }
}

/// An immutable finite quiver with distinct object and arrow slots.
///
/// Parallel arrows and loops are allowed. Labels need not be unique, `Clone`,
/// or `Copy`; equal labels do not identify object slots. Counts and storage are
/// fixed at construction. There is no implied identity, composition, relation,
/// linear structure, or coercion on generating arrows.
#[derive(Debug)]
pub struct Quiv<T, const V: usize, const A: usize> {
    vertices: [T; V],
    arrows: [Incidence; A],
    // Keep even a discrete unit-labelled carrier nonzero-sized. Borrowed
    // witnesses use instance addresses, not structural equality, as identity.
    _identity: u8,
}
impl<T, const V: usize, const A: usize> Quiv<T, V, A> {
    /// Own labels and generators after checking every endpoint.
    /// Empty quivers are valid; they can have no generators or paths.
    pub fn new(vertices: [T; V], arrows: [Incidence; A]) -> Result<Self, QuivError> {
        for (arrow, incidence) in arrows.iter().enumerate() {
            Self::validate_endpoint(arrow, Endpoint::Source, incidence.source)?;
            Self::validate_endpoint(arrow, Endpoint::Target, incidence.target)?;
        }
        Ok(Self {
            vertices,
            arrows,
            _identity: 0,
        })
    }

    fn validate_endpoint(arrow: usize, endpoint: Endpoint, vertex: usize) -> Result<(), QuivError> {
        if vertex >= V {
            return Err(QuivError {
                arrow,
                endpoint,
                vertex,
                vertices: V,
            });
        }
        Ok(())
    }
    /// Object labels in slot order.
    pub const fn labels(&self) -> &[T; V] {
        &self.vertices
    }
    /// Generators in slot order; duplicate incidence retains distinct slots.
    pub const fn incidences(&self) -> &[Incidence; A] {
        &self.arrows
    }
    /// Admit a source-bound object view.
    pub fn vertex(&self, index: usize) -> Option<Vertex<'_, T, V, A>> {
        (index < V).then_some(Vertex { quiv: self, index })
    }
    /// Admit a source-bound generating arrow view.
    pub fn arrow(&self, index: usize) -> Option<Arrow<'_, T, V, A>> {
        (index < A).then_some(Arrow { quiv: self, index })
    }
    /// Admit an entire forward arrow word with a starting object.
    /// An empty word is that object's identity in the free category.
    pub fn path<const CAP: usize>(
        &self,
        source: usize,
        word: &[usize],
    ) -> Result<Path<'_, T, V, A, CAP>, PathError> {
        Path::new(self, source, word)
    }
}

/// A checked object slot borrowing its exact quiver instance.
pub struct Vertex<'q, T, const V: usize, const A: usize> {
    pub(crate) quiv: &'q Quiv<T, V, A>,
    pub(crate) index: usize,
}
impl<'q, T, const V: usize, const A: usize> Vertex<'q, T, V, A> {
    /// The exact borrowed carrier.
    pub const fn quiv(self) -> &'q Quiv<T, V, A> {
        self.quiv
    }
    /// This object's slot, distinct from its label.
    pub const fn index(self) -> usize {
        self.index
    }
    /// Borrow the object's annotation.
    pub fn label(self) -> &'q T {
        &self.quiv.vertices[self.index]
    }
    /// The empty free path at this object, requiring no generator capacity.
    pub fn identity<const CAP: usize>(self) -> Path<'q, T, V, A, CAP> {
        Path::empty(self.quiv, self.index)
    }
}
impl<T, const V: usize, const A: usize> Copy for Vertex<'_, T, V, A> {}
impl<T, const V: usize, const A: usize> Clone for Vertex<'_, T, V, A> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T, const V: usize, const A: usize> PartialEq for Vertex<'_, T, V, A> {
    fn eq(&self, other: &Self) -> bool {
        ptr::eq(self.quiv, other.quiv) && self.index == other.index
    }
}
impl<T, const V: usize, const A: usize> Eq for Vertex<'_, T, V, A> {}
impl<T, const V: usize, const A: usize> fmt::Debug for Vertex<'_, T, V, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vertex")
            .field("index", &self.index)
            .finish_non_exhaustive()
    }
}

/// A checked generator slot borrowing its exact quiver instance.
pub struct Arrow<'q, T, const V: usize, const A: usize> {
    pub(crate) quiv: &'q Quiv<T, V, A>,
    pub(crate) index: usize,
}
impl<'q, T, const V: usize, const A: usize> Arrow<'q, T, V, A> {
    /// The exact borrowed carrier.
    pub const fn quiv(self) -> &'q Quiv<T, V, A> {
        self.quiv
    }
    /// This generator's slot, distinct even for parallel arrows.
    pub const fn index(self) -> usize {
        self.index
    }
    /// The checked source object.
    pub fn source(self) -> Vertex<'q, T, V, A> {
        Vertex {
            quiv: self.quiv,
            index: self.quiv.arrows[self.index].source,
        }
    }
    /// The checked target object.
    pub fn target(self) -> Vertex<'q, T, V, A> {
        Vertex {
            quiv: self.quiv,
            index: self.quiv.arrows[self.index].target,
        }
    }
    /// Include this generator as a length-one free path.
    pub fn path<const CAP: usize>(self) -> Result<Path<'q, T, V, A, CAP>, PathError> {
        Path::new(self.quiv, self.source().index, &[self.index])
    }
}
impl<T, const V: usize, const A: usize> Copy for Arrow<'_, T, V, A> {}
impl<T, const V: usize, const A: usize> Clone for Arrow<'_, T, V, A> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T, const V: usize, const A: usize> PartialEq for Arrow<'_, T, V, A> {
    fn eq(&self, other: &Self) -> bool {
        ptr::eq(self.quiv, other.quiv) && self.index == other.index
    }
}
impl<T, const V: usize, const A: usize> Eq for Arrow<'_, T, V, A> {}
impl<T, const V: usize, const A: usize> fmt::Debug for Arrow<'_, T, V, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Arrow")
            .field("index", &self.index)
            .finish_non_exhaustive()
    }
}
