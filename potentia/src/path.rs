use core::{fmt, ptr};

use crate::{Arrow, Incidence, PathError, Quiv, Vertex};

/// A checked finite arrow word in the free category of one borrowed quiver.
///
/// Equality retains the carrier, starting object, and generator word; capacity
/// is not semantic data. There is no reachability search or quotient. `CAP`
/// limits stored generators, not identities or the mathematical free category.
pub struct Path<'q, T, const V: usize, const A: usize, const CAP: usize> {
    pub(crate) quiv: &'q Quiv<T, V, A>,
    source: usize,
    target: usize,
    word: [usize; CAP],
    length: usize,
}
impl<'q, T, const V: usize, const A: usize, const CAP: usize> Path<'q, T, V, A, CAP> {
    pub(crate) fn new(
        quiv: &'q Quiv<T, V, A>,
        source: usize,
        word: &[usize],
    ) -> Result<Self, PathError> {
        if source >= V {
            return Err(PathError::VertexOutOfBounds {
                vertex: source,
                vertices: V,
            });
        }
        Self::check_capacity(word.len())?;
        let (indices, target) = Self::admit_word(quiv.incidences(), source, word)?;
        Ok(Self {
            quiv,
            source,
            target,
            word: indices,
            length: word.len(),
        })
    }

    // Construct the borrowed path only after its owned word has been admitted.
    // The caller has checked the source and storage capacity.
    fn admit_word(
        incidences: &[Incidence; A],
        source: usize,
        word: &[usize],
    ) -> Result<([usize; CAP], usize), PathError> {
        let mut indices = [0; CAP];
        let mut target = source;
        for (position, &index) in word.iter().enumerate() {
            let incidence = incidences.get(index).ok_or(PathError::ArrowOutOfBounds {
                position,
                arrow: index,
                arrows: A,
            })?;
            if incidence.source() != target {
                return Err(PathError::Disconnected {
                    position,
                    expected: target,
                    actual: incidence.source(),
                });
            }
            indices[position] = index;
            target = incidence.target();
        }
        Ok((indices, target))
    }
    pub(crate) fn empty(quiv: &'q Quiv<T, V, A>, source: usize) -> Self {
        Self {
            quiv,
            source,
            target: source,
            word: [0; CAP],
            length: 0,
        }
    }
    fn check_capacity(needed: usize) -> Result<(), PathError> {
        if needed > CAP {
            Err(PathError::Capacity {
                needed,
                capacity: CAP,
            })
        } else {
            Ok(())
        }
    }
    /// The exact borrowed carrier.
    pub const fn quiv(&self) -> &'q Quiv<T, V, A> {
        self.quiv
    }
    /// Checked starting object.
    pub const fn source(&self) -> Vertex<'q, T, V, A> {
        Vertex {
            quiv: self.quiv,
            index: self.source,
        }
    }
    /// Checked final object.
    pub const fn target(&self) -> Vertex<'q, T, V, A> {
        Vertex {
            quiv: self.quiv,
            index: self.target,
        }
    }
    /// Number of generating arrows.
    pub const fn len(&self) -> usize {
        self.length
    }
    /// Whether this is an identity path.
    pub const fn is_empty(&self) -> bool {
        self.length == 0
    }
    /// Forward generator slots. Only the admitted prefix is exposed.
    pub fn arrow_indices(&self) -> &[usize] {
        &self.word[..self.length]
    }
    /// Traverse the admitted generators as exact-carrier witnesses.
    /// An identity yields no generators; parallel arrows retain their slots.
    pub fn arrows(
        &self,
    ) -> impl ExactSizeIterator<Item = Arrow<'q, T, V, A>> + DoubleEndedIterator + '_ {
        self.arrow_indices().iter().map(|&index| Arrow {
            quiv: self.quiv,
            index,
        })
    }
    /// Concatenate forward, using this path's capacity: `next ∘ self`.
    /// Both operands must borrow the same carrier and meet at an object slot.
    pub fn then(&self, next: &Self) -> Result<Self, PathError> {
        self.then_with_capacity::<CAP>(next)
    }
    /// Concatenate into an explicitly selected output capacity.
    /// Refusal leaves both operands intact and never truncates the result.
    pub fn then_with_capacity<const OUTPUT: usize>(
        &self,
        next: &Self,
    ) -> Result<Path<'q, T, V, A, OUTPUT>, PathError> {
        if !ptr::eq(self.quiv, next.quiv) {
            return Err(PathError::WrongQuiv);
        }
        if self.target != next.source {
            return Err(PathError::NotComposable {
                target: self.target,
                source: next.source,
            });
        }
        let length = self
            .length
            .checked_add(next.length)
            .ok_or(PathError::LengthOverflow)?;
        Path::<T, V, A, OUTPUT>::check_capacity(length)?;
        let mut result = Path::empty(self.quiv, self.source);
        result.word[..self.length].copy_from_slice(self.arrow_indices());
        result.word[self.length..length].copy_from_slice(next.arrow_indices());
        result.target = next.target;
        result.length = length;
        Ok(result)
    }
    /// Change storage capacity while preserving exactly the same path.
    pub fn with_capacity<const OUTPUT: usize>(
        &self,
    ) -> Result<Path<'q, T, V, A, OUTPUT>, PathError> {
        Path::<T, V, A, OUTPUT>::check_capacity(self.length)?;
        let mut result = Path::empty(self.quiv, self.source);
        result.word[..self.length].copy_from_slice(self.arrow_indices());
        result.target = self.target;
        result.length = self.length;
        Ok(result)
    }
    /// Select generator positions `start..end`, retaining this capacity.
    /// An empty interval gives the identity at that exact position.
    pub fn subpath(&self, start: usize, end: usize) -> Result<Self, PathError> {
        if start > end || end > self.length {
            return Err(PathError::InvalidRange {
                start,
                end,
                length: self.length,
            });
        }
        Ok(self.segment(start, end))
    }
    pub(crate) fn vertex_at(&self, position: usize) -> Vertex<'q, T, V, A> {
        let index = if position == self.length {
            self.target
        } else {
            self.quiv.incidences()[self.word[position]].source()
        };
        Vertex {
            quiv: self.quiv,
            index,
        }
    }
    // Callers have checked 0 <= start <= end <= length.
    pub(crate) fn segment(&self, start: usize, end: usize) -> Self {
        let mut result = Self::empty(self.quiv, self.vertex_at(start).index);
        result.length = end - start;
        result.word[..result.length].copy_from_slice(&self.word[start..end]);
        result.target = self.vertex_at(end).index;
        result
    }
}
impl<T, const V: usize, const A: usize, const CAP: usize> Copy for Path<'_, T, V, A, CAP> {}
impl<T, const V: usize, const A: usize, const CAP: usize> Clone for Path<'_, T, V, A, CAP> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T, const V: usize, const A: usize, const CAP: usize, const OTHER: usize>
    PartialEq<Path<'_, T, V, A, OTHER>> for Path<'_, T, V, A, CAP>
{
    fn eq(&self, other: &Path<'_, T, V, A, OTHER>) -> bool {
        ptr::eq(self.quiv, other.quiv)
            && self.source == other.source
            && self.arrow_indices() == other.arrow_indices()
    }
}
impl<T, const V: usize, const A: usize, const CAP: usize> Eq for Path<'_, T, V, A, CAP> {}
impl<T, const V: usize, const A: usize, const CAP: usize> fmt::Debug for Path<'_, T, V, A, CAP> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Path")
            .field("source", &self.source)
            .field("target", &self.target)
            .field("word", &self.arrow_indices())
            .finish_non_exhaustive()
    }
}
