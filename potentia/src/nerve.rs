use crate::{NerveError, Path, Vertex};
use affectus::SimplexMap;
use core::fmt;

// Aeneas retains foreign bodies reached from local roots. This forwarding root
// selects the production constructor without adding a runtime API.
#[cfg(potentia_direct_extraction)]
fn admit_simplex<const SOURCE: usize, const TARGET: usize>(
    images: [usize; SOURCE],
) -> Result<SimplexMap<SOURCE, TARGET>, affectus::SimplexError> {
    SimplexMap::new(images)
}

/// A `(POINTS - 1)`-simplex of the free-path nerve with total length <= `CAP`.
///
/// Cuts subdivide one path into category morphisms, each of which may contain
/// multiple generators or be an identity. The shared total budget is stable
/// under faces and degeneracies, so [`Self::reindex`] is total. This simplicial
/// subset need not satisfy Segal composition: individually admitted paths can
/// have a composite exceeding the budget.
pub struct Nerve<'q, T, const V: usize, const A: usize, const POINTS: usize, const CAP: usize> {
    pub(crate) path: Path<'q, T, V, A, CAP>,
    pub(crate) cuts: [usize; POINTS],
}
impl<'q, T, const V: usize, const A: usize, const POINTS: usize, const CAP: usize>
    Nerve<'q, T, V, A, POINTS, CAP>
{
    /// Admit a nonempty, monotone subdivision covering the entire path.
    /// Repeated cuts insert identity morphisms; equal object labels alone do not.
    pub fn new(
        aggregate: Path<'q, T, V, A, CAP>,
        cuts: [usize; POINTS],
    ) -> Result<Self, NerveError> {
        Self::validate_cuts(&cuts, aggregate.len())?;
        Ok(Self {
            path: aggregate,
            cuts,
        })
    }

    // Check the owned subdivision before constructing the borrowed nerve.
    fn validate_cuts(cuts: &[usize; POINTS], length: usize) -> Result<(), NerveError> {
        if POINTS == 0 {
            return Err(NerveError::Empty);
        }
        let mut position = 0;
        while position < POINTS {
            let cut = cuts[position];
            if cut > length {
                return Err(NerveError::CutOutOfBounds {
                    position,
                    cut,
                    length,
                });
            }
            if position > 0 && cuts[position - 1] > cut {
                return Err(NerveError::NotMonotone { position });
            }
            position += 1;
        }
        if cuts[0] != 0 || cuts[POINTS - 1] != length {
            return Err(NerveError::IncompleteSpine {
                first: cuts[0],
                last: cuts[POINTS - 1],
                length,
            });
        }
        Ok(())
    }
    /// Number of composable category morphisms, not generator count.
    pub const fn dimension(&self) -> usize {
        POINTS - 1
    }
    /// The aggregate generator word, including all legs.
    pub const fn path(&self) -> &Path<'q, T, V, A, CAP> {
        &self.path
    }
    /// Generator offsets delimiting the spine.
    pub const fn cuts(&self) -> &[usize; POINTS] {
        &self.cuts
    }
    /// An object at a spine vertex.
    pub fn vertex(&self, index: usize) -> Option<Vertex<'q, T, V, A>> {
        self.cuts.get(index).map(|&cut| self.path.vertex_at(cut))
    }
    /// A complete category morphism at a spine leg.
    pub fn morphism(&self, index: usize) -> Option<Path<'q, T, V, A, CAP>> {
        if index >= self.dimension() {
            return None;
        }
        Some(self.path.segment(self.cuts[index], self.cuts[index + 1]))
    }
    /// Whether a leg is an identity. A nonempty loop is not degenerate.
    pub fn is_degenerate(&self) -> bool {
        self.cuts.windows(2).any(|pair| pair[0] == pair[1])
    }
    /// Contravariant action by Affectus's vertex-counting simplex maps.
    /// Inner faces concatenate adjacent legs, outer faces drop legs, and
    /// degeneracies insert identities. Reindexing never increases total length.
    pub fn reindex<const SOURCE: usize>(
        &self,
        map: SimplexMap<SOURCE, POINTS>,
    ) -> Nerve<'q, T, V, A, SOURCE, CAP> {
        let begin = self.cuts[map.images()[0]];
        let end = self.cuts[map.images()[SOURCE - 1]];
        Nerve {
            path: self.path.segment(begin, end),
            cuts: Self::reindex_cuts(&self.cuts, map.images(), begin),
        }
    }

    fn reindex_cuts<const SOURCE: usize>(
        cuts: &[usize; POINTS],
        images: &[usize; SOURCE],
        begin: usize,
    ) -> [usize; SOURCE] {
        let mut selected = [0; SOURCE];
        let mut position = 0;
        while position < SOURCE {
            selected[position] = cuts[images[position]] - begin;
            position += 1;
        }
        selected
    }
}
impl<T, const V: usize, const A: usize, const POINTS: usize, const CAP: usize> Copy
    for Nerve<'_, T, V, A, POINTS, CAP>
{
}
impl<T, const V: usize, const A: usize, const POINTS: usize, const CAP: usize> Clone
    for Nerve<'_, T, V, A, POINTS, CAP>
{
    fn clone(&self) -> Self {
        *self
    }
}
impl<T, const V: usize, const A: usize, const POINTS: usize, const CAP: usize, const OTHER: usize>
    PartialEq<Nerve<'_, T, V, A, POINTS, OTHER>> for Nerve<'_, T, V, A, POINTS, CAP>
{
    fn eq(&self, other: &Nerve<'_, T, V, A, POINTS, OTHER>) -> bool {
        self.path == other.path && self.cuts == other.cuts
    }
}
impl<T, const V: usize, const A: usize, const POINTS: usize, const CAP: usize> Eq
    for Nerve<'_, T, V, A, POINTS, CAP>
{
}
impl<T, const V: usize, const A: usize, const POINTS: usize, const CAP: usize> fmt::Debug
    for Nerve<'_, T, V, A, POINTS, CAP>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Nerve")
            .field("path", &self.path)
            .field("cuts", &self.cuts)
            .finish()
    }
}
