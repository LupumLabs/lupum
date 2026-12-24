extern crate alloc;

use alloc::collections::BTreeMap;

use super::{DotSet, StationDots};

impl DotSet {
    /// Returns the restriction of this have-set to `roster`: the same dots on
    /// the stations the roster names, nothing anywhere else.
    ///
    /// The base-change read (PRD 0013), the have-set instance of
    /// [`VersionVector::restrict`](crate::metis::VersionVector::restrict).
    /// Restriction selects whole per-station fibers and never looks inside one,
    /// so it commutes *exactly* with every read and fold on the type: the
    /// restriction of a [`merge`](Self::merge) is the merge of the restrictions,
    /// the [`floor`](Self::floor) of the restriction is the restriction of the
    /// floor, likewise
    /// [`high_water`](Self::high_water), [`holes`](Self::holes) (the holes at
    /// roster stations, in the same order), and [`from_witnessed`](Self::from_witnessed)
    /// (embed then restrict equals restrict then embed). Contrast the floor
    /// under `merge`, which is only lax: that law crosses a station's interior,
    /// where union fills holes; base change never crosses one.
    ///
    /// Roster stations with no received dots contribute nothing, duplicates
    /// are harmless, and canonical form is preserved.
    #[must_use]
    pub fn restrict(&self, roster: impl IntoIterator<Item = u32>) -> Self {
        let mut stations = BTreeMap::new();
        for station in roster {
            self.copy_station_into(station, &mut stations);
        }
        Self { stations }
    }

    fn copy_station_into(&self, station: u32, target: &mut BTreeMap<u32, StationDots>) {
        if let Some(dots) = self.stations.get(&station) {
            let _ = target.insert(station, dots.clone());
        }
    }

    /// The union of two have-sets: the join of the have-set lattice.
    ///
    /// Commutative, associative, idempotent, total; a dot is in the union iff
    /// it is in either side. Models one replica learning everything another
    /// holds (an anti-entropy exchange of exact have-sets); see
    /// [`floor`](Self::floor) for why the union's floor can exceed the join of
    /// the floors.
    #[must_use]
    pub fn merge(&self, other: &Self) -> Self {
        let mut merged = self.clone();
        merged.merge_from(other);
        merged
    }

    /// The union in place: observationally identical to
    /// `*self = self.merge(other)`, touching only the stations `other` names
    /// (the [`clone_from`](Clone::clone_from) shape, S182).
    ///
    /// The knowledge-fold half of the in-place causal merge: the pair's
    /// context coordinate grows by exactly `other`'s runs, so a
    /// delta-sized fold costs the delta, not the document. Grow-only like
    /// [`merge`](Self::merge); `pub(crate)` because no consumer has asked for
    /// the in-place form (each half of a symmetry faces its license alone).
    pub(crate) fn merge_from(&mut self, other: &Self) {
        for (&station, slot) in &other.stations {
            match self.stations.entry(station) {
                alloc::collections::btree_map::Entry::Vacant(vacant) => {
                    let _ = vacant.insert(slot.clone());
                }
                alloc::collections::btree_map::Entry::Occupied(mut occupied) => {
                    occupied.get_mut().merge_from(slot);
                }
            }
        }
    }

    /// The intersection of two have-sets: the meet of the have-set lattice.
    ///
    /// Commutative, associative, idempotent, total; a dot is in the
    /// intersection iff it is in both sides. The audit read ("what did *both*
    /// replicas receive") and, since S96, the first leg of the causal store
    /// merge (a dot both stores carry survives it unconditionally).
    ///
    /// The bracketing reads obey the mirror image of the union's asymmetric
    /// pair, exactly as the adjoint ledger predicted before this method
    /// existed: the *floor* is exact on intersections
    /// (`a.intersect(&b).floor() == a.floor().meet(&b.floor())`, the interior
    /// is a meet homomorphism) while the *high water* is only lax
    /// (`a.intersect(&b).high_water() <= a.high_water().meet(&b.high_water())`,
    /// strictly below when the two sides' maxima at a station are different
    /// dots, so the intersection loses both). Canonical form is preserved: a
    /// station with no common dots is absent, and the compact form is
    /// re-absorbed.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Self {
        // The side with fewer rows leads, so a delta never walks a whole store.
        let (few, many) = if self.stations.len() <= other.stations.len() {
            (self, other)
        } else {
            (other, self)
        };
        let mut stations = BTreeMap::new();
        for (&station, slot) in &few.stations {
            let Some(peer) = many.stations.get(&station) else {
                continue;
            };
            let common = slot.intersect(peer);
            if !common.is_empty() {
                let _ = stations.insert(station, common);
            }
        }
        Self { stations }
    }

    /// The held dots `other` lacks, as a set.
    ///
    /// Exactly the dots [`difference`](Self::difference) enumerates, built by
    /// runs: `O(log)` per run on either side, whatever the runs hold.
    #[must_use]
    pub(crate) fn without(&self, other: &Self) -> Self {
        let mut stations = BTreeMap::new();
        for (&station, slot) in &self.stations {
            let rest = other
                .stations
                .get(&station)
                .map_or_else(|| slot.clone(), |peer| slot.without(peer));
            if !rest.is_empty() {
                let _ = stations.insert(station, rest);
            }
        }
        Self { stations }
    }

    /// Removes every dot `dropped` holds, one edit per run of `dropped`: the
    /// bulk form of [`remove`](Self::remove), under the same store-role charter.
    pub(crate) fn remove_all(&mut self, dropped: &Self) {
        for (&station, runs) in &dropped.stations {
            let Some(slot) = self.stations.get_mut(&station) else {
                continue;
            };
            for (first, last) in runs.runs() {
                slot.remove_span(first, last);
            }
            if slot.is_empty() {
                let _ = self.stations.remove(&station);
            }
        }
    }
}

// Owned extraction contacts for whole-set binary operations.
#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
pub(super) fn dot_set_restrict_step_extraction_root(
    source: &DotSet,
    mut restricted: DotSet,
    station: u32,
) -> DotSet {
    source.copy_station_into(station, &mut restricted.stations);
    restricted
}

#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
pub(super) fn dot_set_merge_extraction_root(left: DotSet, right: DotSet) -> DotSet {
    left.merge(&right)
}

#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
pub(super) fn dot_set_intersect_extraction_root(left: DotSet, right: DotSet) -> DotSet {
    left.intersect(&right)
}

// Owned contact: delegate to the shipped in-place operation.
#[allow(dead_code)]
#[allow(clippy::needless_pass_by_value)]
pub(super) fn dot_set_merge_from_extraction_root(mut left: DotSet, right: DotSet) -> DotSet {
    left.merge_from(&right);
    left
}
