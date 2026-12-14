//! Structural composition of refoundation maps.
//!
//! One [`RefoundMap`] answers one boundary. A replica that returns after
//! two boundaries holds identities the newest map cannot read: its domain
//! is the wrong generation. The exact bridge is composition, and the
//! family is closed under it: the composite of two lawful maps is again
//! a map of the same three-part shape, with a closed form on the ceiling
//! and the live count. Closure is the load-bearing fact: a composite
//! rides the frozen `REFOUND_MAP_WIRE_V1` frame, so multi-boundary
//! chains need no second wire version. These are authority-neutral facts:
//! neither numerical abutment nor a successful composition establishes that
//! two maps belong to one document, aggregate, schema, or epoch lineage.
//!
//! The kernel theorems live in `proofs/MinervaOrder/MinervaOrder/`
//! `RefoundLineage.lean`: resolution through the composite equals
//! resolution through the chain at every counter (`comp_translate`),
//! lawfulness survives (`comp_lawful`), composition is associative
//! (`comp_assoc`), and an unmapped input at any boundary stays unmapped
//! (`resolve_append`). The suite in `tests/refound_lineage.rs` pins the
//! shipped arithmetic against the same laws.
//! The proofs use unbounded natural counters; the shipped `u64` composite
//! refuses with [`RefoundStructuralComposeError::CeilingOverflow`] when the closed
//! form does not fit its representation.
//!
//! Retention stays caller policy (PRD 0024): the crate
//! still consumes each map at its boundary and keeps none. A caller that
//! wants a lineage folds consignment maps together and holds one
//! composite, whose cost is one map, not one map per boundary.

extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use core::num::NonZeroU64;

use super::{RefoundMap, affine};
use crate::metis::VersionVector;
use crate::metis::dot::Dot;

/// One dot's passage through a boundary map: the typed reading of
/// [`RefoundMap::translate`], with the three branches named.
///
/// `Unmapped` is deliberately provenance-neutral. A counter at or below
/// the ceiling may be a swept order tombstone or a sparse identity absent
/// from the fold's input. The map carries no evidence that distinguishes
/// those histories, so it promises only that no image exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Crossing {
    /// Live at the cut: the compacted image, in walk order.
    Survivor(Dot),
    /// Born above the ceiling: the affine image. Window-born chains
    /// survive verbatim (order- and consecutiveness-preserving).
    WindowBorn(Dot),
    /// No image in the new generation; no removal provenance is implied.
    Unmapped,
}

impl Crossing {
    /// The image, if the dot crossed. `translate` is this read with the
    /// two success branches merged.
    #[must_use]
    pub const fn image(self) -> Option<Dot> {
        match self {
            Self::Survivor(dot) | Self::WindowBorn(dot) => Some(dot),
            Self::Unmapped => None,
        }
    }
}

/// Structural composition refusal for two refoundation maps.
///
/// These errors establish only numerical incompatibility or representation
/// overflow. Success establishes no shared lineage or authority.
#[non_exhaustive]
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum RefoundStructuralComposeError {
    /// A station's survivors outrun the later map's ceiling: the later
    /// map cannot structurally cover the earlier map's output.
    #[error(
        "refound maps do not abut at station {station}: {live} earlier survivors exceed later ceiling {ceiling}"
    )]
    UncoveredSurvivors {
        /// The station whose survivors are uncovered.
        station: u32,
        /// The earlier map's live count there.
        live: u64,
        /// The later map's ceiling there.
        ceiling: u64,
    },
    /// A composite ceiling does not fit in `u64`. This can occur in a
    /// minted lineage after an old generation reaches `u64::MAX`, compacts,
    /// and the new generation adds another identity. Refused rather than
    /// wrapped.
    #[error("refound-map composition ceiling overflows at station {station}")]
    CeilingOverflow {
        /// The station whose composite ceiling overflowed.
        station: u32,
    },
}

impl RefoundMap {
    /// Classifies one old-epoch dot's passage: the branches of
    /// [`translate`](Self::translate), kept apart.
    #[must_use]
    pub fn crossing(&self, dot: Dot) -> Crossing {
        if let Some(&new) = self.compacted.get(&dot) {
            return Crossing::Survivor(new);
        }
        let ceiling = self.ceilings.get(dot.station());
        if dot.counter() > ceiling {
            let live = self.live.get(&dot.station()).copied().unwrap_or(0);
            // The affine image is at least one under the sealed bounds
            // (the Kani harness beside `translate` proves it); the read
            // stays total rather than asserting it (ruling R-91).
            return NonZeroU64::new(affine(live, ceiling, dot.counter()))
                .map_or(Crossing::Unmapped, |counter| {
                    Crossing::WindowBorn(Dot::new(dot.station(), counter))
                });
        }
        Crossing::Unmapped
    }

    /// Structurally composes this map with `next`: for every old dot,
    /// `self.compose_structural(next)?.translate(dot)` equals
    /// `self.translate(dot).and_then(|mid| next.translate(mid))`.
    ///
    /// The closed form, per station: the composite ceiling is
    /// `c1 + (c2 - l1)` (the earlier ceiling plus the part of the later
    /// window the survivors did not fill), the composite live count is
    /// the later one, and the compacted map is the chained resolution.
    /// The composite is again canonical-form lawful, so it encodes in
    /// the same frozen `REFOUND_MAP_WIRE_V1` frame; composition is
    /// associative, so a lineage of any depth folds to one map, in
    /// either association, with byte-identical result. Proofs:
    /// `comp_translate`, `comp_lawful`, `comp_assoc` in
    /// `RefoundLineage.lean`.
    ///
    /// An unmapped input in either map stays unmapped in the composite.
    /// No removal provenance is inferred from that refusal.
    ///
    /// This operation checks structural abutment only. It does not prove a
    /// shared deployment, document, aggregate, schema, epoch, checkpoint, or
    /// authorization. Authority-sensitive callers must verify that context
    /// outside this raw map algebra.
    ///
    /// # Complexity and resources
    ///
    /// For `P` station rows and `S` survivor entries across both admitted
    /// maps, composition takes `O((P + S) log(P + S))` time. Additional
    /// allocation is `O(P + S)`: one station union, one reverse survivor map,
    /// and the returned map. It performs no I/O, retry, or background work.
    ///
    /// # Errors
    ///
    /// [`RefoundStructuralComposeError::UncoveredSurvivors`] if some station's
    /// survivors exceed the later ceiling, and
    /// [`RefoundStructuralComposeError::CeilingOverflow`] if a composite ceiling
    /// exceeds `u64`. Never panics.
    pub fn compose_structural(&self, next: &Self) -> Result<Self, RefoundStructuralComposeError> {
        // Abutment: the later cut covers the earlier survivors.
        for (&station, &live) in &self.live {
            let ceiling = next.ceiling_of(station);
            if live > ceiling {
                return Err(RefoundStructuralComposeError::UncoveredSurvivors {
                    station,
                    live,
                    ceiling,
                });
            }
        }

        // The composite ceilings, over both maps' station rows. A
        // station absent from a map reads as the identity there
        // (ceiling zero, live zero), so the union is exact; `observe`
        // drops a zero composite ceiling, which is the same identity.
        let stations: BTreeSet<u32> = self
            .ceilings
            .iter()
            .map(|(station, _)| station)
            .chain(next.ceilings.iter().map(|(station, _)| station))
            .collect();
        let mut ceilings = VersionVector::new();
        for &station in &stations {
            let window = next.ceiling_of(station) - self.live_of(station);
            let ceiling = self
                .ceiling_of(station)
                .checked_add(window)
                .ok_or(RefoundStructuralComposeError::CeilingOverflow { station })?;
            ceilings.observe(station, ceiling);
        }

        // The composite compacted map: every final survivor's image is
        // compacted in `next` (a survivor or window-born dot of the
        // earlier map always lands at or below the later ceiling), so
        // one pass over `next`'s entries, pulled back through the
        // earlier map's two branches, is complete.
        let reverse: BTreeMap<Dot, Dot> = self
            .compacted
            .iter()
            .map(|(&old, &mid)| (mid, old))
            .collect();
        let mut compacted = BTreeMap::new();
        for (&mid, &new) in &next.compacted {
            let station = mid.station();
            let live = self.live_of(station);
            let old = if mid.counter() <= live {
                match reverse.get(&mid) {
                    Some(&old) => old,
                    // Unreachable for a lawful earlier map (its images
                    // are exactly `1..=live`); the fold stays total.
                    None => continue,
                }
            } else {
                let counter = self
                    .ceiling_of(station)
                    .checked_add(mid.counter() - live)
                    .ok_or(RefoundStructuralComposeError::CeilingOverflow { station })?;
                // `mid > live` makes the pre-image positive; the read
                // stays total rather than asserting it (ruling R-91).
                let Some(counter) = NonZeroU64::new(counter) else {
                    continue;
                };
                Dot::new(station, counter)
            };
            // Distinct finals have distinct pre-images (the composite is
            // injective, `comp_lawful`), so no key is written twice.
            let _ = compacted.insert(old, new);
        }

        Ok(Self {
            compacted,
            ceilings,
            live: next.live.clone(),
        })
    }
}
