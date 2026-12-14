//! Old-epoch judgment and its declaration-frozen projection.

extern crate alloc;

mod consignment;
mod delivery;
mod error;
mod model;

use crate::metis::{Adopted, Dotted, Metatheses, Recension, RefoundMap, Rhapsody};

use super::EpochAddress;

pub use error::{EpochConsignmentError, EpochStratumError, SweptIdentity};
#[cfg(feature = "instrumentation")]
pub use model::EpochShadowProfile;
pub use model::{EpochConsignment, EpochProjection, EpochTransition};

/// State proven structurally bounded at an adopted winner's declaration cut.
///
/// Construction consumes both old causal pairs. Every carried context,
/// woven text identity, and movement testimony must be at or below the cut;
/// above-cut state belongs to the window. The fold then verifies reachability
/// and movement support and freezes the one map all replicas derive from the
/// witnessed stratum.
///
/// Construction is *fused* (the S270 boundary-latency slice): the decision
/// surface is derived once and serves three consumers that each replayed
/// the pair for themselves before, the re-foundation fold (whose
/// [`pristine`](Self::pristine) output construction now retains instead of
/// discarding), the shadow's maintained recension, and the frozen
/// projection. Every product is a pure function of the consumed pairs, so
/// the fusion owes and keeps exact agreement with the separate
/// derivations.
#[derive(Debug)]
pub struct EpochStratum {
    epoch: EpochAddress,
    text: Dotted<Rhapsody>,
    moves: Dotted<Metatheses>,
    pristine: Rhapsody,
    map: RefoundMap,
    recension: Recension,
    projection: Option<EpochProjection>,
}

impl EpochStratum {
    /// Validates and consumes the adopted declaration's exact fold input.
    ///
    /// # Errors
    ///
    /// Returns [`EpochStratumError::Incomplete`] when the pair contexts do
    /// not jointly cover the declaration cut,
    /// [`EpochStratumError::BeyondCut`] when either pair carries an identity
    /// above it, and
    /// [`EpochStratumError::Unsealed`] when the fold finds unreachable text
    /// or a pending movement.
    ///
    /// # Panics
    ///
    /// Only if an internal invariant is broken: the frozen map and the
    /// projection derive from the one recension this constructor builds,
    /// so every projected identity has a map image by construction.
    pub fn new(
        adopted: &Adopted,
        text: Dotted<Rhapsody>,
        moves: Dotted<Metatheses>,
    ) -> Result<Self, EpochStratumError> {
        let cut = adopted.cut().as_vector();
        let coverage = text.context().merge(moves.context());
        if let Some(dot) = adopted.cut().to_have_set().difference(&coverage).next() {
            return Err(EpochStratumError::Incomplete { dot });
        }
        let beyond = text
            .context()
            .dots()
            .chain(text.store().woven().dots())
            .chain(moves.context().dots())
            .chain(moves.store().iter().map(|(dot, _)| dot))
            .find(|dot| dot.counter() > cut.get(dot.station()));
        if let Some(dot) = beyond {
            return Err(EpochStratumError::BeyondCut { dot });
        }

        let recension = text.store().recension(moves.store());
        let refounded = text
            .store()
            .refound_recension(&recension)
            .map_err(|error| EpochStratumError::Unsealed { dot: error.dot })?;
        let (pristine, mut map) = refounded.into_parts();
        map.bind_cut(adopted.cut());
        let projection = EpochShadow::project(adopted.address(), &map, &recension)
            .expect("the frozen map and the projection derive from one recension");
        Ok(Self {
            epoch: adopted.address(),
            text,
            moves,
            pristine,
            map,
            recension,
            projection: Some(projection),
        })
    }

    /// The pristine re-founded core: live content only, born coalesced,
    /// the next generation's native opening plane. Retained by the fused
    /// construction so an adopter does not run the re-foundation fold a
    /// second time for the store the stratum already derived. A borrow,
    /// for reads that precede the transition (the allocator basis is this
    /// store's own per-station high water);
    /// [`into_transition`](Self::into_transition) moves the store itself
    /// out. Exactly equal to [`Rhapsody::refound`]'s store over the same
    /// pairs (the fusion's agreement law).
    #[must_use]
    pub const fn pristine(&self) -> &Rhapsody {
        &self.pristine
    }

    /// Opens the epoch transition, consuming the stratum: the one
    /// validated fold input moves both of its products out exactly once,
    /// the pristine native plane and the old window's judgment shadow
    /// (S272, the consumer-requested ownership form of the S270 fusion).
    ///
    /// Ownership transfer makes the old pairs' one-window lifetime explicit.
    /// The pair return removes the S270 recipe's remaining hazard: no door
    /// discards the pristine core. The native plane therefore always reaches
    /// the transition site, and an adopter never clones or re-runs the
    /// re-foundation fold for a store the stratum already derived. What to
    /// retain is still the caller's decision at that site, as any Rust move
    /// is; what the type rules out is needing the native plane after a door
    /// already destroyed it.
    #[must_use]
    pub fn into_transition(self) -> EpochTransition {
        EpochTransition::new(
            self.pristine,
            EpochShadow {
                epoch: self.epoch,
                text: self.text,
                moves: self.moves,
                map: self.map,
                recension: self.recension,
                projection: self.projection,
            },
        )
    }
}

/// One open epoch's old-world judgment context.
///
/// The shadow owns both causal pairs so removal evidence and the movement
/// record cannot drift apart from the topology they judge. The map is frozen
/// at declaration. `Recension` is the maintained decision form; each fold is
/// checked at the input boundary before it mutates the carried pairs.
#[derive(Debug)]
pub struct EpochShadow {
    epoch: EpochAddress,
    text: Dotted<Rhapsody>,
    moves: Dotted<Metatheses>,
    map: RefoundMap,
    recension: Recension,
    projection: Option<EpochProjection>,
}
