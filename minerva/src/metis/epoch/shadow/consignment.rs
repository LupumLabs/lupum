extern crate alloc;

use alloc::boxed::Box;

use crate::metis::dot::RawDot;
use crate::metis::{Cut, DotSet, Dotted, RefoundMap, VersionVector};

use super::super::{Consigned, SealedEpoch};
use super::{EpochConsignment, EpochConsignmentError, EpochShadow};

impl EpochShadow {
    /// Bequeaths the next generation's base pair and certification witness.
    ///
    /// Success consumes the shadow. A refusal returns it because a foreign
    /// witness or missing delivery is curable only through the retained
    /// judgment state. The carried contexts and protocol record must cover
    /// exactly the sealed join.
    ///
    /// # Errors
    ///
    /// Returns the boxed shadow with [`EpochConsignmentError`] when the seal is
    /// foreign, coverage is incomplete or excessive, or the final reading is
    /// not foldable.
    ///
    /// # Panics
    ///
    /// Only if a spelled identity lacks a context image under the same frozen
    /// map that spelled it.
    pub fn consign(
        self,
        sealed: &SealedEpoch,
    ) -> Result<(EpochConsignment, Consigned), (Box<Self>, EpochConsignmentError)> {
        let CoveredShadow {
            shadow,
            context,
            sealed,
        } = self.cover(sealed)?;
        let store = match shadow.recension.consign_store(&shadow.map) {
            Ok(store) => store,
            Err(unfoldable) => {
                let dot = unfoldable.dot;
                return Err((Box::new(shadow), EpochConsignmentError::Unfoldable { dot }));
            }
        };
        let context = Self::translate_context(&context, &shadow.map);
        let text = Dotted::try_new(store, context.clone())
            .expect("every spelled identity rides the same frozen map as its context image");
        Ok((
            EpochConsignment::new(text, Dotted::from_context(context), shadow.map, sealed),
            Consigned::accepted(sealed.clone()),
        ))
    }

    fn cover(
        self,
        sealed: &SealedEpoch,
    ) -> Result<CoveredShadow<'_>, (Box<Self>, EpochConsignmentError)> {
        if sealed.declaration() != self.epoch {
            let refusal = EpochConsignmentError::ForeignSeal {
                sealed: sealed.declaration(),
                shadow: self.epoch,
            };
            return Err((Box::new(self), refusal));
        }
        let join = sealed.sealed_join();
        let mut protocol = DotSet::new();
        for &dot in &sealed.protocol {
            let _ = protocol.insert(dot);
        }
        let context = self
            .text
            .context()
            .merge(self.moves.context())
            .merge(&protocol);
        if let Some(excess) = join.first_excess(&context.floor()) {
            let dot = RawDot::new(excess.station(), excess.first_above_bound());
            return Err((Box::new(self), EpochConsignmentError::Incomplete { dot }));
        }

        // Protocol dots are canonicalized against the join at seal creation.
        // The shadow contexts alone can exceed it, and their high waters prove
        // that without enumerating historical dots.
        let high_water = self
            .text
            .context()
            .high_water()
            .merge(&self.moves.context().high_water());
        if let Some(excess) = high_water.first_excess(join) {
            let dot = RawDot::new(excess.station(), excess.observed());
            return Err((Box::new(self), EpochConsignmentError::BeyondSeal { dot }));
        }
        Ok(CoveredShadow {
            shadow: self,
            context,
            sealed,
        })
    }

    /// Translates context structurally without scanning swept historical dots.
    fn translate_context(context: &DotSet, map: &RefoundMap) -> DotSet {
        let mut prefix = VersionVector::new();
        let floor = context.floor();
        for (station, contextual) in &floor {
            let window = contextual.saturating_sub(map.ceiling_of(station));
            let total = map.live_of(station) + window;
            if total > 0 {
                prefix.observe(station, total);
            }
        }
        let mut translated = DotSet::from_witnessed(&Cut::from_witnessed(prefix));
        for dot in context.exceptions() {
            if let Some(image) = map.translate(dot) {
                let _ = translated.insert(image);
            }
        }
        translated
    }
}

// The owned shadow and context stay bound to the seal that admitted them.
struct CoveredShadow<'seal> {
    shadow: EpochShadow,
    context: DotSet,
    sealed: &'seal SealedEpoch,
}

#[allow(dead_code)]
fn epoch_consignment_coverage_extraction_root(
    shadow: EpochShadow,
    sealed: &SealedEpoch,
) -> Result<CoveredShadow<'_>, (Box<EpochShadow>, EpochConsignmentError)> {
    shadow.cover(sealed)
}
