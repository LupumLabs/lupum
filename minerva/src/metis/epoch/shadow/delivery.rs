use crate::metis::dot::Dot;
use crate::metis::{Dotted, Metatheses, Recension, RefoundMap, Rhapsody};

#[cfg(feature = "instrumentation")]
use super::EpochShadowProfile;
use super::{EpochAddress, EpochProjection, EpochShadow, SweptIdentity};

impl EpochShadow {
    /// Folds one old-addressed text delta and refreshes the exact projection.
    ///
    /// A delta may delete old content or birth content above the frozen cut.
    /// It may not introduce a novel identity below the frozen ceiling.
    ///
    /// # Errors
    ///
    /// Returns [`SweptIdentity`] for a novel live dot below the frozen ceiling.
    pub fn deliver_text(&mut self, delta: &Dotted<Rhapsody>) -> Result<(), SweptIdentity> {
        if let Some(dot) = Self::swept_text(&self.map, &self.text, delta) {
            return Err(SweptIdentity { dot });
        }
        self.text.merge_from(delta);
        self.refresh();
        Ok(())
    }

    /// Folds one old-addressed movement delta and refreshes the projection.
    ///
    /// # Errors
    ///
    /// Returns [`SweptIdentity`] for novel testimony at or below the cut.
    pub fn deliver_moves(&mut self, delta: &Dotted<Metatheses>) -> Result<(), SweptIdentity> {
        if let Some(dot) = Self::swept_moves(&self.map, &self.moves, delta) {
            return Err(SweptIdentity { dot });
        }
        self.moves.merge_from(delta);
        self.refresh();
        Ok(())
    }

    /// Folds text deltas with one maintenance refresh at the end.
    ///
    /// This is [`deliver_text`](Self::deliver_text) in order, stopped at the
    /// first refusal. Earlier deltas remain folded and successors do not enter.
    ///
    /// # Errors
    ///
    /// Returns [`SweptIdentity`] for the first novel live dot below the ceiling.
    pub fn deliver_text_batch<'a, I>(&mut self, deltas: I) -> Result<(), SweptIdentity>
    where
        I: IntoIterator<Item = &'a Dotted<Rhapsody>>,
    {
        let mut folded = false;
        for delta in deltas {
            if let Some(dot) = Self::swept_text(&self.map, &self.text, delta) {
                if folded {
                    self.refresh();
                }
                return Err(SweptIdentity { dot });
            }
            self.text.merge_from(delta);
            folded = true;
        }
        if folded {
            self.refresh();
        }
        Ok(())
    }

    /// Folds movement deltas with one maintenance refresh at the end.
    ///
    /// This is [`deliver_moves`](Self::deliver_moves) in order, stopped at
    /// the first refusal, under the text batch's partial-fold contract.
    ///
    /// # Errors
    ///
    /// Returns [`SweptIdentity`] for the first novel testimony below the cut.
    pub fn deliver_moves_batch<'a, I>(&mut self, deltas: I) -> Result<(), SweptIdentity>
    where
        I: IntoIterator<Item = &'a Dotted<Metatheses>>,
    {
        let mut folded = false;
        for delta in deltas {
            if let Some(dot) = Self::swept_moves(&self.map, &self.moves, delta) {
                if folded {
                    self.refresh();
                }
                return Err(SweptIdentity { dot });
            }
            self.moves.merge_from(delta);
            folded = true;
        }
        if folded {
            self.refresh();
        }
        Ok(())
    }

    fn swept_text(
        map: &RefoundMap,
        text: &Dotted<Rhapsody>,
        delta: &Dotted<Rhapsody>,
    ) -> Option<Dot> {
        delta
            .store()
            .woven()
            .dots()
            .find(|&dot| map.translate(dot).is_none() && !text.context().contains(dot))
    }

    fn swept_moves(
        map: &RefoundMap,
        moves: &Dotted<Metatheses>,
        delta: &Dotted<Metatheses>,
    ) -> Option<Dot> {
        delta
            .store()
            .iter()
            .map(|(dot, _)| dot)
            .find(|&dot| map.translate(dot).is_none() && !moves.context().contains(dot))
    }

    /// The new-identity reading, cached until the next old-addressed delivery.
    ///
    /// # Panics
    ///
    /// Only if a post-validation visible identity has no frozen-map image.
    #[must_use]
    pub fn projection(&mut self) -> &EpochProjection {
        if self.projection.is_none() {
            self.projection = Some(
                Self::project(self.epoch, &self.map, &self.recension)
                    .expect("validated window identities remain projectable"),
            );
        }
        self.projection.as_ref().expect("projection materialized")
    }

    /// The old-world decision surface, including refused and pending moves.
    #[must_use]
    pub const fn recension(&self) -> &Recension {
        &self.recension
    }

    /// Captures every variable-size shadow component structurally.
    #[cfg(feature = "instrumentation")]
    #[must_use]
    pub fn profile(&self) -> EpochShadowProfile {
        let (mapped_dots, mapped_ceiling_stations, mapped_live_stations) =
            self.map.structural_counts();
        EpochShadowProfile {
            text: self.text.store().profile(),
            text_context_stations: self.text.context().station_count(),
            text_context_exceptions: self.text.context().exceptions_len(),
            testimonies: self.moves.store().len(),
            movement_context_stations: self.moves.context().station_count(),
            movement_context_exceptions: self.moves.context().exceptions_len(),
            mapped_dots,
            mapped_ceiling_stations,
            mapped_live_stations,
            recension: self.recension.profile(),
            projected_dots: self
                .projection
                .as_ref()
                .map_or(0, |value| value.order().len()),
            projected_capacity: self
                .projection
                .as_ref()
                .map_or(0, EpochProjection::capacity),
        }
    }

    fn refresh(&mut self) {
        self.recension
            .collate(self.text.store(), self.moves.store());
        self.projection = None;
    }

    pub(super) fn project(
        epoch: EpochAddress,
        map: &RefoundMap,
        recension: &Recension,
    ) -> Result<EpochProjection, SweptIdentity> {
        let order = recension
            .order()
            .into_iter()
            .map(|dot| map.translate(dot).ok_or(SweptIdentity { dot }))
            .collect::<Result<_, _>>()?;
        Ok(EpochProjection::new(epoch, order))
    }
}
