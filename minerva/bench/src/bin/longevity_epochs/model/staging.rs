//! Bounded declaration-to-adoption stratum assembly.

use std::time::Instant;

use minerva::metis::{
    Adopted, Declaration, EpochPreparation, EpochPreparationFold, EpochPreparationMiss, RawDot,
};

use super::{Delta, Moves, Text};

/// A candidate preparation pinned to one declaration and log cursor.
pub(super) struct Staging {
    preparation: EpochPreparation,
    window: Vec<usize>,
    log_index: usize,
    background_millis: f64,
}

impl Staging {
    pub(super) fn begin(
        declaration: &Declaration,
        text: Text,
        moves: Moves,
        window: Vec<usize>,
        log_index: usize,
    ) -> Result<Self, EpochPreparationMiss> {
        Ok(Self {
            preparation: EpochPreparation::begin(declaration, text, moves)?,
            window,
            log_index,
            background_millis: 0.0,
        })
    }

    pub(super) fn is_for(&self, adopted: &Adopted) -> bool {
        self.preparation.address() == adopted.address() && self.preparation.cut() == adopted.cut()
    }

    /// Feeds at most `budget` entries and accounts only work performed.
    pub(super) fn advance(&mut self, log: &[(Vec<RawDot>, Delta)], budget: usize) {
        let started = Instant::now();
        let mut examined = 0usize;
        while self.log_index < log.len() && examined < budget {
            self.examine(log);
            examined += 1;
        }
        if examined > 0 {
            self.background_millis += started.elapsed().as_secs_f64() * 1e3;
        }
    }

    /// Drains the pinned input and returns the products adoption consumes.
    pub(super) fn into_prepared(
        mut self,
        log: &[(Vec<RawDot>, Delta)],
    ) -> (EpochPreparation, Vec<usize>, f64) {
        while self.log_index < log.len() {
            self.examine(log);
        }
        (self.preparation, self.window, self.background_millis)
    }

    fn examine(&mut self, log: &[(Vec<RawDot>, Delta)]) {
        let (dots, delta) = &log[self.log_index];
        let verdict = match delta {
            Delta::Text(delta) => self.preparation.absorb_text(dots, delta),
            Delta::Moves(delta) => self.preparation.absorb_moves(dots, delta),
        };
        if matches!(verdict, EpochPreparationFold::Window { .. }) {
            self.window.push(self.log_index);
        }
        self.log_index += 1;
    }
}
