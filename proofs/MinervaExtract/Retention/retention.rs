//! Proof-local retained diagnostics for one invocation-scoped opportunity.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Offers {
    Absent,
    Single { seeded: bool },
    Multiple { seeded: bool },
}

/// One complete opportunity effect at a fresh execution boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Unchanged,
    Offered,
    Lost,
}

impl Effect {
    /// Consumption does not record a loss.
    pub fn between(was_available: bool, is_available: bool, consumed: bool) -> Self {
        match (was_available, is_available, consumed) {
            (false, true, _) => Self::Offered,
            (true, false, false) => Self::Lost,
            _ => Self::Unchanged,
        }
    }
}

/// Capped distinct offers, seed provenance, and whether any loss occurred.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    offers: Offers,
    lost: bool,
}

impl Diagnostic {
    /// Seed offers enter only at initialization.
    pub fn initial(available: bool) -> Self {
        Self {
            offers: if available {
                Offers::Single { seeded: true }
            } else {
                Offers::Absent
            },
            lost: false,
        }
    }

    /// Call once per fresh boundary; replay deduplication belongs to the producer.
    pub fn observe(self, effect: Effect) -> Self {
        match effect {
            Effect::Unchanged => self,
            Effect::Offered => Self {
                offers: match self.offers {
                    Offers::Absent => Offers::Single { seeded: false },
                    Offers::Single { seeded } | Offers::Multiple { seeded } => {
                        Offers::Multiple { seeded }
                    }
                },
                lost: self.lost,
            },
            Effect::Lost => Self { lost: true, ..self },
        }
    }
}

#[cfg(test)]
#[path = "retention_tests.rs"]
mod tests;
