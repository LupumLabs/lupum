use super::VersionVector;

/// One observed coordinate strictly exceeds its supplied bound.
pub struct Excess {
    station: u32,
    observed: u64,
    bound: u64,
}

impl Excess {
    pub(crate) const fn station(&self) -> u32 {
        self.station
    }

    pub(crate) const fn observed(&self) -> u64 {
        self.observed
    }

    /// Strict excess guarantees a representable, nonzero successor.
    pub(crate) const fn first_above_bound(&self) -> u64 {
        self.bound + 1
    }
}

impl VersionVector {
    /// The first excessive coordinate in ascending station order.
    pub(crate) fn first_excess(&self, upper: &Self) -> Option<Excess> {
        for (&station, &observed) in &self.counters {
            let bound = upper.get(station);
            if observed > bound {
                return Some(Excess {
                    station,
                    observed,
                    bound,
                });
            }
        }
        None
    }
}

#[allow(dead_code)]
pub(super) fn version_vector_excess_extraction_root(
    vector: &VersionVector,
    upper: &VersionVector,
) -> Option<(u32, u64, u64)> {
    vector.first_excess(upper).map(|excess| {
        (
            excess.station(),
            excess.observed(),
            excess.first_above_bound(),
        )
    })
}
