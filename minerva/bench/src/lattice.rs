//! Deterministic lattice fixtures for set and version-vector benchmarks.

use minerva::metis::{DotSet, VersionVector};

use super::d;

/// A [`DotSet`] over `stations` stations, each holding `per` dots with
/// interleaved gaps so exceptions exist (a fold that is not the all-in-order
/// trivial case). `variant` shifts the interleave so two such sets differ.
///
/// Determinism: a tiny inline xorshift64 with a const seed decides which dots to
/// skip, so the shape is fixed across runs yet not a plain contiguous prefix.
#[must_use]
pub fn interleaved_dotset(stations: u32, per: u64, variant: u64) -> DotSet {
    // A fixed pseudo-random skip pattern, byte-identical every run.
    const SEED: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut state = SEED ^ variant.wrapping_mul(SEED);
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut set = DotSet::new();
    for station in 1..=stations {
        for dot in 1..=per {
            // Leave holes above the folded prefix so the fixture has exceptions.
            if next() % 8 != 0 {
                let _ = set.insert(d(station, dot));
            }
        }
    }
    set
}

/// Two interleaved [`DotSet`]s over `stations` x `per` with distinct interleave
/// variants, for the merge and intersect benches (built once, cloned per iter).
#[must_use]
pub fn dotset_pair(stations: u32, per: u64) -> (DotSet, DotSet) {
    (
        interleaved_dotset(stations, per, 0),
        interleaved_dotset(stations, per, 1),
    )
}

/// One station's document of `len` dots with the dot at `hole` deleted.
#[must_use]
pub fn punctured_dotset(len: u64, hole: u64) -> DotSet {
    let mut set = DotSet::new();
    for counter in (1..=len).filter(|&counter| counter != hole) {
        let _ = set.insert(d(1, counter));
    }
    set
}

/// A [`VersionVector`] over `stations` stations whose counts cross between the
/// two variants, so neither vector dominates the other and `difference` is
/// non-trivial in both directions.
#[must_use]
pub fn version_vector(stations: u32, variant: u64) -> VersionVector {
    let mut vv = VersionVector::new();
    for station in 1..=stations {
        let base = u64::from(station).wrapping_mul(3) + 1;
        let ahead = (u64::from(station) % 2) == (variant % 2);
        let count = if ahead { base + 8 } else { base };
        vv.observe(station, count);
    }
    vv
}

/// Two incomparable version vectors over `stations`, for the difference bench.
#[must_use]
pub fn vv_pair(stations: u32) -> (VersionVector, VersionVector) {
    let (a, b) = (version_vector(stations, 0), version_vector(stations, 1));
    assert!(
        a.difference(&b).iter().next().is_some(),
        "fixture: a owes b"
    );
    assert!(
        b.difference(&a).iter().next().is_some(),
        "fixture: b owes a"
    );
    (a, b)
}
