use crate::metis::VersionVector;
use proptest::prelude::*;

fn vector(counters: &[u64]) -> VersionVector {
    let mut vector = VersionVector::new();
    for (station, &counter) in counters.iter().enumerate() {
        vector.observe(u32::try_from(station).unwrap(), counter);
    }
    vector
}

proptest! {
    #[test]
    fn first_excess_matches_independent_array_bounds(
        observed in any::<[u64; 8]>(),
        bounds in any::<[u64; 8]>(),
    ) {
        let lower = vector(&observed);
        let upper = vector(&bounds);
        let expected = (0..8).find(|&station| observed[station] > bounds[station])
            .map(|station| (u32::try_from(station).unwrap(), observed[station], bounds[station] + 1));
        let actual = lower.first_excess(&upper).map(|excess| {
            (excess.station(), excess.observed(), excess.first_above_bound())
        });
        prop_assert_eq!(actual, expected);
        prop_assert_eq!(actual.is_none(), lower.is_at_most(&upper));
    }
}

#[test]
fn first_excess_keeps_the_ceiling_and_ascending_station_order() {
    let mut observed = VersionVector::new();
    observed.observe(u32::MAX, u64::MAX);
    observed.observe(0, u64::MAX);
    let mut upper = VersionVector::new();
    upper.observe(0, u64::MAX - 1);
    let first = observed.first_excess(&upper).unwrap();
    assert_eq!(
        (first.station(), first.observed(), first.first_above_bound()),
        (0, u64::MAX, u64::MAX)
    );
    upper.observe(0, u64::MAX);
    let next = observed.first_excess(&upper).unwrap();
    assert_eq!(
        (next.station(), next.observed(), next.first_above_bound()),
        (u32::MAX, u64::MAX, 1)
    );
    upper.observe(u32::MAX, u64::MAX);
    assert!(observed.first_excess(&upper).is_none());
}
