extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use crate::metis::VersionVector;
use proptest::prelude::*;

/// Canonical form: every stored counter is positive and stations iterate in
/// strictly ascending order.
fn assert_canonical(vector: &VersionVector) -> Result<(), TestCaseError> {
    let mut previous = None;
    for (station, counter) in vector {
        prop_assert!(counter > 0);
        if let Some(previous) = previous {
            prop_assert!(previous < station);
        }
        previous = Some(station);
    }
    Ok(())
}

proptest! {
    /// Every finite history through the primitive constructor surface remains
    /// canonical, including zero observations and saturated increments.
    #[test]
    fn prop_constructor_kernel_preserves_canonical_form(
        operations in prop::collection::vec((any::<bool>(), any::<u32>(), any::<u64>()), 0..64),
    ) {
        let mut vector = VersionVector::new();

        for (increment, station, counter) in operations {
            if increment {
                prop_assert!(vector.increment(station) > 0);
            } else {
                vector.observe(station, counter);
            }

            let mut previous = None;
            for (station, counter) in &vector {
                prop_assert!(counter > 0);
                if let Some(previous) = previous {
                    prop_assert!(previous < station);
                }
                previous = Some(station);
            }
        }
    }

    /// Every finite history through the complete producer surface remains
    /// canonical after every transition, and the two generic-iterator reads
    /// return their exact contracted outcomes: restriction equals an
    /// independently assembled sub-vector for an arbitrary roster with
    /// duplicates, and glue returns exactly the merge on agreement or the
    /// first disagreeing overlap station with both exact counts. The
    /// derived producers ride along: a clone is value-equal and a default
    /// is the empty constructor.
    #[test]
    fn prop_producer_surface_preserves_canonical_form(
        operations in prop::collection::vec(
            (0u8..9, any::<u32>(), any::<u64>(),
                prop::collection::vec(any::<u32>(), 0..6)), 0..48),
        seed in prop::collection::vec((any::<u32>(), 1u64..=u64::MAX), 0..8),
    ) {
        let mut vector = VersionVector::new();
        let mut other = VersionVector::new();
        for (station, counter) in seed {
            other.observe(station, counter);
        }

        for (operation, station, counter, schedule) in operations {
            match operation {
                0 => prop_assert!(vector.increment(station) > 0),
                1 => vector.observe(station, counter),
                2 => vector = vector.merge(&other),
                3 => vector = vector.meet(&other),
                4 => vector = vector.difference(&other),
                5 => {
                    // Independent expectation: the roster's observed
                    // stations at their exact counts, zero elided by the
                    // plain map, order by the map itself.
                    let mut expected = BTreeMap::new();
                    for &named in &schedule {
                        let held = vector.get(named);
                        if held > 0 {
                            let _ = expected.insert(named, held);
                        }
                    }
                    let restricted = vector.restrict(schedule.iter().copied());
                    prop_assert_eq!(
                        restricted.iter().collect::<Vec<_>>(),
                        expected.into_iter().collect::<Vec<_>>()
                    );
                    vector = restricted;
                }
                6 => {
                    let cloned = vector.clone();
                    prop_assert_eq!(&cloned, &vector);
                    vector = cloned;
                }
                7 => {
                    let fresh = VersionVector::default();
                    prop_assert_eq!(&fresh, &VersionVector::new());
                    vector = fresh;
                }
                _ => {
                    let first_disagreement = schedule
                        .iter()
                        .copied()
                        .find(|&named| vector.get(named) != other.get(named));
                    match vector.try_glue(&other, schedule.iter().copied()) {
                        Ok(glued) => {
                            prop_assert_eq!(first_disagreement, None);
                            prop_assert_eq!(&glued, &vector.merge(&other));
                            vector = glued;
                        }
                        Err(disagreement) => {
                            prop_assert_eq!(
                                Some(disagreement.station),
                                first_disagreement
                            );
                            prop_assert_eq!(
                                disagreement.left,
                                vector.get(disagreement.station)
                            );
                            prop_assert_eq!(
                                disagreement.right,
                                other.get(disagreement.station)
                            );
                        }
                    }
                }
            }

            assert_canonical(&vector)?;
        }
    }
}
