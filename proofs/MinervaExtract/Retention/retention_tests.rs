use super::{Diagnostic, Effect, Offers};

fn observations(diagnostic: Diagnostic) -> (u8, bool, bool) {
    let (count, seeded) = match diagnostic.offers {
        Offers::Absent => (0, false),
        Offers::Single { seeded } => (1, seeded),
        Offers::Multiple { seeded } => (2, seeded),
    };
    (count, seeded, diagnostic.lost)
}

#[test]
fn complete_availability_truth_table() {
    use Effect::{Lost, Offered, Unchanged};
    let expected = [
        Unchanged, Unchanged, Offered, Offered, Lost, Unchanged, Unchanged, Unchanged,
    ];
    for (bits, expected) in expected.into_iter().enumerate() {
        assert_eq!(
            Effect::between(bits & 4 != 0, bits & 2 != 0, bits & 1 != 0),
            expected,
        );
    }
}

#[test]
fn every_diagnostic_and_effect_matches_uncapped_observations() {
    let offers = [
        Offers::Absent,
        Offers::Single { seeded: false },
        Offers::Single { seeded: true },
        Offers::Multiple { seeded: false },
        Offers::Multiple { seeded: true },
    ];
    for offers in offers {
        for lost in [false, true] {
            let before = Diagnostic { offers, lost };
            let (count, seeded, _) = observations(before);
            for effect in [Effect::Unchanged, Effect::Offered, Effect::Lost] {
                assert_eq!(
                    observations(before.observe(effect)),
                    (
                        (count + u8::from(effect == Effect::Offered)).min(2),
                        seeded,
                        lost || effect == Effect::Lost,
                    ),
                );
            }
        }
    }
}

#[test]
fn fresh_boundary_sequences_match_full_fact_sets() {
    use std::collections::BTreeSet;

    for seeded in [false, true] {
        for word in 0..3_usize.pow(6) {
            let mut diagnostic = Diagnostic::initial(seeded);
            let mut offers = BTreeSet::new();
            let mut losses = BTreeSet::new();
            if seeded {
                offers.insert(None);
            }
            assert_eq!(observations(diagnostic), (u8::from(seeded), seeded, false));
            let mut suffix = word;
            for boundary in 0..6 {
                let effect = match suffix % 3 {
                    0 => Effect::Unchanged,
                    1 => {
                        offers.insert(Some(boundary));
                        Effect::Offered
                    }
                    _ => {
                        losses.insert(boundary);
                        Effect::Lost
                    }
                };
                suffix /= 3;
                diagnostic = diagnostic.observe(effect);
                assert_eq!(
                    observations(diagnostic),
                    (
                        offers.len().min(2) as u8,
                        offers.contains(&None),
                        !losses.is_empty()
                    ),
                );
            }
        }
    }
}

#[test]
fn consumption_and_reoffer_keep_seed_and_loss_distinct() {
    let seeded = Diagnostic::initial(true);
    assert_eq!(seeded.observe(Effect::between(true, false, true)), seeded);
    let lost = seeded.observe(Effect::between(true, false, false));
    let reoffered = lost.observe(Effect::between(false, true, false));
    assert_eq!(observations(reoffered), (2, true, true));
}
