use super::*;

#[test]
fn selected_supersession_preserves_unselected_testimony() {
    let (text, roots) = fixture(3);
    let mut moves = Composer::new(2);
    let local_clock = clock(2);
    let mut reading = text.state().store().recension(moves.state().store());
    let first = reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            let anchor = Anchor::After(roots[0].into());
            batch
                .move_to(
                    roots[1].into(),
                    Locus {
                        anchor,
                        rank: rank_above_batch(batch, &local_clock, anchor),
                    },
                )
                .unwrap()
                .0
        })
        .unwrap();

    let mut remote = Composer::new(3);
    let remote_clock = clock(3);
    if let Some(locus) = reading.locus(roots[1]) {
        remote_clock.observe(locus.rank);
    }
    let remote_witness = remote
        .compose(|dot| {
            (
                Metatheses::singleton(
                    dot,
                    Metathesis {
                        target: roots[1].into(),
                        to: Locus {
                            anchor: Anchor::After(roots[2].into()),
                            rank: remote_clock.now(0u16),
                        },
                    },
                ),
                DotSet::new(),
            )
        })
        .0;
    let remote_delta = remote.state().clone();
    let _received = moves.absorb(crate::metis::Vouched::trust(3, &remote_delta));
    reading.collate(text.state().store(), moves.state().store());

    let mut selected = DotSet::new();
    let _ = selected.insert(first);
    let fresh = reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            let anchor = Anchor::Origin;
            batch
                .move_to_superseding(
                    roots[1].into(),
                    Locus {
                        anchor,
                        rank: rank_above_batch(batch, &local_clock, anchor),
                    },
                    selected,
                )
                .unwrap()
                .0
        })
        .unwrap();

    assert!(moves.state().store().get(first).is_none());
    assert!(moves.state().store().get(remote_witness).is_some());
    assert!(moves.state().store().get(fresh).is_some());

    let mut retract_fresh = DotSet::new();
    let _ = retract_fresh.insert(fresh);
    let _delta = moves.retract(retract_fresh);
    reading.collate(text.state().store(), moves.state().store());
    assert_eq!(
        reading.locus(roots[1]),
        Some(remote.state().store().get(remote_witness).unwrap().to),
        "the unselected testimony becomes effective when the fresh winner retracts",
    );
}

#[test]
fn selected_supersession_ships_exact_context_and_converges_in_either_order() {
    let (text, roots) = fixture(4);
    let plays = [
        (
            d(2, 1),
            Metathesis {
                target: roots[1].into(),
                to: Locus {
                    anchor: Anchor::After(roots[0].into()),
                    rank: crate::kairos::Kairos::new(2, 1, 2, 0u16),
                },
            },
        ),
        (
            d(3, 1),
            Metathesis {
                target: roots[1].into(),
                to: Locus {
                    anchor: Anchor::After(roots[2].into()),
                    rank: crate::kairos::Kairos::new(3, 1, 3, 0u16),
                },
            },
        ),
        (
            d(4, 1),
            Metathesis {
                target: roots[2].into(),
                to: Locus {
                    anchor: Anchor::After(roots[3].into()),
                    rank: crate::kairos::Kairos::new(4, 1, 4, 0u16),
                },
            },
        ),
        (
            d(5, 1),
            Metathesis {
                target: roots[1].into(),
                to: Locus {
                    anchor: Anchor::Origin,
                    rank: crate::kairos::Kairos::new(5, 1, 5, 0u16),
                },
            },
        ),
    ];
    let prior = movement_state(&plays);
    let mut moves = Composer::adopt(6, prior.clone());
    let mut reading = text.state().store().recension(moves.state().store());
    let mut selected = DotSet::new();
    let _ = selected.insert(d(2, 1));
    let _ = selected.insert(d(5, 1));

    let (fresh, delta) = reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            batch.move_to_superseding(
                roots[1].into(),
                Locus {
                    anchor: Anchor::After(roots[3].into()),
                    rank: crate::kairos::Kairos::new(10, 1, 6, 0u16),
                },
                selected,
            )
        })
        .unwrap()
        .unwrap();

    assert!(delta.context().contains(d(2, 1)));
    assert!(delta.context().contains(d(5, 1)));
    assert!(delta.context().contains(fresh));
    assert!(!delta.context().contains(d(3, 1)));
    assert!(!delta.context().contains(d(4, 1)));
    for removed in [d(2, 1), d(5, 1)] {
        assert!(moves.state().store().get(removed).is_none());
    }
    for retained in [d(3, 1), d(4, 1), fresh] {
        assert!(moves.state().store().get(retained).is_some());
    }

    let mut prior_then_delta = Composer::new(7);
    let _ = prior_then_delta.absorb(crate::metis::Vouched::trust(6, &prior));
    let _ = prior_then_delta.absorb(crate::metis::Vouched::trust(6, &delta));
    let mut delta_then_prior = Composer::new(8);
    let _ = delta_then_prior.absorb(crate::metis::Vouched::trust(6, &delta));
    let _ = delta_then_prior.absorb(crate::metis::Vouched::trust(6, &prior));
    assert_eq!(prior_then_delta.state(), moves.state());
    assert_eq!(delta_then_prior.state(), moves.state());
    reading.check_collation(
        &text
            .state()
            .store()
            .recension(delta_then_prior.state().store()),
    );
}

#[test]
fn selected_supersession_can_replace_refused_testimony() {
    let (text, roots) = fixture(3);
    let mut moves = Composer::new(2);
    let clock = clock(2);
    let mut reading = text.state().store().recension(moves.state().store());
    let refused = reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            for (target, anchor) in [(roots[1], roots[0]), (roots[2], roots[1])] {
                let _ = batch
                    .move_to(
                        target.into(),
                        Locus {
                            anchor: Anchor::After(anchor.into()),
                            rank: clock.now(0u16),
                        },
                    )
                    .unwrap();
            }
            batch
                .move_to(
                    roots[0].into(),
                    Locus {
                        anchor: Anchor::After(roots[2].into()),
                        rank: clock.now(0u16),
                    },
                )
                .unwrap()
                .0
        })
        .unwrap();
    assert_eq!(reading.refused(), &[refused]);

    let mut selected = DotSet::new();
    let _ = selected.insert(refused);
    let fresh = reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            batch
                .move_to_superseding(
                    roots[0].into(),
                    Locus {
                        anchor: Anchor::Origin,
                        rank: clock.now(0u16),
                    },
                    selected,
                )
                .unwrap()
                .0
        })
        .unwrap();

    assert!(moves.state().store().get(refused).is_none());
    assert!(moves.state().store().get(fresh).is_some());
    assert!(!reading.refused().contains(&refused));
    reading.check_collation(&text.state().store().recension(moves.state().store()));
}

#[test]
fn invalid_selected_supersession_is_inert() {
    let (text, roots) = fixture(3);
    let mut moves = Composer::new(2);
    let clock = clock(2);
    let mut reading = text.state().store().recension(moves.state().store());
    let witness = reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            let anchor = Anchor::After(roots[0].into());
            batch
                .move_to(
                    roots[1].into(),
                    Locus {
                        anchor,
                        rank: rank_above_batch(batch, &clock, anchor),
                    },
                )
                .unwrap()
                .0
        })
        .unwrap();
    let original_moves = moves.state().clone();
    let original_reading = reading.clone();

    reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            let mut unknown = DotSet::new();
            let absent = d(9, 9);
            let _ = unknown.insert(absent);
            assert_eq!(
                batch.move_to_superseding(
                    roots[1].into(),
                    Locus {
                        anchor: Anchor::Origin,
                        rank: clock.now(0u16),
                    },
                    unknown,
                ),
                Err(MovementBatchError::UnknownSuperseded { witness: absent }),
            );

            let mut mismatched = DotSet::new();
            let _ = mismatched.insert(witness);
            assert_eq!(
                batch.move_to_superseding(
                    roots[2].into(),
                    Locus {
                        anchor: Anchor::Origin,
                        rank: clock.now(0u16),
                    },
                    mismatched,
                ),
                Err(MovementBatchError::SupersededTargetMismatch {
                    witness,
                    target: roots[2].into(),
                    actual: roots[1].into(),
                }),
            );
        })
        .unwrap();

    assert_eq!(moves.state(), &original_moves);
    reading.check_collation(&original_reading);
}
