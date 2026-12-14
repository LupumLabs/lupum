use super::*;
proptest! {
    #[test]
    fn prop_selected_supersession_removes_exact_subset(selection in prop::collection::vec(any::<bool>(), 1..9)) {
        let (text, roots) = fixture(3);
        let plays: Vec<_> = selection
            .iter()
            .enumerate()
            .map(|(index, _)| {
                let station = u32::try_from(index + 2).unwrap();
                (
                    d(station, 1),
                    Metathesis {
                        target: roots[1].into(),
                        to: Locus {
                            anchor: if index % 2 == 0 {
                                Anchor::After(roots[0].into())
                            } else {
                                Anchor::After(roots[2].into())
                            },
                            rank: crate::kairos::Kairos::new(
                                u64::try_from(index + 2).unwrap(),
                                1,
                                station,
                                0u16,
                            ),
                        },
                    },
                )
            })
            .collect();
        let mut selected = DotSet::new();
        for (&(witness, _), &remove) in plays.iter().zip(&selection) {
            if remove {
                let _ = selected.insert(witness);
            }
        }
        let mut moves = Composer::adopt(20, movement_state(&plays));
        let mut reading = text.state().store().recension(moves.state().store());
        let (fresh, delta) = reading
            .with_movement_batch(text.state().store(), &mut moves, |batch| {
                batch.move_to_superseding(
                    roots[1].into(),
                    Locus {
                        anchor: Anchor::Origin,
                        rank: crate::kairos::Kairos::new(100, 1, 20, 0u16),
                    },
                    selected,
                )
            })
            .unwrap()
            .unwrap();

        for (&(witness, _), &remove) in plays.iter().zip(&selection) {
            prop_assert_eq!(moves.state().store().get(witness).is_none(), remove);
            prop_assert_eq!(delta.context().contains(witness), remove);
        }
        prop_assert!(moves.state().store().get(fresh).is_some());
        prop_assert!(delta.context().contains(fresh));
        reading.check_collation(&text.state().store().recension(moves.state().store()));
    }

    #[test]
    fn prop_forward_batches_equal_per_testimony_collation(count in 2usize..18) {
        let (text, roots) = fixture(count);
        let (sequential_moves, sequential, sequential_anchors) =
            move_roots_sequentially(&text, &roots);
        let (batched_moves, batched, batched_anchors) = move_roots_in_batch(&text, &roots);

        prop_assert_eq!(batched_anchors, sequential_anchors);
        prop_assert_eq!(batched_moves.state().store(), sequential_moves.state().store());
        batched.check_collation(&sequential);
    }
}
