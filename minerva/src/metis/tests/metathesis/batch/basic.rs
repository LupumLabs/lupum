use super::*;

#[test]
fn a_batch_preserves_intermediate_visual_anchor_selection() {
    let (text, roots) = fixture(4);
    let (sequential_moves, sequential, sequential_anchors) = move_roots_sequentially(&text, &roots);
    let (batched_moves, batched, batched_anchors) = move_roots_in_batch(&text, &roots);

    assert_eq!(batched_anchors, sequential_anchors);
    assert!(matches!(batched_anchors[1], Anchor::Before(_)));
    assert_eq!(
        batched_moves.state().store(),
        sequential_moves.state().store()
    );
    batched.check_collation(&sequential);
}

#[test]
fn an_invalid_batch_target_is_inert() {
    let (text, roots) = fixture(3);
    let mut moves = Composer::new(2);
    let clock = clock(2);
    let mut reading = text.state().store().recension(moves.state().store());
    let original = reading.clone();
    reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            let target = RawDot::new(77, 77);
            let refusal = batch.move_to(
                target,
                Locus {
                    anchor: Anchor::After(roots[0].into()),
                    rank: clock.now(0u16),
                },
            );
            assert!(matches!(
                refusal,
                Err(MovementBatchError::UnknownTarget { .. })
            ));
        })
        .expect("the fixture is fully placed");
    assert!(moves.state().store().is_empty());
    reading.check_collation(&original);
}
