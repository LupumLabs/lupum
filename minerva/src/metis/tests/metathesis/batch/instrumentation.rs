use super::*;

#[cfg(feature = "timing")]
#[test]
fn a_profiled_move_uses_the_same_record_and_topology_path() {
    let (text, roots) = fixture(2);
    let clock = clock(2);
    let mut moves = Composer::new(2);
    let mut reading = text.state().store().recension(moves.state().store());

    let profiled = reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            batch.move_to_profiled(
                roots[1].into(),
                Locus {
                    anchor: Anchor::After(roots[0].into()),
                    rank: clock.now(0u16),
                },
            )
        })
        .expect("the fixture is fully placed")
        .expect("the forward move applies");

    assert_eq!(profiled.witness, d(2, 1));
    assert_eq!(profiled.delta, moves.state().clone());
    assert_eq!(profiled.profile.topology.work.play_search_visits, 0);
    assert_eq!(profiled.profile.topology.work.raw_suffix_len, 0);
    assert_eq!(profiled.profile.topology.work.replay_len, 1);
    assert_eq!(
        profiled
            .profile
            .topology
            .cycle_validation
            .work
            .guards_skipped,
        1
    );
    assert_eq!(profiled.profile.topology.work.locus_replacements, 1);
    #[allow(deprecated)]
    let compatibility_total = profiled.profile.topology_placement;
    assert_eq!(compatibility_total, profiled.profile.topology.total);
    assert!(
        profiled.profile.topology.total
            >= profiled.profile.topology.phases.play_search
                + profiled.profile.topology.phases.suffix_unwind
                + profiled.profile.topology.phases.suffix_edit
                + profiled.profile.topology.phases.suffix_replay
    );
    reading.check_collation(&text.state().store().recension(moves.state().store()));
}

#[cfg(feature = "timing")]
#[test]
fn a_profiled_deep_refusal_uses_the_exact_coordinate() {
    let (text, roots) = fixture(3);
    let clock = clock(2);
    let mut moves = Composer::new(2);
    let mut reading = text.state().store().recension(moves.state().store());

    let profiled = reading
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
                    .expect("the setup extends the effective chain");
            }
            batch.move_to_profiled(
                roots[0].into(),
                Locus {
                    anchor: Anchor::After(roots[2].into()),
                    rank: clock.now(0u16),
                },
            )
        })
        .expect("the fixture is fully placed")
        .expect("a cycle-former remains valid record state");

    let validation = profiled.profile.topology.cycle_validation;
    assert_eq!(validation.work.guards_skipped, 0);
    assert_eq!(validation.work.live_guard_entries, 1);
    assert_eq!(validation.work.coordinate_queries, 1);
    assert_eq!(validation.work.chain_nodes_visited, 0);
    assert_eq!(validation.work.refusals, 1);
    assert_eq!(validation.work.anchor_cycle_terminals, 0);
    assert_eq!(validation.work.invariant_refusals, 0);
    assert_eq!(profiled.profile.topology.work.replay_len, 1);
    assert_eq!(profiled.profile.topology.work.locus_replacements, 0);
    assert!(profiled.profile.topology.phases.suffix_replay >= validation.total);
    assert_eq!(reading.refused(), &[profiled.witness]);
    reading.check_collation(&text.state().store().recension(moves.state().store()));
}
