//! Deterministic collation replay and refusal cases.

use super::*;

/// Typing under a live collation never replays or rebuilds: a birth is
/// pure incremental fold, whatever the move record holds.
#[test]
fn test_collation_follows_typing_without_replay() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 1, 1, 8);
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: dots[5].into(),
            to: locus_at(&clk, Anchor::After(dots[1].into())),
        }
    ));
    let mut view = text.recension(&moves);
    let (replays, rebuilds) = (view.collation_replays(), view.collation_rebuilds());
    for keystroke in 0..32u64 {
        let _ = typed_chain(&mut text, &clk, 1, 9 + keystroke, 1);
        view.collate(&text, &moves);
        view.check_collation(&text.recension(&moves));
    }
    assert_eq!(view.collation_replays(), replays, "typing never replays");
    assert_eq!(view.collation_rebuilds(), rebuilds, "typing never rebuilds");
}

/// A move arriving below already-collated ranks unwinds the suffix and
/// replays it: the out-of-order delivery the log exists for.
#[test]
fn test_an_out_of_order_move_unwinds_and_replays() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 1, 1, 6);
    // Two testimonies for one target, minted in rank order, delivered in
    // reverse: the higher rank collates first, then the lower arrives.
    let low = Metathesis {
        target: dots[4].into(),
        to: locus_at(&clk, Anchor::After(dots[0].into())),
    };
    let high = Metathesis {
        target: dots[4].into(),
        to: locus_at(&clk, Anchor::After(dots[2].into())),
    };
    let mut only_high = Metatheses::new();
    assert!(only_high.insert(d(1, 101), high));
    let mut view = text.recension(&Metatheses::new());
    view.collate(&text, &only_high);
    view.check_collation(&text.recension(&only_high));
    let mut both = only_high.clone();
    assert!(both.insert(d(1, 100), low));
    let replays = view.collation_replays();
    view.collate(&text, &both);
    view.check_collation(&text.recension(&both));
    assert!(
        view.collation_replays() > replays,
        "a below-rank arrival replays the suffix"
    );
    // The higher rank still wins: the unwound suffix re-earned the same
    // final placement.
    assert_eq!(
        view.locus(dots[4]),
        Some(high.to),
        "the highest-rank surviving testimony wins"
    );
}

/// A birth extending a chain some verdict walked while the link was
/// unborn re-earns that verdict: the collation flips an applied move to
/// refused exactly as the eager replay does.
#[test]
fn test_a_late_birth_reverdicts_a_walked_verdict() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 1, 1, 3);
    let unborn = d(2, 1);
    // The move lands its target after a dot this replica has not woven:
    // the verdict walk ends at the unborn link, so the move applies.
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: dots[1].into(),
            to: locus_at(&clk, Anchor::After(unborn.into())),
        }
    ));
    let mut view = text.recension(&Metatheses::new());
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert!(
        view.refused().is_empty(),
        "the walk ends at the unborn link"
    );
    // The link's birth arrives anchored under the moved element, closing
    // the cycle the earlier walk could not see; the collation must flip
    // the verdict without being told which one.
    assert!(text.weave(
        unborn,
        Locus {
            anchor: Anchor::After(dots[1].into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(
        view.refused(),
        &[d(1, 100)],
        "the extended chain refuses the move"
    );
}

/// The property's first counterexample, pinned: a move whose CHILDLESS
/// target lets the near-linearity guard skip the verdict walk entirely,
/// anchored at an unborn dot. Walk-time sensitivity recording never runs
/// (there is no walk), so the fold-time structural rule is what re-earns
/// the verdict when the anchor's birth closes the cycle.
#[test]
fn test_a_guard_skipped_verdict_reverdicts_on_the_births_arrival() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    // One element, no children: the guard's skip case.
    let target = d(3, 1);
    assert!(text.weave(
        target,
        Locus {
            anchor: Anchor::Origin,
            rank: clk.now(0u16),
        }
    ));
    let unborn = d(1, 1);
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: target.into(),
            to: locus_at(&clk, Anchor::After(unborn.into())),
        }
    ));
    let mut view = text.recension(&Metatheses::new());
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert!(view.refused().is_empty(), "no walk ran and no cycle exists");
    // The anchor's birth lands under the moved target: the cycle closes,
    // and the collation must re-earn a verdict it never walked.
    assert!(text.weave(
        unborn,
        Locus {
            anchor: Anchor::After(target.into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(
        view.refused(),
        &[d(1, 100)],
        "the guard-skipped verdict flips with the birth"
    );
}

/// The transitive twin of the guard-skip pin: the unborn link sits one
/// BORN element behind the move's anchor (a dangling weave folded through
/// an earlier collation), the childless target skips the walk, and the
/// link's birth closes the cycle two hops away. Only the fold-time
/// recording of the dangling weave's own reference can re-earn this one:
/// the play's anchor is born, so the play records nothing.
#[test]
fn test_a_dangling_weave_behind_the_anchor_reverdicts_on_its_birth() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let target = d(3, 1);
    assert!(text.weave(
        target,
        Locus {
            anchor: Anchor::Origin,
            rank: clk.now(0u16),
        }
    ));
    let mut view = text.recension(&Metatheses::new());
    // The dangling weave arrives through a collation: a born element
    // anchored to an unborn link.
    let unborn = d(1, 1);
    let behind = d(2, 1);
    assert!(text.weave(
        behind,
        Locus {
            anchor: Anchor::After(unborn.into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &Metatheses::new());
    // The move anchors at the BORN dangling element; its childless
    // target skips the verdict walk.
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: target.into(),
            to: locus_at(&clk, Anchor::After(behind.into())),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert!(
        view.refused().is_empty(),
        "the chain ends at the unborn link"
    );
    // The link's birth lands under the moved target: the chain now runs
    // anchor, link, target, and the verdict flips two hops away from
    // anything the play itself recorded.
    assert!(text.weave(
        unborn,
        Locus {
            anchor: Anchor::After(target.into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(
        view.refused(),
        &[d(1, 100)],
        "the dangling weave's fold-time reference re-earns the verdict"
    );
}

/// The construction-time twin of the guard-skip pin: the guard-skipped
/// move anchored at an unborn dot is already in the record when the view
/// is BUILT, so only the whole replay's own play-application recording
/// can re-earn the verdict when the birth arrives. Deliberately a lone
/// sensitive structure: a second one would mask this recording site (its
/// trigger's suffix replay would cover this key too).
#[test]
fn test_a_view_built_over_an_unborn_anchor_reverdicts_on_its_birth() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let target = d(3, 1);
    assert!(text.weave(
        target,
        Locus {
            anchor: Anchor::Origin,
            rank: clk.now(0u16),
        }
    ));
    let unborn = d(1, 1);
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: target.into(),
            to: locus_at(&clk, Anchor::After(unborn.into())),
        }
    ));
    let mut view = text.recension(&moves);
    assert!(
        view.refused().is_empty(),
        "the chain ends at the unborn link"
    );
    assert!(text.weave(
        unborn,
        Locus {
            anchor: Anchor::After(target.into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(
        view.refused(),
        &[d(1, 100)],
        "the whole replay's play-application recording re-earns the verdict"
    );
}

/// The construction-time twin of the dangling-weave pin: the dangling
/// weave behind a guard-skipped move's anchor is already woven when the
/// view is BUILT, so only the whole replay's own birth-fold recording can
/// re-earn the verdict when the link's birth arrives. Deliberately a
/// lone sensitive structure, as above.
#[test]
fn test_a_view_built_over_a_dangling_weave_reverdicts_on_its_birth() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let target = d(3, 1);
    assert!(text.weave(
        target,
        Locus {
            anchor: Anchor::Origin,
            rank: clk.now(0u16),
        }
    ));
    let unborn = d(1, 1);
    let behind = d(2, 1);
    assert!(text.weave(
        behind,
        Locus {
            anchor: Anchor::After(unborn.into()),
            rank: clk.now(0u16),
        }
    ));
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: target.into(),
            to: locus_at(&clk, Anchor::After(behind.into())),
        }
    ));
    let mut view = text.recension(&moves);
    assert!(
        view.refused().is_empty(),
        "the chain ends at the unborn link"
    );
    assert!(text.weave(
        unborn,
        Locus {
            anchor: Anchor::After(target.into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(
        view.refused(),
        &[d(1, 100)],
        "the whole replay's birth-fold recording re-earns the verdict"
    );
}

/// A retracted testimony unwinds through the collation: earlier
/// placements take over, exactly as a fresh replay decides.
#[test]
fn test_an_undone_move_restores_through_the_collation() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 1, 1, 6);
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: dots[4].into(),
            to: locus_at(&clk, Anchor::After(dots[0].into())),
        }
    ));
    let mut view = text.recension(&moves);
    let rearranged = view.order();
    // The undo is an observed-remove of the testimony: the collation sees
    // the departure and restores the birth order.
    let undone = Metatheses::new();
    view.collate(&text, &undone);
    view.check_collation(&text.recension(&undone));
    assert_eq!(view.order(), text.order(), "the birth order returns");
    assert_ne!(view.order(), rearranged, "the move had moved something");
}

/// A pending testimony (the move delta outran the weave) activates when
/// its target's birth arrives through a collation.
#[test]
fn test_a_pending_move_activates_through_the_collation() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 1, 1, 4);
    let foreign = d(2, 1);
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: foreign.into(),
            to: locus_at(&clk, Anchor::After(dots[0].into())),
        }
    ));
    let mut view = text.recension(&Metatheses::new());
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(view.pending(), &[d(1, 100)], "the outrun move parks");
    assert!(text.weave(
        foreign,
        Locus {
            anchor: Anchor::After(dots[3].into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert!(view.pending().is_empty(), "the birth activates the move");
    assert_eq!(
        view.order_at(1),
        Some(foreign),
        "the activated move places its target"
    );
}

/// A condense round shrinks the skeleton, which the log cannot unwind:
/// the collation falls back to one whole replay and stays exact.
#[test]
fn test_a_condense_round_rebuilds_the_collation() {
    use crate::metis::DotStore;
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 1, 1, 6);
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: dots[2].into(),
            to: locus_at(&clk, Anchor::After(dots[4].into())),
        }
    ));
    let mut view = text.recension(&moves);
    let rebuilds = view.collation_rebuilds();
    // Delete the tail element through the survivor-law fold (a removal
    // delta: coverage without survival), then excise it under the
    // trusted claim: sterile, invisible, named.
    let tail = dots[5];
    let mut removal_context = DotSet::new();
    let _ = removal_context.insert(tail);
    text.causal_merge_from(&DotSet::new(), &Rhapsody::new(), &removal_context);
    assert!(!text.is_visible(tail), "the tail is a tombstone");
    let excised = text.condense(&Retired::trust(removal_context));
    assert_eq!(excised, 1, "the sterile tail excises");
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(
        view.collation_rebuilds(),
        rebuilds + 1,
        "a shrunken skeleton takes the whole-replay fallback"
    );
}

/// The gate review's P1, pinned verbatim: two moves on one target, the
/// earlier anchored at an unborn dot, the later displacing it elsewhere,
/// then the dot's birth landing beneath the target. The unwind must run
/// BEFORE the birth folds: restoring the earlier displaced locus (target
/// under the now-born dot) into a state that already holds the birth
/// would land the restore inside its own reading region and panic on
/// legal delayed-delivery state. The eager replay refuses the earlier
/// move; the collation must agree, without crashing.
#[test]
fn test_a_late_birth_under_a_twice_moved_target_unwinds_safely() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 3, 1, 4);
    let target = dots[1];
    let unborn = d(1, 1);
    let mut moves = Metatheses::new();
    // The earlier move parks the target under the unborn dot...
    assert!(moves.insert(
        d(1, 100),
        Metathesis {
            target: target.into(),
            to: locus_at(&clk, Anchor::After(unborn.into())),
        }
    ));
    // ...and the later move displaces that placement elsewhere (outside
    // the target's own subtree), so the earlier locus survives only in
    // the unwind log.
    assert!(moves.insert(
        d(1, 101),
        Metathesis {
            target: target.into(),
            to: locus_at(&clk, Anchor::Before(dots[0].into())),
        }
    ));
    let mut view = text.recension(&moves);
    view.check_collation(&text.recension(&moves));
    assert!(view.refused().is_empty(), "both chains end lawfully today");
    // The unborn dot arrives beneath the moved target: the earlier
    // move's verdict re-earns as a refusal, through an unwind whose
    // every restore is a state the log actually passed through.
    assert!(text.weave(
        unborn,
        Locus {
            anchor: Anchor::After(target.into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&text, &moves);
    view.check_collation(&text.recension(&moves));
    assert_eq!(
        view.refused(),
        &[d(1, 100)],
        "the earlier move refuses under the extended chain"
    );
}

/// A witness carrying a DIFFERENT testimony than the one collated (two
/// independently constructed records; within one causal system axis
/// law 3 forbids it, but the value is freely constructible) diffs by
/// content and collates as a replacement, never a silent keep: the gate
/// review's finding, the record half.
#[test]
fn test_a_replaced_testimony_collates_as_a_replacement() {
    let clk = clock(1);
    let mut text = Rhapsody::new();
    let dots = typed_chain(&mut text, &clk, 1, 1, 6);
    let witness = d(1, 100);
    let mut first = Metatheses::new();
    assert!(first.insert(
        witness,
        Metathesis {
            target: dots[4].into(),
            to: locus_at(&clk, Anchor::After(dots[0].into())),
        }
    ));
    let mut view = text.recension(&first);
    let first_order = view.order();
    // The same witness dot, a different testimony: a fresh record built
    // apart from the first (presence alone cannot tell them apart).
    let mut second = Metatheses::new();
    assert!(second.insert(
        witness,
        Metathesis {
            target: dots[2].into(),
            to: locus_at(&clk, Anchor::After(dots[5].into())),
        }
    ));
    view.collate(&text, &second);
    view.check_collation(&text.recension(&second));
    assert_ne!(view.order(), first_order, "the replacement re-placed");
}

/// The text half of the same finding: an already-collated dot
/// re-appearing with a different locus violates the collation's honest
/// basis (trait law 3, the same trust `causal_merge` extends), and the
/// debug belt refuses it loudly instead of reading stale content.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "a collated text keeps the honest basis")]
fn test_an_unrelated_text_violates_the_basis_loudly() {
    let clk = clock(1);
    let mut original = Rhapsody::new();
    let dot = d(1, 1);
    assert!(original.weave(
        dot,
        Locus {
            anchor: Anchor::Origin,
            rank: clk.now(0u16),
        }
    ));
    let mut view = original.recension(&Metatheses::new());
    // An unrelated document reusing the dot with a different locus: the
    // woven and visible sets agree, so only the belt can tell.
    let mut unrelated = Rhapsody::new();
    let decoy = d(2, 1);
    assert!(unrelated.weave(
        decoy,
        Locus {
            anchor: Anchor::Origin,
            rank: clk.now(0u16),
        }
    ));
    assert!(unrelated.weave(
        dot,
        Locus {
            anchor: Anchor::After(decoy.into()),
            rank: clk.now(0u16),
        }
    ));
    view.collate(&unrelated, &Metatheses::new());
}

/// Birth placement admits cycles. Undoing a move that opened a self-cycle
/// needs the eager fallback rather than restoring into its own placed region.
#[test]
fn test_unwind_of_a_cycle_breaking_move_rebuilds_the_old_self_cycle() {
    let clk = clock(1);
    let target = d(1, 1);
    for anchor in [Anchor::After(target.into()), Anchor::Before(target.into())] {
        let mut text = Rhapsody::new();
        let birth = locus_at(&clk, anchor);
        assert!(text.weave(target, birth));
        let mut moves = Metatheses::new();
        assert!(moves.insert(
            d(2, 1),
            Metathesis {
                target: target.into(),
                to: locus_at(&clk, Anchor::Origin)
            }
        ));
        let mut view = text.recension(&moves);
        assert_eq!(view.order(), [target]);
        let rebuilds = view.collation_rebuilds();
        let removed = Metatheses::new();
        view.collate(&text, &removed);
        view.check_collation(&text.recension(&removed));
        assert_eq!(view.collation_rebuilds(), rebuilds + 1);
        assert_eq!(view.locus(target), Some(birth));
        assert_eq!(view.order(), [] as [Dot; 0]);
    }
}

/// A Before child is the first endpoint of the placed region; that endpoint
/// is inside the region just as the After child's last endpoint is.
#[test]
fn test_unwind_into_the_before_endpoint_rebuilds_the_birth_cycle() {
    let clk = clock(1);
    let (a, b) = (d(1, 1), d(1, 2));
    let mut text = Rhapsody::new();
    assert!(text.weave(a, locus_at(&clk, Anchor::Before(b.into()))));
    assert!(text.weave(b, locus_at(&clk, Anchor::Before(a.into()))));
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(2, 1),
        Metathesis {
            target: a.into(),
            to: locus_at(&clk, Anchor::Origin)
        }
    ));
    let mut view = text.recension(&moves);
    assert_eq!(view.order(), [b, a]);
    let rebuilds = view.collation_rebuilds();
    let removed = Metatheses::new();
    view.collate(&text, &removed);
    view.check_collation(&text.recension(&removed));
    assert_eq!(view.collation_rebuilds(), rebuilds + 1);
}

/// Parking beneath a zero, absent, or unplaced anchor is already supported
/// by the native primitive and must keep the incremental path.
#[test]
fn test_unwind_to_unplaced_or_unborn_anchors_does_not_force_a_rebuild() {
    let clk = clock(1);
    let (a, child, b) = (d(1, 1), d(1, 2), d(2, 1));
    for anchor in [
        RawDot {
            station: 3,
            counter: 0,
        },
        RawDot {
            station: 3,
            counter: 1,
        },
        b.into(),
    ] {
        let mut text = Rhapsody::new();
        assert!(text.weave(b, locus_at(&clk, Anchor::After(d(4, 1).into()))));
        assert!(text.weave(a, locus_at(&clk, Anchor::After(anchor))));
        assert!(text.weave(child, locus_at(&clk, Anchor::After(a.into()))));
        let mut moves = Metatheses::new();
        assert!(moves.insert(
            d(5, 1),
            Metathesis {
                target: a.into(),
                to: locus_at(&clk, Anchor::Origin)
            }
        ));
        let mut view = text.recension(&moves);
        assert_eq!(view.order(), [a, child]);
        let rebuilds = view.collation_rebuilds();
        let removed = Metatheses::new();
        view.collate(&text, &removed);
        view.check_collation(&text.recension(&removed));
        assert_eq!(view.collation_rebuilds(), rebuilds);
    }
}

/// A refused play did not change the historical prefix, even when the birth
/// prefix itself is cyclic; its departure needs no placement or rebuild.
#[test]
fn test_a_refused_departure_keeps_the_unplaced_birth_cycle_incremental() {
    let clk = clock(1);
    let target = d(1, 1);
    let mut text = Rhapsody::new();
    assert!(text.weave(target, locus_at(&clk, Anchor::After(target.into()))));
    let mut moves = Metatheses::new();
    let witness = d(2, 1);
    assert!(moves.insert(
        witness,
        Metathesis {
            target: target.into(),
            to: locus_at(&clk, Anchor::Before(target.into()))
        }
    ));
    let mut view = text.recension(&moves);
    assert_eq!(view.refused(), [witness]);
    let rebuilds = view.collation_rebuilds();
    let removed = Metatheses::new();
    view.collate(&text, &removed);
    view.check_collation(&text.recension(&removed));
    assert_eq!(view.collation_rebuilds(), rebuilds);
}

/// Every three-node birth parent function, including both sides, roots,
/// self-cycles and larger cycles, agrees with eager replay after undo.
#[test]
fn test_unwind_agrees_for_all_three_node_birth_parent_graphs() {
    let clk = clock(1);
    let dots = [d(1, 1), d(1, 2), d(1, 3)];
    for encoding in 0_usize..7_usize.pow(3) {
        let mut text = Rhapsody::new();
        let mut choices = encoding;
        for dot in dots {
            let choice = choices % 7;
            choices /= 7;
            let anchor = match choice {
                0 => Anchor::Origin,
                1..=3 => Anchor::After(dots[choice - 1].into()),
                _ => Anchor::Before(dots[choice - 4].into()),
            };
            assert!(text.weave(dot, locus_at(&clk, anchor)));
        }
        for target in dots {
            let mut moves = Metatheses::new();
            assert!(moves.insert(
                d(2, 1),
                Metathesis {
                    target: target.into(),
                    to: locus_at(&clk, Anchor::Origin)
                }
            ));
            let mut view = text.recension(&moves);
            assert_eq!(view.refused(), []);
            let removed = Metatheses::new();
            view.collate(&text, &removed);
            view.check_collation(&text.recension(&removed));
        }
    }
}

/// A target parked beneath an unplaced anchor can return incrementally to
/// the origin; the guard is about placed regions rather than all anchors.
#[test]
fn test_unwind_of_an_unplaced_target_keeps_the_native_repair_path() {
    let clk = clock(1);
    let (a, child, b) = (d(1, 1), d(1, 2), d(2, 1));
    let mut text = Rhapsody::new();
    assert!(text.weave(a, locus_at(&clk, Anchor::Origin)));
    assert!(text.weave(child, locus_at(&clk, Anchor::Before(a.into()))));
    assert!(text.weave(b, locus_at(&clk, Anchor::After(d(4, 1).into()))));
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        d(5, 1),
        Metathesis {
            target: a.into(),
            to: locus_at(&clk, Anchor::After(b.into()))
        }
    ));
    let mut view = text.recension(&moves);
    assert_eq!(view.order(), [] as [Dot; 0]);
    let rebuilds = view.collation_rebuilds();
    let removed = Metatheses::new();
    view.collate(&text, &removed);
    view.check_collation(&text.recension(&removed));
    assert_eq!(view.order(), [child, a]);
    assert_eq!(view.collation_rebuilds(), rebuilds);
}

/// A later safe Applied restore must finish before an older birth-cycle
/// restore abandons the partially unwound view to the whole replay.
#[test]
fn test_safe_unwind_before_an_unsafe_historical_restore_rebuilds_once() {
    let clk = clock(1);
    let (a, b, c) = (d(1, 1), d(1, 2), d(1, 3));
    let birth_a = locus_at(&clk, Anchor::After(b.into()));
    let birth_b = locus_at(&clk, Anchor::After(a.into()));
    let birth_c = locus_at(&clk, Anchor::Origin);
    let mut text = Rhapsody::new();
    for (dot, birth) in [(a, birth_a), (b, birth_b), (c, birth_c)] {
        assert!(text.weave(dot, birth));
    }
    let (older, younger, refused, pending) = (d(2, 1), d(2, 2), d(2, 3), d(2, 4));
    let older_move = Metathesis {
        target: a.into(),
        to: locus_at(&clk, Anchor::Origin),
    };
    let younger_move = Metathesis {
        target: c.into(),
        to: locus_at(&clk, Anchor::After(b.into())),
    };
    let refused_move = Metathesis {
        target: a.into(),
        to: locus_at(&clk, Anchor::Before(b.into())),
    };
    let pending_move = Metathesis {
        target: d(9, 1).into(),
        to: locus_at(&clk, Anchor::Origin),
    };
    let mut moves = Metatheses::new();
    for (witness, testimony) in [
        (older, older_move),
        (younger, younger_move),
        (refused, refused_move),
        (pending, pending_move),
    ] {
        assert!(moves.insert(witness, testimony));
    }
    let mut view = text.recension(&moves);
    assert_eq!(view.locus(a), Some(older_move.to));
    assert_eq!(view.locus(c), Some(younger_move.to));
    assert_eq!(view.refused(), [refused]);
    assert_eq!(view.pending(), [pending]);
    let rebuilds = view.collation_rebuilds();
    let mut remaining = Metatheses::new();
    assert!(remaining.insert(refused, refused_move));
    assert!(remaining.insert(pending, pending_move));

    // Removing only the younger move restores C to its full birth locus
    // incrementally. This is the first Applied inverse when both depart.
    let mut safe_record = remaining.clone();
    assert!(safe_record.insert(older, older_move));
    let mut safe_only = view.clone();
    safe_only.collate(&text, &safe_record);
    safe_only.check_collation(&text.recension(&safe_record));
    assert_eq!(safe_only.locus(c), Some(birth_c));
    assert_eq!(safe_only.locus(a), Some(older_move.to));
    assert_eq!(safe_only.collation_rebuilds(), rebuilds);

    // Reverse order restores C to Origin first, then A's displaced After B
    // re-enters A's placed region. The existing fallback discards that
    // partially restored view and re-earns the surviving record exactly.
    view.collate(&text, &remaining);
    view.check_collation(&text.recension(&remaining));
    assert_eq!(view.collation_rebuilds(), rebuilds + 1);
    assert_eq!(view.order(), [c]);
    assert_eq!(view.locus(a), Some(birth_a));
    assert_eq!(view.locus(b), Some(birth_b));
    assert_eq!(view.locus(c), Some(birth_c));
    assert_eq!(view.refused(), [refused]);
    assert_eq!(view.pending(), [pending]);
}
