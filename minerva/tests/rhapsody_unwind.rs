use minerva::kairos::{Clock, TickCounter};
use minerva::metis::{Anchor, Dot, Locus, Metatheses, Metathesis, Rhapsody};

#[test]
fn unwind_cycle_breaking_move_restores_the_historical_unplaced_birth_prefix() {
    let clock = Clock::with_default_config(TickCounter::new(), 1).unwrap();
    let a = Dot::from_parts(1, 1).unwrap();
    let b = Dot::from_parts(1, 2).unwrap();
    let mut text = Rhapsody::new();
    let birth_a = Locus {
        anchor: Anchor::After(b.into()),
        rank: clock.now(0_u16),
    };
    let birth_b = Locus {
        anchor: Anchor::After(a.into()),
        rank: clock.now(0_u16),
    };
    assert!(text.weave(a, birth_a));
    assert!(text.weave(b, birth_b));
    assert!(text.order().is_empty());
    let moved = Locus {
        anchor: Anchor::Origin,
        rank: clock.now(0_u16),
    };
    let mut moves = Metatheses::new();
    assert!(moves.insert(
        Dot::from_parts(2, 1).unwrap(),
        Metathesis {
            target: a.into(),
            to: moved
        }
    ));
    let mut view = text.recension(&moves);
    assert!(view.refused().is_empty());
    assert_eq!(view.order(), [a, b]);
    assert_eq!(view.locus(a), Some(moved));

    let removed = Metatheses::new();
    view.collate(&text, &removed);
    let eager = text.recension(&removed);
    assert_eq!(view, eager);
    assert_eq!(view.locus(a), Some(birth_a));
    assert_eq!(view.locus(b), Some(birth_b));
    assert!(view.order().is_empty());
}

#[test]
fn unsafe_restore_rebuild_preserves_refused_pending_and_new_births() {
    let clock = Clock::with_default_config(TickCounter::new(), 1).unwrap();
    let a = Dot::from_parts(1, 1).unwrap();
    let b = Dot::from_parts(1, 2).unwrap();
    let applied = Dot::from_parts(2, 1).unwrap();
    let refused = Dot::from_parts(2, 2).unwrap();
    let pending = Dot::from_parts(2, 3).unwrap();
    let mut text = Rhapsody::new();
    assert!(text.weave(
        a,
        Locus {
            anchor: Anchor::After(a.into()),
            rank: clock.now(0_u16)
        }
    ));
    let applied_move = Metathesis {
        target: a.into(),
        to: Locus {
            anchor: Anchor::Origin,
            rank: clock.now(0_u16),
        },
    };
    let refused_move = Metathesis {
        target: a.into(),
        to: Locus {
            anchor: Anchor::Before(a.into()),
            rank: clock.now(0_u16),
        },
    };
    let pending_move = Metathesis {
        target: Dot::from_parts(9, 1).unwrap().into(),
        to: Locus {
            anchor: Anchor::Origin,
            rank: clock.now(0_u16),
        },
    };
    let mut moves = Metatheses::new();
    assert!(moves.insert(applied, applied_move));
    assert!(moves.insert(refused, refused_move));
    assert!(moves.insert(pending, pending_move));
    let mut view = text.recension(&moves);
    assert_eq!(view.order(), [a]);
    assert_eq!(view.refused(), [refused]);
    assert_eq!(view.pending(), [pending]);

    let birth_b = Locus {
        anchor: Anchor::Before(a.into()),
        rank: clock.now(0_u16),
    };
    assert!(text.weave(b, birth_b));
    let mut removed = Metatheses::new();
    assert!(removed.insert(refused, refused_move));
    assert!(removed.insert(pending, pending_move));
    view.collate(&text, &removed);
    assert_eq!(view, text.recension(&removed));
    assert_eq!(view.refused(), [refused]);
    assert_eq!(view.pending(), [pending]);
    assert_eq!(view.locus(b), Some(birth_b));
    assert!(view.order().is_empty());
}
