use super::{Field, HeldPlace, State};
use proptest::prelude::*;

fn place() -> impl Strategy<Value = HeldPlace> {
    (
        0_usize..6,
        prop::collection::vec((prop::option::of(0_usize..2), 0_usize..4), 0..4),
    )
        .prop_map(|(local, fields)| HeldPlace {
            local,
            fields: fields
                .into_iter()
                .map(|(variant, index)| Field { variant, index })
                .collect(),
        })
}

fn state() -> impl Strategy<Value = State> {
    (
        prop::collection::btree_set(place(), 0..16),
        prop::collection::vec(prop::option::of(place()), 6),
    )
        .prop_map(|(held, discriminants)| State {
            held,
            discriminants,
        })
}

fn descendant(parent: &HeldPlace, leaf: &HeldPlace) -> bool {
    parent.local == leaf.local
        && parent.fields.len() <= leaf.fields.len()
        && parent
            .fields
            .iter()
            .zip(&leaf.fields)
            .all(|(left, right)| left == right)
}

proptest! {
    #[test]
    fn joins_form_a_semilattice(left in state(), right in state(), third in state()) {
        let mut joined = left.clone();
        let changed = joined.join(&right);
        prop_assert_eq!(changed, joined != left);
        prop_assert_eq!(&joined.held, &left.held.union(&right.held).cloned().collect());
        for (local, origin) in joined.discriminants.iter().enumerate() {
            let expected = if left.discriminants[local] == right.discriminants[local] {
                &left.discriminants[local]
            } else {
                &None
            };
            prop_assert_eq!(origin, expected);
        }
        let mut reverse = right.clone();
        reverse.join(&left);
        prop_assert_eq!(&joined, &reverse);
        prop_assert!(!joined.join(&joined.clone()));

        joined.join(&third);
        let mut tail = right;
        tail.join(&third);
        let mut associated = left;
        associated.join(&tail);
        prop_assert_eq!(joined, associated);
    }

    #[test]
    fn removal_preserves_exactly_the_frame(before in state(), removed in place()) {
        let mut after = before.clone();
        after.remove(&removed);
        for leaf in &before.held {
            prop_assert_eq!(after.held.contains(leaf), !descendant(&removed, leaf));
        }
        prop_assert!(after.held.is_subset(&before.held));
        for (local, origin) in before.discriminants.iter().enumerate() {
            let overlaps = origin.as_ref().is_some_and(|source|
                descendant(&removed, source) || descendant(source, &removed));
            let expected = if local == removed.local || overlaps { &None } else { origin };
            prop_assert_eq!(&after.discriminants[local], expected);
        }
        let once = after.clone();
        after.remove(&removed);
        prop_assert_eq!(after, once);
    }
}

#[test]
fn unequal_join_lengths_preserve_the_unpaired_tail() {
    let origin = Some(HeldPlace::root(0));
    let mut longer = State {
        held: Default::default(),
        discriminants: vec![origin.clone(), origin.clone()],
    };
    let shorter = State {
        held: Default::default(),
        discriminants: vec![None],
    };
    assert!(longer.join(&shorter));
    assert_eq!(longer.discriminants, vec![None, origin]);
    let mut empty = State {
        held: Default::default(),
        discriminants: vec![],
    };
    assert!(!empty.join(&longer));
    assert!(empty.discriminants.is_empty());
}
