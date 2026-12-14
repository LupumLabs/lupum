use alloc::rc::Rc;
use core::cell::Cell;

use proptest::prelude::*;

use super::*;

fn dot(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).unwrap()
}

fn covered() -> impl Strategy<Value = (DotSet, DotFun<u8>)> {
    prop::collection::vec(((0u32..4, 1u64..16), prop::option::of(any::<u8>())), 0..48).prop_map(
        |seed| {
            let mut context = DotSet::new();
            let mut store = DotFun::new();
            for ((station, counter), value) in seed {
                let dot = dot(station, counter);
                let _ = context.insert(dot);
                if let Some(value) = value {
                    let _ = store.insert(dot, value);
                }
            }
            (context, store)
        },
    )
}

proptest! {
    #[test]
    fn in_place_matches_pure_on_covered_pairs(
        (self_context, mut mine) in covered(),
        (other_context, theirs) in covered(),
    ) {
        // Independent payloads also exercise keep-self on disagreeing
        // collisions, even though such values violate the honest basis.
        let pure = mine.causal_merge(&self_context, &theirs, &other_context);
        mine.causal_merge_from(&self_context, &theirs, &other_context);
        prop_assert_eq!(mine, pure);
    }
}

#[test]
fn collisions_keep_self_and_context_only_removals_do_not_resurrect() {
    let shared = dot(1, 1);
    let dropped = dot(1, 2);
    let unseen = dot(2, 1);
    let mut mine = DotFun::singleton(shared, 10);
    let _ = mine.insert(dropped, 20);
    let self_context = mine.support();
    let mut theirs = DotFun::singleton(shared, 99);
    let _ = theirs.insert(unseen, 30);
    let mut other_context = theirs.support();
    let _ = other_context.insert(dropped);

    mine.causal_merge_from(&self_context, &theirs, &other_context);
    assert_eq!(mine.get(shared), Some(&10));
    assert_eq!(mine.get(dropped), None);
    assert_eq!(mine.get(unseen), Some(&30));

    let context = self_context.merge(&other_context);
    mine.causal_merge_from(&context, &DotFun::new(), &context);
    assert!(mine.is_bottom());
    // Reordered, repeated old deliveries remain removed.
    for stale in [&theirs, &DotFun::singleton(dropped, 20), &theirs] {
        mine.causal_merge_from(&context, stale, &stale.support());
        assert!(mine.is_bottom());
    }
}

struct Counted {
    value: u64,
    clones: Rc<Cell<usize>>,
}

impl Counted {
    fn new(value: u64, clones: &Rc<Cell<usize>>) -> Self {
        Self {
            value,
            clones: Rc::clone(clones),
        }
    }
}

impl Clone for Counted {
    fn clone(&self) -> Self {
        self.clones.set(self.clones.get() + 1);
        Self::new(self.value, &self.clones)
    }
}

#[test]
fn only_new_surviving_payloads_are_cloned_at_any_held_size() {
    for held in [1u64, 64, 1_024] {
        let retained = Rc::new(Cell::new(0));
        let incoming = Rc::new(Cell::new(0));
        let rejected = Rc::new(Cell::new(0));
        let mut mine = DotFun::new();
        for counter in 1..=held {
            let _ = mine.insert(dot(1, counter), Counted::new(counter, &retained));
        }
        let mut self_context = mine.support();
        let dropped_here = dot(3, 1);
        let _ = self_context.insert(dropped_here);
        let fresh = dot(2, 1);
        let mut theirs = DotFun::singleton(dot(1, 1), Counted::new(99, &rejected));
        let _ = theirs.insert(fresh, Counted::new(42, &incoming));
        let _ = theirs.insert(dropped_here, Counted::new(77, &rejected));
        let mut other_context = theirs.support();
        if held > 1 {
            let _ = other_context.insert(dot(1, held));
        }

        mine.causal_merge_from(&self_context, &theirs, &other_context);
        assert_eq!(retained.get(), 0);
        assert_eq!(rejected.get(), 0);
        assert_eq!(incoming.get(), 1);
        assert_eq!(mine.get(dot(1, 1)).unwrap().value, 1);
        assert_eq!(mine.get(fresh).unwrap().value, 42);
        assert!(mine.get(dropped_here).is_none());
        if held > 1 {
            assert!(mine.get(dot(1, held)).is_none());
        }

        let context = self_context.merge(&other_context);
        mine.causal_merge_from(&context, &theirs, &other_context);
        assert_eq!(incoming.get(), 1, "duplicate delivery must not reclone");
        mine.causal_merge_from(&context, &DotFun::new(), &context);
        mine.causal_merge_from(&context, &theirs, &other_context);
        assert!(mine.is_bottom());
        assert_eq!(retained.get(), 0);
        assert_eq!(rejected.get(), 0);
        assert_eq!(incoming.get(), 1);
    }
}
