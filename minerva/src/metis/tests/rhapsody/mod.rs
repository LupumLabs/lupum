extern crate alloc;

use alloc::collections::BTreeSet;

use crate::metis::dot::RawDot;
use crate::metis::{Anchor, Dot, DotSet, Locus, Rhapsody};

mod examples;
mod properties;

/// A dot literal, for tests that spell an identity by hand. Panics on the
/// non-dot counter zero, which no test in this tree means to name.
fn d(station: u32, counter: u64) -> crate::metis::Dot {
    crate::metis::Dot::from_parts(station, counter).expect("a test literal names a real dot")
}

/// The contract form of the visual-insert anchor: the `Before`-chain descent,
/// one child read per step.
fn chain_walk_anchor<I: Iterator<Item = Dot>>(
    children: impl Fn(Anchor) -> I,
    after: Option<RawDot>,
) -> Anchor {
    let base = after.map_or(Anchor::Origin, Anchor::After);
    let Some(mut successor) = children(base).next() else {
        return base;
    };
    while let Some(next) = children(Anchor::Before(successor.into())).last() {
        successor = next;
    }
    Anchor::Before(successor.into())
}

/// Checks a view's visual-insert anchor against the chain walk at the document
/// start, every woven dot, every coordinate a locus is anchored on (woven or
/// not), and coordinates nothing names.
pub(in crate::metis::tests) fn check_visual_anchors<I: Iterator<Item = Dot>>(
    woven: &DotSet,
    locus: impl Fn(Dot) -> Option<Locus>,
    children: impl Fn(Anchor) -> I,
    anchor: impl Fn(Option<RawDot>) -> Anchor,
) {
    let mut carets = BTreeSet::from([
        None,
        Some(RawDot::new(1, 0)),
        Some(RawDot::new(u32::MAX, u64::MAX)),
    ]);
    for dot in woven.dots() {
        let _ = carets.insert(Some(dot.into()));
        let _ = carets.insert(locus(dot).and_then(|locus| locus.anchor.dot()));
    }
    for after in carets {
        assert_eq!(
            anchor(after),
            chain_walk_anchor(&children, after),
            "the visual anchor after {after:?} leaves the chain walk"
        );
    }
}

/// [`check_visual_anchors`] over a store.
fn check_store_visual_anchors(store: &Rhapsody) {
    check_visual_anchors(
        store.woven(),
        |dot| store.locus(dot),
        |anchor| store.children_of(anchor),
        |after| store.anchor_for_visual_insert(after),
    );
}
