//! Example tests for the spot store: deterministic scripts, each pinning one
//! documented behavior. The delta builders here compose bottom-up, the way a
//! caller assembles a write delta (build the kid, insert it into a page
//! fragment, hand the fragment to [`Composer::compose`]).

use crate::metis::{Anchor, Dot, DotSet, Dotted, Kind, Locus};

use super::{Author, TestSpot, rank};

mod construction;
mod depth;
mod dissolution;
mod kinds;
mod reassignment;

/// A one-write block delta: `kind` tagged under `dot`, nothing else.
fn tag_block(dot: Dot, kind: Kind) -> TestSpot {
    let mut block = TestSpot::new();
    assert!(block.write_tag(dot, kind));
    block
}

/// A one-write block delta: `value` registered under `dot`.
fn reg_block(dot: Dot, value: &'static str) -> TestSpot {
    let mut block = TestSpot::new();
    assert!(block.write_register(dot, value));
    block
}

/// A one-write block delta: `dot` woven at the origin with rank `n`.
fn seq_block(dot: Dot, n: u64) -> TestSpot {
    let mut block = TestSpot::new();
    assert!(block.weave(
        dot,
        Locus {
            anchor: Anchor::Origin,
            rank: rank(n),
        }
    ));
    block
}

/// A page delta: `block` under `key`, nothing else.
fn page_with(key: u8, block: TestSpot) -> TestSpot {
    let mut page = TestSpot::new();
    assert!(page.insert_kid(key, block));
    page
}

/// One anti-entropy step: ship `to` exactly what it is owed and absorb it.
fn sync(from: &Author, to: &mut Author) {
    let delta = from.owed_to(to.state().context());
    let _ = to.absorb(crate::metis::Vouched::trust(from.station(), &delta));
}

/// A pure-add write through the facade: build the delta store off the minted
/// dot, supersede nothing, return the delta for shipping.
fn add(author: &mut Author, build: impl FnOnce(Dot) -> TestSpot) -> Dotted<TestSpot> {
    let (_, delta) = author.compose(|dot| (build(dot), DotSet::new()));
    delta
}
