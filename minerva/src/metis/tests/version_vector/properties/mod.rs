mod bounds;
extern crate alloc;

use alloc::vec::Vec;

use proptest::prelude::*;

mod difference;
mod lattice;
mod order;
mod preservation;
mod restriction;

/// Sub-rosters over (and slightly past) the generation domain, duplicates
/// included, so restriction meets covered, uncovered, and repeated stations.
fn arb_roster() -> impl Strategy<Value = Vec<u32>> {
    prop::collection::vec(0u32..8, 0..8)
}
