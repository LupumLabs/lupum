//! Removal-heavy Rhapsody workloads and retirement witnesses.

use alloc::vec::Vec;

use minerva::metis::{Dot, DotSet, Dotted, Retired, Rhapsody};

use super::{Typist, d, woven_state};

/// A deleted unbranched chain beside the witness that permits its condensation.
#[must_use]
pub fn condense_fixture(dead: usize) -> (Dotted<Rhapsody>, Retired) {
    let mut typist = Typist::new(1);
    let mut caret: Option<Dot> = None;
    for _ in 0..4 {
        caret = Some(typist.insert_visual(caret));
    }

    // The live prefix precedes the dead chain, so condensation stops at the
    // survivor after excising exactly the sterile suffix.
    let mut dead_dots = Vec::with_capacity(dead);
    for _ in 0..dead {
        let dot = typist.insert_visual(caret);
        caret = Some(dot);
        dead_dots.push(dot);
    }
    let mut superseded = DotSet::new();
    for &dot in &dead_dots {
        let _ = superseded.insert(dot);
    }
    let _ = typist.retract(superseded.clone());

    let retired = Retired::trust(superseded);
    let state = typist.state().clone();
    let mut probe = state.store().clone();
    assert_eq!(
        probe.condense(&retired),
        dead,
        "fixture: full-chain excision"
    );
    (state, retired)
}

/// A document with every other visible dot removed.
///
/// The visible plane has a punched floor and exception-heavy possession while
/// the woven plane remains floor-compact.
#[must_use]
pub fn churned_state(n: usize) -> Dotted<Rhapsody> {
    let mut typist = Typist::adopt_state(1, woven_state(1, n));
    let mut superseded = DotSet::new();
    for index in (1..=n as u64).step_by(2) {
        let _ = superseded.insert(d(1, index));
    }
    let _ = typist.retract(superseded);
    let state = typist.state().clone();
    assert_eq!(
        state.store().visible_len(),
        n / 2,
        "fixture: every other element deleted"
    );
    state
}

/// A full document and the state after retracting its middle half in one step.
#[must_use]
pub fn bulk_retract_pair(n: usize) -> (Rhapsody, Rhapsody) {
    let mut typist = Typist::new(1);
    let mut caret: Option<Dot> = None;
    let mut dots = Vec::with_capacity(n);
    for _ in 0..n {
        let dot = typist.insert_visual(caret);
        caret = Some(dot);
        dots.push(dot);
    }
    let full = typist.state().store().clone();
    let mut superseded = DotSet::new();
    for &dot in &dots[n / 4..3 * n / 4] {
        let _ = superseded.insert(dot);
    }
    let _ = typist.retract(superseded);
    let retracted = typist.state().store().clone();
    assert_eq!(
        retracted.visible_len(),
        n / 2,
        "fixture: the middle half retired"
    );
    (full, retracted)
}
