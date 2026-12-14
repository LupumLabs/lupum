//! Total edit-shape construction for the longevity workload.

use minerva::kairos::{Clock, Kairos, TickCounter};
use minerva::metis::{Dot, DotSet, Dotted, Locus, Rhapsody};

use super::Text;

/// Builds one tail-weave delta using the editor's rank discipline.
pub(super) fn tail_weave_delta(
    plane: &Rhapsody,
    clock: &Clock<TickCounter>,
    dot: Dot,
) -> (Text, Kairos) {
    let after = plane.order_walk_rev().next();
    let anchor = plane.anchor_for_visual_insert(after.map(Into::into));
    let top = plane
        .children_of(anchor)
        .next()
        .and_then(|child| plane.locus(child))
        .map(|locus| locus.rank);
    if let Some(rank) = top {
        clock.observe(rank);
    }
    let rank = clock.now(0u16);
    let mut delta = Rhapsody::new();
    assert!(delta.weave(dot, Locus { anchor, rank }));
    (Text::from_store(delta), rank)
}

/// Selects at most `width` visible dots while excluding in-flight removals.
pub(super) fn burst_targets(
    plane: &Rhapsody,
    width: usize,
    tail_burst: bool,
    random: usize,
    excluded: &[Dot],
) -> Vec<Dot> {
    let len = plane.order_len();
    if len == 0 {
        return Vec::new();
    }
    if tail_burst {
        return plane
            .order_walk_rev()
            .filter(|dot| !excluded.contains(dot))
            .take(width)
            .collect();
    }
    let start = random % len;
    let mut targets = Vec::with_capacity(width);
    for step in 0..len {
        if targets.len() == width {
            break;
        }
        if let Some(dot) = plane.order_at((start + step) % len)
            && !excluded.contains(&dot)
            && !targets.contains(&dot)
        {
            targets.push(dot);
        }
    }
    targets
}

/// Builds a born-dead marker beside the superseded targets.
pub(super) fn removal_delta(marker: Dot, targets: &[Dot]) -> Text {
    let mut context = DotSet::new();
    let _ = context.insert(marker);
    for &dot in targets {
        let _ = context.insert(dot);
    }
    Dotted::from_context(context)
}
