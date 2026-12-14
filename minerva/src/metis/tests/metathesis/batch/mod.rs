//! Forward movement batches: intermediate placement reads stay sequential,
//! refusals are inert, and final materialization equals ordinary collation.

extern crate alloc;
extern crate std;

use alloc::vec::Vec;

use crate::metis::{
    AncestryAdmissionError, AncestryQueryError, AncestryRelation, Anchor, Composer, DotSet, Locus,
    Metatheses, Metathesis, MovementBatchError, Rhapsody,
};
use proptest::prelude::*;

use super::{Moves, Text, clock, d};
use crate::metis::dot::RawDot;

fn root(text: &mut Text, rank: crate::kairos::Kairos) -> crate::metis::Dot {
    text.compose(|dot| {
        let mut delta = Rhapsody::new();
        assert!(delta.weave(
            dot,
            Locus {
                anchor: Anchor::Origin,
                rank,
            },
        ));
        (delta, DotSet::new())
    })
    .0
}

fn rank_above_recension(
    reading: &crate::metis::Recension,
    clock: &crate::kairos::Clock<crate::kairos::TickCounter>,
    anchor: Anchor,
) -> crate::kairos::Kairos {
    if let Some(child) = reading.children_of(anchor).next()
        && let Some(locus) = reading.locus(child)
    {
        clock.observe(locus.rank);
    }
    clock.now(0u16)
}

fn rank_above_batch(
    batch: &crate::metis::MovementBatch<'_>,
    clock: &crate::kairos::Clock<crate::kairos::TickCounter>,
    anchor: Anchor,
) -> crate::kairos::Kairos {
    if let Some(child) = batch.children_of(anchor).next()
        && let Some(locus) = batch.locus(child)
    {
        clock.observe(locus.rank);
    }
    clock.now(0u16)
}

fn fixture(count: usize) -> (Text, Vec<crate::metis::Dot>) {
    let mut text = Composer::new(1);
    let clock = clock(1);
    let roots = (0..count)
        .map(|_| root(&mut text, clock.now(0u16)))
        .collect();
    (text, roots)
}

fn movement_state(plays: &[(crate::metis::Dot, Metathesis)]) -> crate::metis::Dotted<Metatheses> {
    let mut record = Metatheses::new();
    let mut context = DotSet::new();
    for &(witness, testimony) in plays {
        assert!(record.insert(witness, testimony));
        let _ = context.insert(witness);
    }
    crate::metis::Dotted::try_new(record, context).unwrap()
}

fn move_roots_sequentially(
    text: &Text,
    roots: &[crate::metis::Dot],
) -> (Moves, crate::metis::Recension, Vec<Anchor>) {
    let mut moves = Composer::new(2);
    let clock = clock(2);
    let mut reading = text.state().store().recension(moves.state().store());
    let pivot = roots[0];
    let mut anchors = Vec::new();
    for &target in &roots[1..] {
        let anchor = reading.anchor_for_visual_insert(Some(pivot.into()));
        let rank = rank_above_recension(&reading, &clock, anchor);
        let _ = moves.compose_super(
            |dot| {
                Metatheses::singleton(
                    dot,
                    crate::metis::Metathesis {
                        target: target.into(),
                        to: Locus { anchor, rank },
                    },
                )
            },
            |held| held.moves_of(target.into()),
        );
        reading.collate(text.state().store(), moves.state().store());
        anchors.push(anchor);
    }
    (moves, reading, anchors)
}

fn move_roots_in_batch(
    text: &Text,
    roots: &[crate::metis::Dot],
) -> (Moves, crate::metis::Recension, Vec<Anchor>) {
    let mut moves = Composer::new(2);
    let clock = clock(2);
    let mut reading = text.state().store().recension(moves.state().store());
    let pivot = roots[0];
    let mut anchors = Vec::new();
    reading
        .with_movement_batch(text.state().store(), &mut moves, |batch| {
            for &target in &roots[1..] {
                let anchor = batch.anchor_for_visual_insert(Some(pivot.into()));
                let rank = rank_above_batch(batch, &clock, anchor);
                let _ = batch
                    .move_to(target.into(), Locus { anchor, rank })
                    .expect("distinct placed roots admit a forward move");
                anchors.push(anchor);
            }
        })
        .expect("the fixture is fully placed");
    (moves, reading, anchors)
}

mod basic;
mod lifecycle;
mod properties;
mod supersession;

#[cfg(feature = "timing")]
mod instrumentation;
