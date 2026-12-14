extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use super::super::super::super::metathesis::{Metatheses, Metathesis};
use super::super::super::placement::Dot;

pub(super) struct RecordDiff {
    arrived: Vec<(Dot, Metathesis)>,
    departed: BTreeSet<Dot>,
}

impl RecordDiff {
    /// Compares presence and content. Reusing a witness with another payload
    /// is a departure followed by an arrival.
    pub(super) fn between(folded: &BTreeMap<Dot, Metathesis>, moves: &Metatheses) -> Self {
        let mut arrived = Vec::new();
        let mut departed = BTreeSet::new();
        let mut held = folded.iter().peekable();
        let mut live = moves.iter().peekable();
        loop {
            match (held.peek(), live.peek().copied()) {
                (Some(&(&h, held_testimony)), Some((l, testimony))) => match h.cmp(&l) {
                    core::cmp::Ordering::Less => {
                        let _ = departed.insert(h);
                        let _ = held.next();
                    }
                    core::cmp::Ordering::Greater => {
                        arrived.push((l, *testimony));
                        let _ = live.next();
                    }
                    core::cmp::Ordering::Equal => {
                        if held_testimony != testimony {
                            let _ = departed.insert(h);
                            arrived.push((l, *testimony));
                        }
                        let _ = held.next();
                        let _ = live.next();
                    }
                },
                (Some(&(&h, _)), None) => {
                    let _ = departed.insert(h);
                    let _ = held.next();
                }
                (None, Some((l, testimony))) => {
                    arrived.push((l, *testimony));
                    let _ = live.next();
                }
                (None, None) => break,
            }
        }
        Self { arrived, departed }
    }

    pub(super) fn into_parts(self) -> (Vec<(Dot, Metathesis)>, BTreeSet<Dot>) {
        (self.arrived, self.departed)
    }
}
