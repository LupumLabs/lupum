extern crate alloc;

use alloc::collections::btree_map;
use core::ops::RangeInclusive;

use super::run_set::Counters;
use super::{Dot, DotSet, StationDots};

#[cfg(test)]
mod tests;

/// Borrowed, lazy enumeration of held dots in ascending identity order.
pub struct DotSetIter<'a> {
    stations: btree_map::Iter<'a, u32, StationDots>,
    current: Option<StationIter<'a>>,
}

struct StationIter<'a> {
    station: u32,
    prefix: RangeInclusive<u64>,
    above: Counters<'a>,
}

impl<'a> DotSetIter<'a> {
    pub(super) fn new(set: &'a DotSet) -> Self {
        Self {
            stations: set.stations.iter(),
            current: None,
        }
    }
}

impl Iterator for StationIter<'_> {
    type Item = Dot;

    // `by_ref` introduces a nested mutable borrow unsupported by pinned Aeneas.
    #[allow(clippy::while_let_on_iterator)]
    fn next(&mut self) -> Option<Dot> {
        if let Some(counter) = self.prefix.next() {
            return Dot::from_parts(self.station, counter).ok();
        }
        // Canonical exception rows never contain zero; retain filter semantics.
        while let Some(counter) = self.above.next() {
            if let Ok(dot) = Dot::from_parts(self.station, counter) {
                return Some(dot);
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let upper = self
            .prefix
            .size_hint()
            .1
            .zip(self.above.size_hint().1)
            .and_then(|(prefix, above)| prefix.checked_add(above));
        (0, upper)
    }
}

impl Iterator for DotSetIter<'_> {
    type Item = Dot;

    fn next(&mut self) -> Option<Dot> {
        loop {
            if let Some(current) = &mut self.current
                && let Some(dot) = current.next()
            {
                return Some(dot);
            }
            match self.stations.next() {
                Some((&station, slot)) => {
                    self.current = Some(StationIter {
                        station,
                        prefix: 1..=slot.floor,
                        above: slot.above.counters(),
                    });
                }
                None => return None,
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.stations.len() != 0 {
            return (0, None);
        }
        self.current
            .as_ref()
            .map_or((0, Some(0)), StationIter::size_hint)
    }
}
