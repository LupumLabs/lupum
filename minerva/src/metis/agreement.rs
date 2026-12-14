extern crate alloc;

use alloc::collections::{BTreeMap, btree_map::Entry};

use super::{Dot, DotFun};

/// The least dot assigned unequal values across any of the observed stores.
///
/// Observe the original stores before merging them. A causal merge can discard
/// a binding on removal or keep only one competing payload. This read checks live
/// assignments only. It says nothing about origin, authorization or older writes.
///
/// Each observation borrows its payloads. Equality must stay stable throughout
/// the audit. The summary retains at most one reference per distinct dot
/// strictly below the first conflict, or per dot if there is no conflict.
///
/// ```
/// use minerva::metis::{Dot, DotAgreement, DotFun};
///
/// let dot = Dot::from_parts(1, 1).unwrap();
/// let a = DotFun::singleton(dot, 3);
/// let b = DotFun::singleton(dot, 5);
/// let mut audit = DotAgreement::new();
/// audit.observe(&a);
/// audit.observe(&b);
/// assert_eq!(audit.first_conflict(), Some(dot));
/// ```
pub struct DotAgreement<'a, V> {
    state: Prefix<&'a V>,
}

struct Prefix<V> {
    agreed: BTreeMap<Dot, V>,
    first: Option<Dot>,
}

impl<V> Default for DotAgreement<'_, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> DotAgreement<'_, V> {
    /// No assignments and no conflicts.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            state: Prefix {
                agreed: BTreeMap::new(),
                first: None,
            },
        }
    }

    /// The first conflicting identity in ascending dot order, if any.
    #[must_use]
    pub const fn first_conflict(&self) -> Option<Dot> {
        self.state.first
    }
}

impl<'a, V: Eq> DotAgreement<'a, V> {
    /// Include the live bindings of one store. Repetition has no effect.
    pub fn observe(&mut self, store: &'a DotFun<V>) {
        for (dot, value) in store {
            if !self.state.step(dot, value) {
                return;
            }
        }
    }

    /// Include another batch, including conflicts between the two batches.
    /// Batch boundaries, grouping and order do not affect the answer.
    pub fn combine(&mut self, other: &Self) {
        self.state.combine(&other.state);
    }
}

// Keep the lifetime on the public handle. The scan only needs equality,
// and combining two summaries copies references, never payloads.
impl<V: Eq> Prefix<V> {
    fn blocked(&self, dot: Dot) -> bool {
        matches!(self.first, Some(first) if first <= dot)
    }

    // Both callers have established that this moves the bound earlier.
    fn truncate(&mut self, dot: Dot) {
        self.first = Some(dot);
        drop(self.agreed.split_off(&dot));
    }

    fn combine(&mut self, other: &Self)
    where
        V: Copy,
    {
        if let Some(first) = other.first
            && !self.blocked(first)
        {
            self.truncate(first);
        }
        for (&dot, &value) in &other.agreed {
            if !self.step(dot, value) {
                return;
            }
        }
    }

    // Both iterators are ascending. Stop as soon as no later binding
    // can improve the first conflict.
    fn step(&mut self, dot: Dot, value: V) -> bool {
        if self.blocked(dot) {
            return false;
        }
        match self.agreed.entry(dot) {
            Entry::Vacant(slot) => {
                let _ = slot.insert(value);
                true
            }
            Entry::Occupied(slot) => {
                if *slot.get() == value {
                    true
                } else {
                    self.truncate(dot);
                    false
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_earlier_conflict_releases_the_entire_suffix() {
        let dots = [1, 2, 3, 4, 5].map(|i| Dot::from_parts(1, i).unwrap());
        let mut initial = DotFun::new();
        for dot in dots {
            assert!(initial.insert(dot, 0));
        }
        let local = DotFun::singleton(dots[3], 1);
        let peer = [0, 1].map(|value| DotFun::singleton(dots[2], value));
        let cross = DotFun::singleton(dots[1], 1);
        let mut summary = DotAgreement::new();
        summary.observe(&initial);
        summary.observe(&local);
        assert!(summary.state.agreed.keys().eq(&dots[..3]));

        let mut batch = DotAgreement::new();
        for store in &peer {
            batch.observe(store);
        }
        summary.combine(&batch);
        assert!(summary.state.agreed.keys().eq(&dots[..2]));

        let mut earlier = DotAgreement::new();
        earlier.observe(&cross);
        summary.combine(&earlier);
        summary.observe(&initial);
        assert_eq!(summary.first_conflict(), Some(dots[1]));
        assert!(summary.state.agreed.keys().eq(&dots[..1]));
    }
}
