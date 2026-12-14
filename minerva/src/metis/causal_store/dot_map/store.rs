extern crate alloc;

use alloc::collections::{BTreeMap, BTreeSet};

use crate::metis::{Dot, DotSet};

use super::super::DotStore;
use super::DotMap;

impl<K: Ord + Clone, S: DotStore> DotStore for DotMap<K, S> {
    fn dots(&self) -> impl Iterator<Item = Dot> + '_ {
        self.entries.values().flat_map(DotStore::dots)
    }

    fn is_bottom(&self) -> bool {
        self.entries.is_empty()
    }

    fn causal_merge(&self, self_context: &DotSet, other: &Self, other_context: &DotSet) -> Self {
        let bottom = S::default();
        let mut entries = BTreeMap::new();
        for (key, mine) in &self.entries {
            let theirs = other.entries.get(key).unwrap_or(&bottom);
            let joined = mine.causal_merge(self_context, theirs, other_context);
            if !joined.is_bottom() {
                let _ = entries.insert(key.clone(), joined);
            }
        }
        for (key, theirs) in &other.entries {
            if self.entries.contains_key(key) {
                continue;
            }
            let joined = bottom.causal_merge(self_context, theirs, other_context);
            if !joined.is_bottom() {
                let _ = entries.insert(key.clone(), joined);
            }
        }
        Self { entries }
    }

    fn causal_merge_from(&mut self, self_context: &DotSet, other: &Self, other_context: &DotSet) {
        let bottom = S::default();
        // Fold incoming keys first so every originally held child is merged
        // exactly once, even when that merge leaves it bottom. Retained keys
        // stay owned here; only a surviving new key needs cloning.
        for (key, theirs) in &other.entries {
            if let Some(mine) = self.entries.get_mut(key) {
                mine.causal_merge_from(self_context, theirs, other_context);
            } else {
                let mut joined = S::default();
                joined.causal_merge_from(self_context, theirs, other_context);
                if !joined.is_bottom() {
                    let _ = self.entries.insert(key.clone(), joined);
                }
            }
        }
        // The incoming context can remove dots under keys absent from its
        // store, so this pass must still visit every held key. Children see
        // the original pair contexts, and bottom keys leave canonically.
        self.entries.retain(|key, mine| {
            if !other.entries.contains_key(key) {
                mine.causal_merge_from(self_context, &bottom, other_context);
            }
            !mine.is_bottom()
        });
    }

    fn restrict(&self, roster: impl IntoIterator<Item = u32>) -> Self {
        let roster: BTreeSet<u32> = roster.into_iter().collect();
        let entries = self
            .entries
            .iter()
            .filter_map(|(key, store)| {
                let kept = store.restrict(roster.iter().copied());
                (!kept.is_bottom()).then(|| (key.clone(), kept))
            })
            .collect();
        Self { entries }
    }

    fn novel_to(&self, context: &DotSet) -> Self {
        // Per key the nested novelty, dropping keys left bottom (canonical
        // form): the same context vouches for every level.
        let entries = self
            .entries
            .iter()
            .filter_map(|(key, store)| {
                let novel = store.novel_to(context);
                (!novel.is_bottom()).then(|| (key.clone(), novel))
            })
            .collect();
        Self { entries }
    }

    fn novel_to_witnessed(&self, context: &DotSet, recording: &DotSet) -> Self {
        // The witness threads through unchanged: a dot lives under one key
        // only (the insertion-enforced disjointness), so the flat witness
        // vouches for every level exactly as the flat context does.
        let entries = self
            .entries
            .iter()
            .filter_map(|(key, store)| {
                let novel = store.novel_to_witnessed(context, recording);
                (!novel.is_bottom()).then(|| (key.clone(), novel))
            })
            .collect();
        Self { entries }
    }
}

#[cfg(test)]
mod tests;
