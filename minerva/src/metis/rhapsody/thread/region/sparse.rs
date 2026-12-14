//! Lazy per-dot start-edge forest.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::super::super::placement::Dot;
use super::super::NIL;
use super::forest::EndpointForest;

/// Allocates nodes only for dots participating in a start edge.
#[derive(Clone, Debug)]
pub(super) struct SparseForest {
    forest: EndpointForest,
    dots: Vec<Dot>,
    free: Vec<u32>,
    index: BTreeMap<Dot, u32>,
}

impl SparseForest {
    pub(super) const fn new() -> Self {
        Self {
            forest: EndpointForest::new(),
            dots: Vec::new(),
            free: Vec::new(),
            index: BTreeMap::new(),
        }
    }

    fn ensure(&mut self, dot: Dot) -> u32 {
        if let Some(&id) = self.index.get(&dot) {
            return id;
        }
        let id = if let Some(id) = self.free.pop() {
            self.forest.reset(id);
            self.dots[id as usize] = dot;
            id
        } else {
            let id = u32::try_from(self.dots.len())
                .ok()
                .filter(|&id| id != NIL)
                .expect("the plane's live-entry ceiling bounds region endpoints");
            self.forest.push_node();
            self.dots.push(dot);
            id
        };
        let _ = self.index.insert(dot, id);
        id
    }

    pub(super) fn endpoint(&mut self, dot: Dot) -> Dot {
        match self.index.get(&dot) {
            Some(&id) => {
                let root = self.forest.root(id);
                self.dots[root as usize]
            }
            None => dot,
        }
    }

    pub(super) fn replace(&mut self, dot: Dot, child: Option<Dot>) {
        match child {
            Some(child) => {
                let child_id = self.ensure(child);
                let id = self.ensure(dot);
                self.forest.replace_parent(id, Some(child_id));
            }
            None => {
                if let Some(&id) = self.index.get(&dot) {
                    self.forest.replace_parent(id, None);
                }
            }
        }
    }

    pub(super) fn remove(&mut self, dot: Dot) {
        if let Some(id) = self.index.remove(&dot) {
            debug_assert_eq!(self.forest.root(id), id, "a sterile dot has no start child");
            self.forest.reset(id);
            self.free.push(id);
        }
    }

    #[cfg(test)]
    pub(super) fn live_nodes(&self) -> usize {
        self.index.len()
    }
}
