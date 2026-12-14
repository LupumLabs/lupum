//! Dynamic endpoint forest.

extern crate alloc;

use alloc::vec::Vec;

use super::super::NIL;

/// One node in a rooted link-cut forest.
#[derive(Clone, Copy, Debug)]
struct LinkNode {
    left: u32,
    right: u32,
    parent: u32,
}

impl LinkNode {
    const EMPTY: Self = Self {
        left: NIL,
        right: NIL,
        parent: NIL,
    };
}

/// A rooted forest with logarithmic-amortized endpoint and edge updates.
#[derive(Clone, Debug, Default)]
pub(super) struct EndpointForest {
    nodes: Vec<LinkNode>,
}

impl EndpointForest {
    pub(super) const fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    pub(super) fn push_node(&mut self) {
        self.nodes.push(LinkNode::EMPTY);
    }

    pub(super) fn reset(&mut self, id: u32) {
        self.nodes[id as usize] = LinkNode::EMPTY;
    }

    fn is_aux_root(&self, id: u32) -> bool {
        let parent = self.nodes[id as usize].parent;
        parent == NIL
            || (self.nodes[parent as usize].left != id && self.nodes[parent as usize].right != id)
    }

    fn rotate(&mut self, id: u32) {
        let parent = self.nodes[id as usize].parent;
        let grand = self.nodes[parent as usize].parent;
        let parent_is_aux_root = self.is_aux_root(parent);
        if self.nodes[parent as usize].left == id {
            let middle = self.nodes[id as usize].right;
            self.nodes[parent as usize].left = middle;
            if middle != NIL {
                self.nodes[middle as usize].parent = parent;
            }
            self.nodes[id as usize].right = parent;
        } else {
            debug_assert_eq!(self.nodes[parent as usize].right, id);
            let middle = self.nodes[id as usize].left;
            self.nodes[parent as usize].right = middle;
            if middle != NIL {
                self.nodes[middle as usize].parent = parent;
            }
            self.nodes[id as usize].left = parent;
        }
        self.nodes[parent as usize].parent = id;
        self.nodes[id as usize].parent = grand;
        if !parent_is_aux_root {
            if self.nodes[grand as usize].left == parent {
                self.nodes[grand as usize].left = id;
            } else {
                debug_assert_eq!(self.nodes[grand as usize].right, parent);
                self.nodes[grand as usize].right = id;
            }
        }
    }

    fn splay(&mut self, id: u32) {
        while !self.is_aux_root(id) {
            let parent = self.nodes[id as usize].parent;
            if !self.is_aux_root(parent) {
                let grand = self.nodes[parent as usize].parent;
                let id_is_left = self.nodes[parent as usize].left == id;
                let parent_is_left = self.nodes[grand as usize].left == parent;
                if id_is_left == parent_is_left {
                    self.rotate(parent);
                } else {
                    self.rotate(id);
                }
            }
            self.rotate(id);
        }
    }

    fn access(&mut self, id: u32) {
        let mut current = id;
        let mut last = NIL;
        while current != NIL {
            self.splay(current);
            let path_parent = self.nodes[current as usize].parent;
            self.nodes[current as usize].right = last;
            if last != NIL {
                self.nodes[last as usize].parent = current;
            }
            last = current;
            current = path_parent;
        }
        self.splay(id);
    }

    pub(super) fn root(&mut self, id: u32) -> u32 {
        self.access(id);
        let mut root = id;
        while self.nodes[root as usize].left != NIL {
            root = self.nodes[root as usize].left;
        }
        self.splay(root);
        root
    }

    pub(super) fn replace_parent(&mut self, id: u32, parent: Option<u32>) {
        self.access(id);
        let old_path = self.nodes[id as usize].left;
        if old_path != NIL {
            self.nodes[id as usize].left = NIL;
            self.nodes[old_path as usize].parent = NIL;
        }
        if let Some(parent) = parent {
            #[cfg(debug_assertions)]
            {
                assert_eq!(self.root(id), id, "the replaced node is a component root");
                assert_ne!(self.root(parent), id, "region links stay acyclic");
            }
            self.nodes[id as usize].parent = parent;
        }
    }

    /// Returns the represented parent, or `NIL` at a component root.
    pub(super) fn represented_parent(&mut self, id: u32) -> u32 {
        self.access(id);
        let mut node = self.nodes[id as usize].left;
        if node == NIL {
            return NIL;
        }
        while self.nodes[node as usize].right != NIL {
            node = self.nodes[node as usize].right;
        }
        self.splay(node);
        node
    }
}
