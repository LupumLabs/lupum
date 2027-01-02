//! Constructor budgets. Every use of a shared child counts as a new subtree.

pub(super) const MAX_PATHS: u32 = 256;

#[derive(Clone, Copy, Debug)]
pub(super) struct Limits {
    depth: u8,
    wrappers: u8,
    pub(super) paths: u32,
    nodes: u16,
}

impl Limits {
    pub(super) const LEAF: Self = Self {
        depth: 0,
        wrappers: 0,
        paths: 1,
        nodes: 1,
    };

    pub(super) const fn record() -> Self {
        Self {
            wrappers: 1,
            ..Self::LEAF
        }
    }

    pub(super) const fn tagged() -> Self {
        Self {
            paths: 0,
            ..Self::LEAF
        }
    }

    // Both operands have already passed their limits. The largest intermediate
    // path count is 256 * 256 and the largest node count is 1024 + 1024.
    const fn include(&mut self, child: Self, paths: u32) {
        let nodes = self.nodes + child.nodes;
        let height = child.wrappers + 1;
        let wrappers = if height > self.wrappers {
            height
        } else {
            self.wrappers
        };
        let depth = if child.depth > self.depth {
            child.depth
        } else {
            self.depth
        };
        assert!(nodes <= 1024, "too many fields");
        assert!(wrappers <= 32, "too many nested shapes");
        assert!(paths <= MAX_PATHS, "too many tag combinations");
        self.nodes = nodes;
        self.wrappers = wrappers;
        self.paths = paths;
        self.depth = depth;
    }

    pub(super) const fn field(&mut self, child: Self) {
        self.include(child, self.paths * child.paths);
    }

    pub(super) const fn case(&mut self, child: Self) {
        self.include(child, self.paths + child.paths);
    }

    #[inline]
    pub(super) const fn frame(self) -> Self {
        let mut next = Self::LEAF;
        next.include(self, self.paths);
        next.depth += 1;
        assert!(next.depth <= 16, "too many nested frames");
        next
    }
}
