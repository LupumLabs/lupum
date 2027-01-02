//! Stream counters describe only complete, accepted records.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Position {
    pub(crate) ended: u64,
    pub(crate) start: u64,
}

impl Position {
    pub(crate) const fn first() -> Self {
        Self { ended: 0, start: 0 }
    }

    pub(crate) const fn number(self) -> u64 {
        self.ended.saturating_add(1)
    }

    pub(crate) const fn after(self, width: usize) -> Self {
        Self {
            ended: self.number(),
            start: self.start.saturating_add(width as u64),
        }
    }

    pub(crate) const fn after_line(self, bytes: usize) -> Self {
        // A Rust slice always leaves room for its newline in usize.
        self.after(bytes + 1)
    }
}
