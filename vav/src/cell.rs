//! An inert request to replace one exclusively borrowed value.

/// A value-preserving replacement command. Construction performs no mutation.
#[derive(Debug, PartialEq, Eq)]
pub struct Replace<T> {
    value: T,
}

impl<T> Replace<T> {
    /// Own the exact value to install when an executor supplies a target.
    pub const fn new(value: T) -> Self {
        Self { value }
    }

    /// Recover an unexecuted command's value.
    pub fn into_value(self) -> T {
        self.value
    }
}
