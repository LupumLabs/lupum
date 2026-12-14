//! One replacement with a receipt borrowing the actual updated cell.

use vav::cell::Replace;

/// The previous value and an immutable borrow of the actual updated cell.
///
/// The borrow prevents replacing the cell while the receipt is used. It is a
/// live observation; interior mutability is not frozen. Keeping the previous
/// value avoids invoking its destructor during the replacement.
///
/// ```compile_fail
/// use vav::cell::Replace;
/// let mut target = 1_u8;
/// let receipt = vave::cell::replace(Replace::new(2), &mut target);
/// target = 3;
/// assert_eq!(*receipt.current(), 2);
/// ```
#[derive(Debug)]
#[must_use = "replacement has occurred; retain or explicitly release its receipt"]
pub struct Replaced<'cell, T> {
    previous: T,
    current: &'cell T,
}

impl<T> Replaced<'_, T> {
    /// The value moved out of the target.
    pub const fn previous(&self) -> &T {
        &self.previous
    }

    /// The actual target after the write, protected by this receipt's borrow.
    pub const fn current(&self) -> &T {
        self.current
    }
}

/// Replace exactly the borrowed target and return its before/after evidence.
///
/// The command grants no target access. The caller supplies that capability as
/// an exclusive borrow. This operation neither allocates nor drops either value.
pub fn replace<T>(command: Replace<T>, target: &mut T) -> Replaced<'_, T> {
    let previous = core::mem::replace(target, command.into_value());
    Replaced {
        previous,
        current: target,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receipt_borrows_the_updated_target_and_retains_the_previous_value() {
        let mut target = String::from("before");
        let witness = &raw const target;
        let receipt = replace(Replace::new(String::from("after")), &mut target);
        assert_eq!(receipt.previous(), "before");
        assert_eq!(receipt.current(), "after");
        assert!(core::ptr::eq(receipt.current(), witness));
        drop(receipt);
        assert_eq!(target, "after");
    }

    #[test]
    fn interior_mutability_is_a_live_observation() {
        let mut target = std::cell::Cell::new(1);
        let receipt = replace(Replace::new(std::cell::Cell::new(2)), &mut target);
        receipt.current().set(3);
        assert_eq!(receipt.current().get(), 3);
        assert_eq!(receipt.previous().get(), 1);
    }

    #[test]
    fn replacement_does_not_drop_values_or_touch_a_frame() {
        use std::cell::Cell;
        struct Tracked<'a>(&'a Cell<usize>);
        impl Drop for Tracked<'_> {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let drops = Cell::new(0);
        let mut target = Tracked(&drops);
        let frame = String::from("untouched");
        let receipt = replace(Replace::new(Tracked(&drops)), &mut target);
        assert_eq!(drops.get(), 0);
        assert_eq!(frame, "untouched");
        drop(receipt);
        assert_eq!(drops.get(), 1);
        drop(target);
        assert_eq!(drops.get(), 2);
    }
}
