#![allow(dead_code)]

extern crate self as vav;

#[path = "../../vav/src/cell.rs"]
pub mod cell;
#[path = "../../vave/src/cell.rs"]
pub mod execution;

pub fn replace<T>(value: T, target: &mut T) -> execution::Replaced<'_, T> {
    execution::replace(cell::Replace::new(value), target)
}

pub fn observed(value: u64, target: &mut u64) -> (u64, u64) {
    let receipt = replace(value, target);
    (*receipt.previous(), *receipt.current())
}

pub fn framed<T, F>(value: T, target: &mut (T, F)) -> execution::Replaced<'_, T> {
    replace(value, &mut target.0)
}

pub fn left_then_right<L, R>(
    left: L,
    right: R,
    target: &mut (L, R),
) -> (execution::Replaced<'_, L>, execution::Replaced<'_, R>) {
    let left = replace(left, &mut target.0);
    let right = replace(right, &mut target.1);
    (left, right)
}

pub fn right_then_left<L, R>(
    left: L,
    right: R,
    target: &mut (L, R),
) -> (execution::Replaced<'_, L>, execution::Replaced<'_, R>) {
    let right = replace(right, &mut target.1);
    let left = replace(left, &mut target.0);
    (left, right)
}

pub fn framed_pair<L, R, F>(
    reverse: bool,
    left: L,
    right: R,
    target: &mut ((L, R), F),
) -> (execution::Replaced<'_, L>, execution::Replaced<'_, R>) {
    if reverse {
        right_then_left(left, right, &mut target.0)
    } else {
        left_then_right(left, right, &mut target.0)
    }
}

#[cfg(test)]
mod tests {
    use super::{framed_pair, left_then_right, right_then_left};
    use std::cell::RefCell;

    #[test]
    fn both_orders_retain_each_cells_receipt() {
        for reverse in [false, true] {
            let mut target = (String::from("old-left"), 1_u64);
            let left_address = &raw const target.0;
            let right_address = &raw const target.1;
            let (left, right) = if reverse {
                right_then_left(String::from("new-left"), 2, &mut target)
            } else {
                left_then_right(String::from("new-left"), 2, &mut target)
            };
            assert_eq!(left.previous(), "old-left");
            assert_eq!(left.current(), "new-left");
            assert_eq!(*right.previous(), 1);
            assert_eq!(*right.current(), 2);
            assert!(core::ptr::eq(left.current(), left_address));
            assert!(core::ptr::eq(right.current(), right_address));
        }
    }

    #[test]
    fn either_order_preserves_the_unaddressed_frame() {
        for reverse in [false, true] {
            let mut target = ((1_u64, 2_u64), String::from("untouched"));
            let receipt = framed_pair(reverse, 3, 4, &mut target);
            assert_eq!((*receipt.0.previous(), *receipt.1.previous()), (1, 2));
            assert_eq!((*receipt.0.current(), *receipt.1.current()), (3, 4));
            drop(receipt);
            assert_eq!(target, ((3, 4), String::from("untouched")));
        }
    }

    #[test]
    fn neither_order_drops_values_and_both_return_the_same_drop_order() {
        struct Tracked<'a>(&'static str, &'a RefCell<Vec<&'static str>>);
        impl Drop for Tracked<'_> {
            fn drop(&mut self) {
                self.1.borrow_mut().push(self.0);
            }
        }
        for reverse in [false, true] {
            let events = RefCell::new(Vec::new());
            let mut target = (Tracked("old-left", &events), Tracked("old-right", &events));
            let requested = (Tracked("new-left", &events), Tracked("new-right", &events));
            let receipts = if reverse {
                right_then_left(requested.0, requested.1, &mut target)
            } else {
                left_then_right(requested.0, requested.1, &mut target)
            };
            assert!(events.borrow().is_empty());
            drop(receipts);
            assert_eq!(*events.borrow(), ["old-left", "old-right"]);
            drop(target);
            assert_eq!(
                *events.borrow(),
                ["old-left", "old-right", "new-left", "new-right"]
            );
        }
    }
}
