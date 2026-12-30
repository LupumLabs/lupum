//! Lets go of objects without recursion.

use std::cell::RefCell;

use pyo3::prelude::*;

thread_local! {
    /// What is still to be dropped, for as long as something is being dropped here.
    static LEFT: RefCell<Option<Vec<Py<PyAny>>>> = const { RefCell::new(None) };
}

/// Drops `value`, which an object of ours held.
///
/// Python drops what an object holds by recursion, and a long chain of objects would overflow the stack. So an
/// object that is dropped by another leaves what it holds to the first one.
pub(crate) fn release(value: Py<PyAny>) {
    // Without an interpreter, nothing is dropped anyway.
    let _ = Python::try_attach(|_| {
        let queued = LEFT.try_with(|left| {
            let left = &mut *left.borrow_mut();
            if let Some(left) = left {
                left.push(value);
                return None;
            }
            *left = Some(Vec::new());
            Some(value)
        });
        // At the very end of a thread there is no queue, and the value was dropped just now.
        let mut next = queued.ok().flatten();
        let is_first = next.is_some();
        // This can run any code, so nothing is borrowed meanwhile.
        while let Some(value) = next {
            drop(value);
            next = LEFT.with_borrow_mut(|left| left.as_mut()?.pop());
        }
        if is_first {
            LEFT.set(None);
        }
    });
}
