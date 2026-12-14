//! Release clears the borrowed cell. A deferred attempt preserves it and readies the next attempt.

use super::release::{Attempt, Release};

pub struct CellLease<'a> {
    target: &'a mut u32,
    ready: bool,
}

impl<'a> CellLease<'a> {
    pub fn new(target: &'a mut u32, ready: bool) -> Self {
        Self { target, ready }
    }
}

impl Release for CellLease<'_> {
    fn try_release(mut self) -> Attempt<Self> {
        if self.ready {
            *self.target = 0;
            Attempt::Released
        } else {
            self.ready = true;
            Attempt::Retryable(self)
        }
    }
}

pub fn release_once(target: &mut u32, ready: bool) -> bool {
    matches!(
        CellLease::new(target, ready).try_release(),
        Attempt::Released
    )
}

pub fn release_with_retry(target: &mut u32, ready: bool) -> bool {
    match CellLease::new(target, ready).try_release() {
        Attempt::Released => true,
        Attempt::Retryable(remaining) => matches!(remaining.try_release(), Attempt::Released),
        Attempt::Uncertain(_) => false,
    }
}

pub fn write_after_refusal(target: &mut u32, replacement: u32) {
    if let Attempt::Retryable(remaining) = CellLease::new(target, false).try_release() {
        *remaining.target = replacement;
    }
}
