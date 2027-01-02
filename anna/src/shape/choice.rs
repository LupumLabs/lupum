//! Resolve a union in declaration order. A cut is already a match.

use crate::json::{Foreign, Rest};

pub(super) fn first<'a, T>(choices: &[T], read: impl Fn(&T) -> Rest<'a>) -> Rest<'a> {
    let mut i = 0;
    while i < choices.len() {
        if let Ok(rest) = read(&choices[i]) {
            return Ok(rest);
        }
        i += 1;
    }
    Err(Foreign)
}
