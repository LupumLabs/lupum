extern crate alloc;

use alloc::vec::Vec;

use super::super::super::placement::Dot;

/// Removes sorted positions in one pass over the affected tail. Returns the
/// number of pending slots inspected for work accounting.
pub(super) fn compact_departures(pending: &mut Vec<Dot>, departed: &[usize]) -> usize {
    let Some(&first) = departed.first() else {
        return 0;
    };
    debug_assert!(first < pending.len());
    debug_assert!(departed.windows(2).all(|pair| pair[0] < pair[1]));
    debug_assert!(departed.last().is_some_and(|&last| last < pending.len()));

    let work = pending.len() - first;
    let mut leaving = departed.iter().skip(1).peekable();
    let mut write = first;
    for read in first + 1..pending.len() {
        if leaving.peek() == Some(&&read) {
            let _ = leaving.next();
        } else {
            pending[write] = pending[read];
            write += 1;
        }
    }
    pending.truncate(write);
    work
}
