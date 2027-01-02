//! A frame may have fixed-width siblings on either side.

use crate::prefix::Size;
use crate::wire::{Kind, Word};

pub(super) fn locate<S>(
    node: Kind<'_, S>,
    total: Size,
    offset: usize,
    size: impl Fn(&S) -> Size,
    descend: impl Fn(&S, usize) -> Option<(Word, usize, usize)>,
) -> Option<(Word, usize, usize)> {
    match node {
        Kind::Frame(length, _) if offset == 0 => Some((length.word, length.width(), 0)),
        Kind::Record(fields) => record(fields, total, offset, size, descend),
        _ => None,
    }
}

// The offset is relative to the unvisited fields. Their widths
// still sum to tail until the candidate field is removed.
fn record<S>(
    fields: &[S],
    mut tail: Size,
    mut offset: usize,
    size: impl Fn(&S) -> Size,
    descend: impl Fn(&S, usize) -> Option<(Word, usize, usize)>,
) -> Option<(Word, usize, usize)> {
    let mut result = None;
    let mut i = 0;
    while i < fields.len() {
        let field = &fields[i];
        let head = size(field);
        tail.min -= head.min;
        tail.max -= head.max;
        if offset < head.max {
            if tail.min == tail.max
                && let Some((word, header, trailer)) = descend(field, offset)
            {
                result = Some((word, header, trailer + tail.max));
            }
            break;
        }
        if head.min != head.max {
            break;
        }
        offset -= head.max;
        i += 1;
    }
    result
}
