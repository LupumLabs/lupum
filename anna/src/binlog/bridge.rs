//! A torn shape must use the reader's length field and frame boundaries.

use super::geometry::{Endian, Layout};
use crate::prefix::Prefix;
use crate::wire::Word;

pub(super) fn accepts(
    layout: Layout,
    locate: impl FnOnce(usize) -> Option<(Word, usize, usize)>,
    within: impl FnOnce(usize) -> Prefix,
) -> bool {
    let (offset, width, endian) = layout.length_field();
    let Some((word, header, trailer)) = locate(offset) else {
        return false;
    };
    word.width() == width.bytes()
        && word.little() == matches!(endian, Endian::Little)
        && header == layout.header_bytes() - offset
        && trailer == layout.trailer_bytes()
        && matches!(within(layout.max_frame_bytes()), Prefix::Cut)
}
