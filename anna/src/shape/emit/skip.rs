//! Only values longer than the opaque run can improve the answer.

#[derive(Clone, Copy)]
pub(super) struct Skip {
    pub(super) left: usize,
    pub(super) bytes: usize,
}

// A partly covered character occupies at most five bytes of the run.
// The other characters fill every width through 6n except 6n - 1.
pub(super) fn text_skip(chars: usize, room: usize) -> Skip {
    let k = chars.min(room.saturating_sub(5) / 6);
    Skip {
        left: chars - k,
        bytes: 6 * k,
    }
}

// At most slack items can be shorter than maximum. Fully covered
// items can put their maximum-width spellings first.
pub(super) fn list_skip(
    count: usize,
    longest: usize,
    fixed: bool,
    comma: bool,
    room: usize,
    slack: usize,
) -> (Skip, bool) {
    let stride = longest.saturating_add(1);
    let shorter = if fixed { 0 } else { slack };
    let k = count.min((room / stride).saturating_sub(shorter));
    if k == 0 {
        return (
            Skip {
                left: count,
                bytes: 0,
            },
            comma,
        );
    }
    let skip = Skip {
        left: count - k,
        bytes: k * stride - usize::from(!comma),
    };
    (skip, true)
}
