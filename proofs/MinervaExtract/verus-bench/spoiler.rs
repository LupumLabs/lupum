//! Bounded Verus comparison for the spoiler checker's reply-window arithmetic.
use vstd::prelude::*;

verus! {

fn reply_window(start: usize, len: usize, total: usize) -> (valid: bool)
    ensures valid == (start as int + len as int <= total as int),
{
    start <= total && len <= total - start
}

}
