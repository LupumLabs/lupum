//! Select a comparison after nullable and union wrappers have been expanded.

use super::common::Common;
use super::kind::Kind;

// Keeping the item opaque lets extraction see the loop over nested string references.
pub(super) fn best<T>(items: &[T], compare: impl Fn(&T) -> Common) -> Common {
    let mut best = Common::diverge(0);
    let mut i = 0;
    while i < items.len() {
        best = best.or(compare(&items[i]));
        i += 1;
    }
    best
}

pub(super) enum Pair<'a, S, F> {
    Direct(Common),
    Names(&'a [&'a str], &'a [&'a str]),
    NameText(&'a [&'a str], usize),
    NameHex(&'a [&'a str], usize),
    Lists(usize, &'a S, usize, &'a S),
    Records(&'a [F], &'a [F]),
}

pub(super) fn select<'a, S, F>(a: Kind<'a, S, F>, b: Kind<'a, S, F>) -> Pair<'a, S, F> {
    use Kind::*;
    Pair::Direct(match (a, b) {
        (Name(xs), Name(ys)) => return Pair::Names(xs, ys),
        (Name(xs), Text(n)) | (Text(n), Name(xs)) => return Pair::NameText(xs, n),
        (Name(xs), Hex(n)) | (Hex(n), Name(xs)) => return Pair::NameHex(xs, n),
        (Text(m), Text(n)) => Common::texts(m, n),
        (Hex(m), Hex(n)) => Common::hexes(m, n),
        (Text(m), Hex(n)) | (Hex(n), Text(m)) => Common::text_hex(m, n),
        (Bool, Bool) => Common::booleans(),
        (a @ (Count | Int), b @ (Count | Int)) => {
            Common::integers(matches!(a, Int), matches!(b, Int))
        }
        (List(m, x), List(n, y)) => return Pair::Lists(m, x, n, y),
        (Record(xs), Record(ys)) => return Pair::Records(xs, ys),
        _ => Common::diverge(0),
    })
}

// Every wrapper contributes a direct kind, a possible null, or both.
// A null shares no first byte with a direct kind.
pub(super) fn product<T>(
    xs: &[T],
    ys: &[T],
    common_null: bool,
    mut compare: impl FnMut(&T, &T) -> Common,
) -> Common {
    let mut best = if common_null {
        Common::equal(4)
    } else {
        Common::diverge(0)
    };
    let mut i = 0;
    while i < xs.len() {
        let mut j = 0;
        while j < ys.len() {
            best = best.or(compare(&xs[i], &ys[j]));
            j += 1;
        }
        i += 1;
    }
    best
}
