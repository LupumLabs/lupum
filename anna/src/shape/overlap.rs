//! In compact JSON, the only whole value that can start a longer value
//! is an integer. Its next digit cannot match any enclosing delimiter.
//! Thus two containers can advance past a child only on an equal whole.

use super::{Field, Kind, Shape, kind};
use alloc::{collections::BTreeMap, vec, vec::Vec};

mod common;
mod pair;
mod table;
use common::Common;

impl Shape {
    /// Most bytes a prefix common to the two writers can have, counting whole
    /// values and capping at the largest Rust byte slice (`isize::MAX`).
    ///
    /// This compares the shapes directly. It uses scratch space for alternatives
    /// and pairs of record layouts. Two name enumerations compare every pair
    /// of names. Lists need just one comparison of the item shapes.
    ///
    /// ```
    /// use anna::shape::Shape;
    /// let a = Shape::one_of(&["winter", "spring"]);
    /// let b = Shape::one_of(&["wind", "summer"]);
    /// assert_eq!(a.shared_prefix(&b), 4); // opening quote and win
    /// ```
    #[must_use]
    pub fn shared_prefix(&self, other: &Self) -> usize {
        compare(self, other, &mut Records::new()).capped()
    }
}

// Fields live forever. Cache a shared subrecord once per pair of slices,
// including their lengths, even when its parents copy it under different keys.
type Records = BTreeMap<(*const [Field], *const [Field]), Common>;

// Descend iteratively through wrappers. Only containers need a call frame.
fn choices(shape: &Shape) -> Vec<Kind> {
    let mut pending = vec![shape];
    let mut kinds = Vec::new();
    while let Some(next) = pending.pop() {
        match next.kind {
            Kind::AnyOf(xs) => pending.extend(xs),
            Kind::Nullable(inner) => pending.push(inner),
            kind => kinds.push(kind),
        }
    }
    kinds
}

fn compare(a: &Shape, b: &Shape, cache: &mut Records) -> Common {
    let common_null = a.starts_with(b'n') && b.starts_with(b'n');
    let bs = choices(b);
    pair::product(&choices(a), &bs, common_null, |x, y| pair(*x, *y, cache))
}

fn pair(a: Kind, b: Kind, cache: &mut Records) -> Common {
    use pair::{Pair, best};
    match pair::select(a, b) {
        Pair::Direct(summary) => summary,
        Pair::Names(xs, ys) => best(xs, |x| {
            best(ys, |y| Common::quoted(x.as_bytes(), y.as_bytes()))
        }),
        Pair::NameText(xs, n) => best(xs, |x| Common::name_text(x.as_bytes(), n)),
        Pair::NameHex(xs, n) => best(xs, |x| Common::name_hex(x.as_bytes(), n)),
        Pair::Lists(m, x, n, y) => Common::lists(m, n, || compare(x, y, cache)),
        Pair::Records(xs, ys) => {
            let key = (core::ptr::from_ref(xs), core::ptr::from_ref(ys));
            if let Some(&result) = cache.get(&key) {
                return result;
            }
            let result = records(xs, ys, cache);
            cache.insert(key, result);
            result
        }
    }
}

fn key(field: &Field) -> table::Key<'_> {
    table::Key {
        name: field.name.as_bytes(),
        always: field.always,
    }
}

/// Suffix pairs in reverse order. The diagonal is the comparison after
/// two equal fields, with a comma due.
fn records(xs: &[Field], ys: &[Field], cache: &mut Records) -> Common {
    if xs.len() < ys.len() {
        return records(ys, xs, cache);
    }
    let mut row = vec![table::Fields::default(); ys.len() + 1];
    table::records(xs, ys, &mut row, key, |a, b| {
        compare(&a.shape, &b.shape, cache)
    })
}
