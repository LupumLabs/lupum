//! Ordered member suffixes. Both writers either owe a comma or
//! neither does. An omitted field leaves that state unchanged.

use super::common::Common;

#[derive(Clone, Copy, Default)]
pub(super) struct Fields {
    first: Common,
    later: Common,
}

impl Fields {
    fn with_skips<F>(
        self,
        x: Option<&F>,
        y: Option<&F>,
        row: &[Self],
        column: usize,
        key: impl Fn(&F) -> Key<'_> + Copy,
    ) -> Self {
        let mut best = self;
        if optional(x, key) {
            best = best.or(row[column]);
        }
        if optional(y, key) {
            best = best.or(row[column + 1]);
        }
        best
    }

    fn or(self, other: Self) -> Self {
        Self {
            first: self.first.or(other.first),
            later: self.later.or(other.later),
        }
    }
}

pub(super) struct Key<'a> {
    pub(super) name: &'a [u8],
    pub(super) always: bool,
}

fn optional<F>(field: Option<&F>, key: impl Fn(&F) -> Key<'_>) -> bool {
    match field {
        Some(field) => !key(field).always,
        None => false,
    }
}

fn written<F>(
    x: &F,
    y: &F,
    diagonal: Common,
    key: impl Fn(&F) -> Key<'_>,
    compare: &mut impl FnMut(&F, &F) -> Common,
) -> Fields {
    let mut field = Common::quoted(key(x).name, key(y).name);
    if field.whole.is_some() {
        field = field
            .then(Common::equal(1))
            .then(compare(x, y))
            .then(diagonal);
    }
    Fields {
        first: field,
        later: field.prepend(1),
    }
}

fn cell<F>(
    x: Option<&F>,
    y: Option<&F>,
    row: &[Fields],
    column: usize,
    diagonal: Common,
    key: impl Fn(&F) -> Key<'_> + Copy,
    compare: &mut impl FnMut(&F, &F) -> Common,
) -> Fields {
    let both = match (x, y) {
        (None, None) => Fields {
            first: Common::equal(1),
            later: Common::equal(1),
        },
        (Some(x), Some(y)) => written(x, y, diagonal, key, compare),
        _ => Fields {
            first: Common::diverge(0),
            later: Common::diverge(0),
        },
    };
    both.with_skips(x, y, row, column, key)
}

fn at<F>(fields: &[F], i: usize) -> Option<&F> {
    if i < fields.len() {
        Some(&fields[i])
    } else {
        None
    }
}

// At column j, row[j] still belongs to the row below. The last
// overwritten value is the next diagonal. The final column is the
// empty suffix and has no neighbor to the right.
fn fill<F>(
    x: Option<&F>,
    ys: &[F],
    row: &mut [Fields],
    key: impl Fn(&F) -> Key<'_> + Copy,
    compare: &mut impl FnMut(&F, &F) -> Common,
) {
    let mut j = ys.len();
    let mut diagonal = Common::diverge(0);
    loop {
        let below = row[j];
        let y = at(ys, j);
        let best = cell(x, y, row, j, diagonal, key, compare);
        row[j] = best;
        if j == 0 {
            return;
        }
        diagonal = below.later;
        j -= 1;
    }
}

pub(super) fn records<F>(
    xs: &[F],
    ys: &[F],
    row: &mut [Fields],
    key: impl Fn(&F) -> Key<'_> + Copy,
    mut compare: impl FnMut(&F, &F) -> Common,
) -> Common {
    let mut i = xs.len();
    loop {
        fill(at(xs, i), ys, row, key, &mut compare);
        if i == 0 {
            return row[0].first.prepend(1);
        }
        i -= 1;
    }
}
