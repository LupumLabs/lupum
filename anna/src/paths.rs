//! Bounded arithmetic shared by the runtime scanner and const certificates.

use crate::prefix::{self, Prefix, Read, Size, Stop};

/// First field varies fastest. Every validated child has at least one path.
pub(crate) const fn split(path: u32, radix: u32) -> (u32, u32) {
    (path % radix, path / radix)
}

/// A tagged case occupies one contiguous block of child paths.
pub(crate) enum Route {
    Here(u32),
    Later(u32),
}

pub(crate) const fn route(path: u32, count: u32) -> Route {
    if path < count {
        Route::Here(path)
    } else {
        Route::Later(path - count)
    }
}

pub(crate) const fn block(count: usize, radix: u32) -> usize {
    count * radix as usize
}

/// Earlier cases still need the input block. The destination either
/// coincides with it or starts at least one full block later.
pub(crate) const fn seed_case(
    sizes: &mut [Size],
    start: usize,
    end: usize,
    count: usize,
    radix: u32,
) -> usize {
    let at = end - block(count, radix);
    let mut j = 0;
    while j < count {
        sizes[at + j] = sizes[start + j];
        j += 1;
    }
    at
}

pub(crate) const fn add_common(sizes: &mut [Size], start: usize, end: usize, common: Size) {
    let mut i = start;
    while i < end {
        sizes[i] = sizes[i].plus(common);
        i += 1;
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Pass {
    Locate,
    Verify,
}

/// The search needs only path sizes and one bounded read at a time.
/// The recursive shape and its static borrows stay behind this boundary.
pub(crate) trait Scan {
    fn path_count(&self) -> u32;
    fn size_on(&self, path: u32) -> Result<Size, Stop>;
    fn scan(&self, pass: Pass, path: u32, budget: Size, bytes: &[u8]) -> Read;
}

pub(crate) fn within<S: Scan>(shape: &S, bytes: &[u8], ceiling: usize) -> Prefix {
    if bytes.len() > ceiling {
        return Prefix::Foreign;
    }
    let count = shape.path_count();
    let mut next = 0;
    while next < count {
        let path = next;
        next += 1;
        let Ok(mut size) = shape.size_on(path) else {
            continue;
        };
        if size.min > ceiling || bytes.len() > size.max {
            continue;
        }
        size.max = size.max.min(ceiling);
        // Different viable paths can disagree only at an unread selector.
        if count > 1
            && matches!(
                shape.scan(Pass::Locate, path, size, bytes),
                Err(Stop::Foreign)
            )
        {
            continue;
        }
        return prefix::finish(shape.scan(Pass::Verify, path, size, bytes), bytes.len());
    }
    Prefix::Foreign
}

/// The suffix interval is the sum of the remaining fields on this path.
pub(crate) fn sequence<S: Scan>(
    fields: &[S],
    pass: Pass,
    mut path: u32,
    mut tail: Size,
    mut budget: Size,
    bytes: &[u8],
) -> Read {
    let mut used = 0;
    let mut i = 0;
    while i < fields.len() {
        let field = &fields[i];
        let (child, rest) = split(path, field.path_count());
        path = rest;
        let size = field.size_on(child)?;
        tail.min -= size.min;
        tail.max -= size.max;
        let allowed = budget.field(size, tail);
        let n = field.scan(pass, child, allowed, &bytes[used..])?;
        used += n;
        budget = budget.after(n);
        i += 1;
    }
    Ok(used)
}

/// Tagged paths concatenate the child path spaces in declaration order.
pub(crate) fn branch<S: Scan>(cases: &[(u8, S)], mut path: u32) -> Result<(u8, &S, u32), Stop> {
    let mut i = 0;
    while i < cases.len() {
        let (tag, value) = &cases[i];
        match route(path, value.path_count()) {
            Route::Here(child) => return Ok((*tag, value, child)),
            Route::Later(rest) => path = rest,
        }
        i += 1;
    }
    Err(Stop::Foreign)
}

/// Sum the exact intervals of the fields along one mixed-radix path.
pub(crate) fn record_size<S: Scan>(fields: &[S], mut path: u32) -> Result<Size, Stop> {
    let mut size = Size::fixed(0);
    let mut i = 0;
    while i < fields.len() {
        let field = &fields[i];
        let (child, rest) = split(path, field.path_count());
        size = size.plus(field.size_on(child)?);
        path = rest;
        i += 1;
    }
    Ok(size)
}

/// One column per combination of the record's branching fields.
/// A single-path field shifts every column by the same interval.
pub(crate) struct Product {
    stride: usize,
    pub(crate) common: Size,
}

impl Product {
    pub(crate) const fn new(inputs: usize) -> Self {
        Self {
            stride: inputs,
            common: Size::fixed(0),
        }
    }

    /// Return the input stride only when a child needs to expand the buffer.
    pub(crate) const fn include(&mut self, radix: u32, size: Size) -> Option<usize> {
        if radix == 1 {
            self.common = self.common.plus(size);
            None
        } else {
            let stride = self.stride;
            self.stride = block(stride, radix);
            Some(stride)
        }
    }
}

pub(crate) const fn end(start: usize, count: usize, radix: u32) -> usize {
    start + block(count, radix)
}
