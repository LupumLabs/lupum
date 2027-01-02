//! Integer admission and addressing. All spans are half-open.

pub(crate) fn charge(used: u64, count: u64, width: u64, limit: u64) -> Option<u64> {
    let next = used as u128 + count as u128 * width as u128;
    if next <= limit as u128 {
        Some(next as u64)
    } else {
        None
    }
}

/// Extend a packed span by one orientation. The next offset is its exclusive end.
pub(crate) fn extend(offset: u32, count: u32, width: u32) -> Option<u32> {
    let next = offset as u64 + count as u64 * width as u64;
    if count == 0 || width == 0 || next > u32::MAX as u64 {
        None
    } else {
        Some(next as u32)
    }
}

/// Append one mixed-radix digit, fastest coordinate last.
pub(crate) fn digit(prefix: u32, radix: u32, value: u32) -> Option<u32> {
    let index = prefix as u64 * radix as u64 + value as u64;
    if value < radix && index <= u32::MAX as u64 {
        Some(index as u32)
    } else {
        None
    }
}

pub(crate) fn rebase(start: u8, end: u8, local: u8) -> Option<u8> {
    if start < end && local < end - start {
        Some(start + local)
    } else {
        None
    }
}

/// A rim must leave at least one interior texel on each axis.
pub(crate) fn crop(full: u32, origin: u32, extent: u32, rim: u16) -> bool {
    origin <= full && extent <= full - origin && 2 * (rim as u32) < extent
}

pub(crate) fn padded_row(width: u32, pixel: u32, align: u32) -> Option<u32> {
    if width == 0 || pixel == 0 || align == 0 {
        return None;
    }
    let row = width as u64 * pixel as u64;
    let pitch = align as u64;
    let size = ((row - 1) / pitch + 1) * pitch;
    if size > u32::MAX as u64 {
        None
    } else {
        Some(size as u32)
    }
}

/// Row stride, plane stride and exclusive block end, in sample order.
pub(crate) fn block(
    offset: u32,
    extents: (u32, u32, u32),
    components: u8,
) -> Option<(u32, u32, u32)> {
    let (fast, middle, slow) = extents;
    if let Some(row) = extend(0, fast, components as u32)
        && let Some(plane) = extend(0, middle, row)
        && let Some(end) = extend(offset, slow, plane)
    {
        Some((row, plane, end))
    } else {
        None
    }
}

/// Coordinates and extents are both ordered fastest first.
pub(crate) fn index(
    offset: u32,
    extents: (u32, u32, u32),
    coords: (u32, u32, u32),
    components: u8,
    component: u8,
) -> Option<u32> {
    let (x, y, z) = coords;
    let (nx, ny, nz) = extents;
    if z < nz
        && let Some(row) = digit(z, ny, y)
        && let Some(site) = digit(row, nx, x)
        && let Some(sample) = digit(site, components as u32, component as u32)
    {
        offset.checked_add(sample)
    } else {
        None
    }
}
