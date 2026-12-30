//! Minimal little-endian binary reader and writer over Wasm scratch buffers.

use alloc::boxed::Box;
use alloc::vec::Vec;
use rhapsode::collections::{CollectionLimits, MapKeyChange, Read};
use rhapsode::domain::{Dot, Scope};

/// Cursor over the incoming request buffer.
#[derive(Clone)]
pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    pub(crate) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub(crate) const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    #[inline(never)]
    pub(crate) fn u8(&mut self) -> Option<u8> {
        let &b = self.bytes.get(self.pos)?;
        self.pos += 1;
        Some(b)
    }

    #[inline(never)]
    pub(crate) fn u32(&mut self) -> Option<u32> {
        let end = self.pos.checked_add(4)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    }

    #[inline(never)]
    pub(crate) fn u64(&mut self) -> Option<u64> {
        let end = self.pos.checked_add(8)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(u64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    }

    #[inline(never)]
    pub(crate) fn u128(&mut self) -> Option<u128> {
        let lo = self.u64()?;
        let hi = self.u64()?;
        Some(u128::from(lo) | (u128::from(hi) << 64))
    }

    #[inline(never)]
    pub(crate) fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = self.u32()? as usize;
        let end = self.pos.checked_add(len)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(slice)
    }

    #[inline(never)]
    pub(crate) fn str(&mut self) -> Option<&'a str> {
        core::str::from_utf8(self.bytes()?).ok()
    }

    #[inline(never)]
    pub(crate) fn scope(&mut self) -> Option<Scope> {
        Some(Scope {
            object: self.u128()?,
            domain: self.u128()?,
            generation: self.u64()?,
        })
    }

    #[inline(never)]
    pub(crate) fn limits(&mut self) -> Option<CollectionLimits> {
        let mut limits = CollectionLimits::default();
        limits.max_live = self.u32()? as usize;
        limits.max_stations = self.u32()? as usize;
        limits.max_runs = self.u32()? as usize;
        limits.max_keys = self.u32()? as usize;
        limits.max_versions = self.u32()? as usize;
        Some(limits)
    }
}

/// Append-only writer into the outgoing response buffer.
pub(crate) struct Writer<'a> {
    out: &'a mut Vec<u8>,
}

impl<'a> Writer<'a> {
    pub(crate) fn new(out: &'a mut Vec<u8>) -> Self {
        out.clear();
        Self { out }
    }

    pub(crate) fn clear(&mut self) {
        self.out.clear();
    }

    pub(crate) fn try_reserve(&mut self, additional: usize) -> bool {
        self.out.try_reserve(additional).is_ok()
    }

    #[inline(never)]
    pub(crate) fn u8(&mut self, v: u8) {
        self.out.push(v);
    }

    pub(crate) fn bool(&mut self, v: bool) {
        self.u8(u8::from(v));
    }

    #[inline(never)]
    pub(crate) fn u32(&mut self, v: u32) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }

    #[inline(never)]
    pub(crate) fn u64(&mut self, v: u64) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }

    #[inline(never)]
    pub(crate) fn u128(&mut self, v: u128) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }

    #[inline(never)]
    pub(crate) fn bytes(&mut self, slice: &[u8]) {
        self.u32(slice.len() as u32);
        self.out.extend_from_slice(slice);
    }

    #[inline(never)]
    pub(crate) fn scope(&mut self, scope: Scope) {
        self.u128(scope.object);
        self.u128(scope.domain);
        self.u64(scope.generation);
    }

    #[inline(never)]
    pub(crate) fn dot(&mut self, dot: Dot) {
        self.u32(dot.station());
        self.u64(dot.counter());
    }

    #[inline(never)]
    pub(crate) fn limits(&mut self, limits: CollectionLimits) {
        self.u32(limits.max_live as u32);
        self.u32(limits.max_stations as u32);
        self.u32(limits.max_runs as u32);
        self.u32(limits.max_keys as u32);
        self.u32(limits.max_versions as u32);
    }

    #[inline(never)]
    pub(crate) fn read(&mut self, read: Read<'_, Box<[u8]>>) {
        match read {
            Read::Empty => {
                self.u8(0);
            }
            Read::One { dot, value } => {
                self.u8(1);
                self.dot(dot);
                self.bytes(value);
            }
            Read::Concurrent { versions } => {
                self.u8(2);
                self.u32(versions as u32);
            }
        }
    }

    pub(crate) fn map_change(&mut self, change: &MapKeyChange<Box<[u8]>>) {
        match change {
            MapKeyChange::Removed => self.u8(0),
            MapKeyChange::One { dot, value } => {
                self.u8(1);
                self.dot(*dot);
                self.bytes(value);
            }
            MapKeyChange::Concurrent { versions } => {
                self.u8(2);
                self.u32(*versions as u32);
            }
        }
    }
}
