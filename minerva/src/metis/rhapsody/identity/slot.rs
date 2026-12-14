//! Packed identity-plane slot representation.

use core::num::NonZeroU32;

/// An interned locus-column handle.
///
/// The plus-one encoding keeps zero available for an empty slot. Handles are
/// deliberately not ordered or hashable because arrival-order layout is not
/// part of the plane's value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct RawHandle(NonZeroU32);

impl RawHandle {
    /// Refuses indices whose plus-one encoding would collide with the step bit.
    pub(super) fn from_index(index: usize) -> Option<Self> {
        u32::try_from(index)
            .ok()
            .and_then(|raw| raw.checked_add(1))
            .filter(|&raw| raw <= Slot::PAYLOAD_MAX)
            .and_then(NonZeroU32::new)
            .map(Self)
    }

    pub(super) const fn index(self) -> usize {
        self.0.get() as usize - 1
    }
}

/// One page slot: empty, an explicit handle, or an inline rank step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Slot(u32);

const _: () = assert!(core::mem::size_of::<Slot>() == 4);
const _: () = assert!(core::mem::size_of::<Option<RawHandle>>() == 4);

impl Slot {
    pub(super) const EMPTY: Self = Self(0);
    const STEP_BIT: u32 = 0x8000_0000;
    pub(super) const PAYLOAD_MAX: u32 = 0x7FFF_FFFF;

    pub(super) const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub(super) const fn explicit(handle: RawHandle) -> Self {
        Self(handle.0.get())
    }

    pub(super) fn step(step: u64) -> Option<Self> {
        u32::try_from(step)
            .ok()
            .filter(|&raw| raw <= Self::PAYLOAD_MAX)
            .map(|raw| Self(Self::STEP_BIT | raw))
    }

    pub(super) fn as_explicit(self) -> Option<RawHandle> {
        if self.0 & Self::STEP_BIT == 0 {
            NonZeroU32::new(self.0).map(RawHandle)
        } else {
            None
        }
    }

    pub(super) const fn as_step(self) -> Option<u64> {
        if self.0 & Self::STEP_BIT == 0 {
            None
        } else {
            Some((self.0 & Self::PAYLOAD_MAX) as u64)
        }
    }
}

/// One below the handle payload ceiling, reserving column capacity for
/// removal-time follower materialization.
pub(super) const LIVE_CAP: usize = Slot::PAYLOAD_MAX as usize - 1;

/// Maximum live entries accepted by the identity plane and its decoders.
pub(in crate::metis::rhapsody) const PLANE_CAPACITY: usize = LIVE_CAP;
