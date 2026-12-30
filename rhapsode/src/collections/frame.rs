//! What replicas exchange as bytes.

use alloc::vec::Vec;

use super::{Change, Claim, Entry, Map, Register, Set, Snapshot};
use crate::FrameError;
use crate::domain::frame::FrameLimits;
use crate::domain::{Canonical, Frames};
use crate::envelope::Family;

mod sealed {
    use super::{Canonical, Family};

    pub trait Framed {}

    /// What marks the values of a view.
    pub trait View {
        const FAMILY: Family;
    }

    /// A record of the view that `F` marks: an entry for a map, and any other for the rest.
    pub trait Record<F>: Canonical {
        const FAMILY: Family;
    }
}

impl sealed::View for Register {
    const FAMILY: Family = Family::Register;
}

impl sealed::View for Set {
    const FAMILY: Family = Family::Set;
}

impl sealed::View for Map {
    const FAMILY: Family = Family::Map;
}

impl<V: Canonical> sealed::Record<Register> for V {
    const FAMILY: Family = Family::Register;
}

impl<K: Canonical> sealed::Record<Set> for K {
    const FAMILY: Family = Family::Set;
}

impl<K: Canonical, V: Canonical> sealed::Record<Map> for Entry<K, V> {
    const FAMILY: Family = Family::Map;
}

/// The frame of a [`Change`], a [`Snapshot`] or a [`Claim`].
///
/// ```
/// use rhapsode::collections::{CollectionLimits, Frame, FrameLimits, ObservedSet, SetChange};
/// use rhapsode::{Scope, Writer};
///
/// let scope = Scope { object: 42, domain: 7, generation: 0 };
/// let writer = Writer::assume_exclusive(1);
/// let mut set = ObservedSet::new(scope, writer, CollectionLimits::default());
/// let edit = set.insert(b"draft".to_vec())?;
/// let frame = edit.change().to_bytes(FrameLimits::default())?;
/// assert_eq!(&SetChange::from_bytes(&frame, FrameLimits::default())?, edit.change());
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
///
/// The records of a map are entries, so nothing else reads as a change of one:
///
/// ```compile_fail,E0277
/// use rhapsode::collections::{Change, Frame, FrameLimits, Map};
///
/// let _ = Change::<Vec<u8>, Map>::from_bytes(b"", FrameLimits::default());
/// ```
pub trait Frame: Sized + sealed::Framed {
    /// Encodes the value, held to the limits and form that its receivers hold it to.
    ///
    /// A replica does not bound what one key or value takes, so this can refuse an edit that is
    /// already made. A host that takes them from others encodes the change of a
    /// [prepared](super::Prepared::change) edit before it commits.
    ///
    /// # Errors
    ///
    /// [`FrameError::InvalidFormat`] if the value is over the limits, or a claim that no replica
    /// would make, and [`FrameError::BufferUnavailable`].
    fn to_bytes(&self, limits: FrameLimits) -> Result<Vec<u8>, FrameError>;

    /// Decodes one complete canonical frame of this type and family.
    ///
    /// A [`Change`] is read from the frame of a change or of a snapshot, since any replica can
    /// receive either. Nothing is read of the body of any other frame.
    ///
    /// The limits are those of the frame. Whether what it says fits is for the receiver's
    /// [`CollectionLimits`](super::CollectionLimits) to judge, once it is merged. The checksum
    /// detects accidental corruption only, so authenticate the sender separately. That a snapshot
    /// leaves nothing out, and that a claim is true, is the sender's word.
    ///
    /// # Errors
    ///
    /// Any [`FrameError`] but [`FrameError::BufferUnavailable`] and [`FrameError::Invalid`].
    fn from_bytes(bytes: &[u8], limits: FrameLimits) -> Result<Self, FrameError>;
}

impl<R, F> sealed::Framed for Change<R, F> {}
impl<R, F> sealed::Framed for Snapshot<R, F> {}
impl<F> sealed::Framed for Claim<F> {}

impl<R: sealed::Record<F>, F> Frame for Change<R, F> {
    fn to_bytes(&self, limits: FrameLimits) -> Result<Vec<u8>, FrameError> {
        Frames::bounded(R::FAMILY, limits).encode_change(self.scope(), self.records())
    }

    fn from_bytes(bytes: &[u8], limits: FrameLimits) -> Result<Self, FrameError> {
        let (scope, records) = Frames::bounded(R::FAMILY, limits).decode_change(bytes)?;
        Ok(Self::new(scope, records))
    }
}

impl<R: sealed::Record<F>, F> Frame for Snapshot<R, F> {
    fn to_bytes(&self, limits: FrameLimits) -> Result<Vec<u8>, FrameError> {
        Frames::bounded(R::FAMILY, limits).encode_snapshot(self.scope(), self.records())
    }

    fn from_bytes(bytes: &[u8], limits: FrameLimits) -> Result<Self, FrameError> {
        let (scope, records) = Frames::bounded(R::FAMILY, limits).decode_snapshot(bytes)?;
        Self::new(Change::new(scope, records)).ok_or(FrameError::InvalidFormat)
    }
}

impl<F: sealed::View> Frame for Claim<F> {
    fn to_bytes(&self, limits: FrameLimits) -> Result<Vec<u8>, FrameError> {
        Frames::bounded(F::FAMILY, limits).encode_holdings(self.scope(), self.holdings(), None)
    }

    fn from_bytes(bytes: &[u8], limits: FrameLimits) -> Result<Self, FrameError> {
        let (scope, holdings) = Frames::bounded(F::FAMILY, limits).decode_holdings(bytes)?;
        Ok(Self::new(scope, holdings))
    }
}
