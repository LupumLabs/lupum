//! A register, a set and a map as views over one causal [`domain`](crate::domain), and their
//! frames.
//!
//! The views come from [`rhapsody::collections`]. Local edits, batches and received changes take
//! one path: a change is previewed and held to every limit before anything moves, and then its
//! commit cannot fail.
//!
//! ```
//! use rhapsode::collections::{
//!     CollectionLimits, Frame, FrameLimits, ObservedSet, SetChange, SetClaim,
//! };
//! use rhapsode::{Scope, Writer};
//!
//! let scope = Scope { object: 42, domain: 7, generation: 0 };
//! let (limits, frames) = (CollectionLimits::default(), FrameLimits::default());
//! let [mut ada, mut bea] = [1, 2]
//!     .map(|station| ObservedSet::new(scope, Writer::assume_exclusive(station), limits));
//! let frame = ada.insert(b"draft".to_vec())?.change().to_bytes(frames)?;
//! bea.receive(&SetChange::from_bytes(&frame, frames)?)?;
//! ada.remove(b"draft".as_slice())?;
//!
//! // A claim fetches whatever was lost, and equal replicas owe each other nothing.
//! let claim = SetClaim::from_bytes(&bea.claim().to_bytes(frames)?, frames)?;
//! bea.receive(&ada.changes_since(&claim)?)?;
//! assert!(bea.is_empty());
//! assert!(ada.changes_since(&bea.claim())?.is_empty());
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! Each change may be lost, repeated or late. A claim makes up for a lost one, so a host must
//! exchange claims, and [not changes alone](rhapsody::collections#lost-changes).
//!
//! # Frames
//!
//! [`Frame`] gives changes, claims and snapshots `to_bytes` and `from_bytes`, which hold a frame to
//! the [`FrameLimits`] that all replicas of the object share, or refuse it with a
//! [`FrameError`](crate::FrameError). A change is also read from the frame of a snapshot, and
//! [`peek`](crate::peek) tells which replica a frame is for.
//!
//! A replica is held to its [`CollectionLimits`], which say nothing of how long a key or value is.
//! One longer than [`FrameLimits::max_item_bytes`] can be committed and never sent, and then no snapshot
//! can be encoded while it lives. So encode the change of a prepared edit first, and commit it only
//! then.

mod frame;

pub use crate::domain::frame::FrameLimits;
pub use frame::Frame;
#[doc(inline)]
pub use rhapsody::collections::{
    Applied, Change, Claim, CollectionError, CollectionLimits, Entry, Map, MapChange, MapClaim,
    MapDelta, MapEdit, MapIter, MapKeyChange, MapKeyDelta, MapSnapshot, MultiValueRegister,
    ObservedMap, ObservedSet, Prepared, Read, Register, RegisterChange, RegisterClaim,
    RegisterEdit, RegisterSnapshot, Resource, Set, SetChange, SetClaim, SetDelta, SetEdit, SetIter,
    SetSnapshot, Snapshot,
};
