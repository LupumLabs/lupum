//! A register, a set and a map as views over one causal [`domain`](crate::domain).
//!
//! The records of a [`MultiValueRegister`] are its values, those of an [`ObservedSet`] its keys,
//! and those of an [`ObservedMap`] an [`Entry`] for each value. Local edits, batches and received
//! changes take one path: a change is previewed and held to every limit before anything moves,
//! and then its commit cannot fail.
//!
//! ```
//! use rhapsody::collections::{CollectionLimits, ObservedSet};
//! use rhapsody::{Scope, Writer};
//!
//! let scope = Scope { object: 42, domain: 7, generation: 0 };
//! let limits = CollectionLimits::default();
//! let [mut ada, mut bea] = [1, 2]
//!     .map(|station| ObservedSet::new(scope, Writer::assume_exclusive(station), limits));
//! bea.receive(ada.insert(b"draft".to_vec())?.change())?;
//! ada.remove(b"draft".as_slice())?;
//!
//! // A claim fetches whatever was lost, and equal replicas owe each other nothing.
//! bea.receive(&ada.changes_since(&bea.claim())?)?;
//! assert!(bea.is_empty());
//! assert!(ada.changes_since(&bea.claim())?.is_empty());
//! # Ok::<(), rhapsody::collections::CollectionError>(())
//! ```
//!
//! # Lost changes
//!
//! Each change stands alone, and may be lost, repeated or late. Each type says what a replica of
//! it may show meanwhile. A claim to anyone who has the lost change makes up for it, so a host
//! must exchange claims, and not changes alone. A loss is never hidden, since nothing that others
//! may have seen ends without an event: whoever has seen the same events holds the same records.
//!
//! # Bytes
//!
//! Nothing here is bytes. A format of the host carries what [`Change`], [`Claim`] and [`Snapshot`]
//! show, and makes them again from their parts. The crate `rhapsode` has such a format. A replica
//! is held to its [`CollectionLimits`], which say nothing of how long a key or value is. So if a
//! format bounds that, encode the change of a prepared edit first, and commit it only then.

mod exchange;
mod limits;
mod map;
mod owner;
mod register;
mod set;

pub use exchange::{Applied, Change, Claim, Map, Register, Set, Snapshot};
pub use limits::{CollectionError, CollectionLimits, Resource};
pub use map::{
    Entry, MapChange, MapClaim, MapDelta, MapEdit, MapIter, MapKeyChange, MapKeyDelta, MapSnapshot,
    ObservedMap,
};
pub use owner::Prepared;
pub use register::{
    MultiValueRegister, Read, RegisterChange, RegisterClaim, RegisterEdit, RegisterSnapshot,
};
pub use set::{ObservedSet, SetChange, SetClaim, SetDelta, SetEdit, SetIter, SetSnapshot};
