//! What replicas of one object exchange.
//!
//! ```compile_fail,E0308
//! # use rhapsody::collections::{MultiValueRegister, ObservedSet};
//! fn cross(register: &mut MultiValueRegister<Vec<u8>>, set: &ObservedSet<Vec<u8>>) {
//!     let _ = register.receive(&set.snapshot().into());
//!     let _ = register.changes_since(&set.claim());
//! }
//! ```

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::marker::PhantomData;

use crate::domain::{self, Dot, DotRuns, Holdings, Run, Scope, Told};

/// Marks what a [register](super::MultiValueRegister) exchanges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Register {}

/// Marks what a [set](super::ObservedSet) exchanges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Set {}

/// Marks what a [map](super::ObservedMap) exchanges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Map {}

/// What one replica tells another. See [the module](super) for what a lost one means.
///
/// `F` is [`Register`], [`Set`] or [`Map`], so that none takes a change, claim or snapshot of
/// another.
///
/// It cannot be split, unlike the domain's change. An edit must arrive with the removals that it
/// made, or its receiver would claim to know them. So a format that takes [`Self::records`] apart
/// must send them together.
///
/// ```compile_fail,E0599
/// fn part(change: rhapsody::collections::SetChange<Vec<u8>>) {
///     change.split(1, |_| 1);
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change<R, F> {
    pub(super) scope: Scope,
    pub(super) records: domain::Change<R>,
    family: PhantomData<F>,
}

impl<R, F> Change<R, F> {
    /// Takes decoded records. Their truth remains a caller premise.
    #[must_use]
    pub const fn new(scope: Scope, records: domain::Change<R>) -> Self {
        Self {
            scope,
            records,
            family: PhantomData,
        }
    }

    /// The scope that must match the receiver's.
    #[must_use]
    pub const fn scope(&self) -> Scope {
        self.scope
    }

    /// What the change says, as the domain has it.
    #[must_use]
    pub const fn records(&self) -> &domain::Change<R> {
        &self.records
    }

    /// Every event that the change speaks of. What it does not [tell](Self::told) is removed.
    #[must_use]
    pub const fn spans(&self) -> &DotRuns {
        self.records.spans()
    }

    /// What survives among them.
    #[must_use]
    pub const fn told(&self) -> &BTreeMap<Dot, Told<R>> {
        self.records.told()
    }

    /// Whether the change says nothing.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.records.is_empty()
    }
}

/// The whole state of a replica, to keep or to start another from.
///
/// It grants no writer. A station that resumes needs its latest snapshot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Snapshot<R, F>(pub(super) Change<R, F>);

impl<R, F> Snapshot<R, F> {
    /// Takes a decoded state, unless it [withholds](Told::Withheld) a record. That it leaves
    /// nothing else out remains a caller premise.
    #[must_use]
    pub fn new(state: Change<R, F>) -> Option<Self> {
        let whole = state
            .told()
            .values()
            .all(|told| matches!(told, Told::Live(_)));
        whole.then_some(Self(state))
    }

    /// The scope of the state.
    #[must_use]
    pub const fn scope(&self) -> Scope {
        self.0.scope
    }

    /// The state, as the domain has it.
    #[must_use]
    pub const fn records(&self) -> &domain::Change<R> {
        &self.0.records
    }
}

/// The state as a change, which suits any replica.
impl<R, F> From<Snapshot<R, F>> for Change<R, F> {
    fn from(snapshot: Snapshot<R, F>) -> Self {
        snapshot.0
    }
}

/// What a replica says it holds, offered in exchange for what it lacks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim<F> {
    pub(super) scope: Scope,
    pub(super) holdings: Holdings,
    family: PhantomData<F>,
}

impl<F> Claim<F> {
    /// Takes decoded holdings. Their truth remains a caller premise.
    #[must_use]
    pub const fn new(scope: Scope, holdings: Holdings) -> Self {
        Self {
            scope,
            holdings,
            family: PhantomData,
        }
    }

    /// The scope that must match the answerer's.
    #[must_use]
    pub const fn scope(&self) -> Scope {
        self.scope
    }

    /// The events seen, and a digest for each station of what survives.
    #[must_use]
    pub const fn holdings(&self) -> &Holdings {
        &self.holdings
    }
}

/// A committed edit or batch: the change to send, and the events of each edit.
///
/// It says nothing of durability or of peers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Applied<C> {
    pub(super) change: C,
    pub(super) events: Vec<Option<Run>>,
}

impl<C> Applied<C> {
    /// The change that tells all of the edits.
    #[must_use]
    pub const fn change(&self) -> &C {
        &self.change
    }

    /// The events of each edit, one entry for every edit, in order.
    ///
    /// What an edit adds has the [last](Run::last) dot of its entry. An insertion or a put that
    /// replaces what others may have seen ends it by another event, just before. What its own
    /// batch added ends without one. So an edit that finds nothing else to remove, and adds
    /// nothing, has `None`.
    ///
    /// A later edit of the batch may have replaced what an earlier one added.
    #[must_use]
    pub fn events(&self) -> &[Option<Run>] {
        &self.events
    }

    /// Takes the change and the [events](Self::events).
    #[must_use]
    pub fn into_parts(self) -> (C, Vec<Option<Run>>) {
        (self.change, self.events)
    }
}
