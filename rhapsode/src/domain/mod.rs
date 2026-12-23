//! A causal store of immutable application records under one shared history.
//!
//! Every dot moves monotonically through `unseen < live < gone` and never regresses. Merging
//! advances each dot to the furthest state known to either replica, so replicas converge once
//! they have admitted the same changes in any order. Record semantics belong to the application.
//!
//! Every mutation first returns a [`Preview`] showing its exact effect before anything mutates.
//! Applications can inspect the post-merge view, schedule derived retirements, and either
//! [commit](Preview::commit) or drop the preview cleanly.
//!
//! ```
//! use rhapsode::domain::{Domain, Limits, Print, Record, Writer};
//!
//! #[derive(Clone, PartialEq, Eq)]
//! struct Entry(&'static str);
//! impl Record for Entry {
//!     fn print(&self) -> Print {
//!         Print::of(self.0.as_bytes())
//!     }
//! }
//!
//! let (mut ada, mut bea) = (Domain::new(Limits::default()), Domain::new(Limits::default()));
//! let (dot, preview) = ada.write(&Writer::assume_exclusive(1), Entry("draft"), [])?;
//! let change = preview.change();
//! preview.commit()?;
//! let effect = bea.preview(&change)?.commit()?;
//! assert_eq!(effect.added, [dot]);
//! # Ok::<(), rhapsode::domain::Error>(())
//! ```
//!
//! This module defines no fixed wire format; every exchanged value can be inspected through its
//! accessors and reconstructed from its parts. Always authenticate peers: any absorbed change can
//! retire arbitrary live dots and advance counters on any station.

mod change;
mod claim;
mod preview;
mod print;

use alloc::collections::BTreeMap;
use core::num::NonZeroU64;

pub use crate::Writer;
pub use crate::dots::{DotRuns, Run};
pub use change::{Atom, Change, Told, Uncovered};
pub use claim::{Claim, Holdings};
pub use minerva::metis::Dot;
pub use preview::{Effect, Preview, Ready};
pub use print::{Digest, Print, Record};

use print::Support;

/// Ceilings on what a [`Domain`] retains.
///
/// Configure matching ceilings across replicas of one domain. A replica with tighter ceilings
/// refuses records that peers admit until enough live records are retired. Seen history is never
/// forgotten, so observed stations and unfilled causal gaps remain counted permanently; leave
/// headroom for the union of stations and gaps across partitions.
///
/// These ceilings bound retained state. Always bound incoming changes during decoding as well,
/// because [`Domain::preview`] clones newly added records before the final live-count check.
///
/// Future versions may add fields; construct from `Limits::default()` and override specific fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Limits {
    /// Live records.
    pub max_live: usize,
    /// Stations with a dot in the history.
    pub max_stations: usize,
    /// Maximal runs of dots in the history. Each gap costs one.
    pub max_runs: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_live: 1_000_000,
            max_stations: 4_096,
            max_runs: 65_536,
        }
    }
}

/// The ceiling that a refused operation would have crossed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Resource {
    /// [`Limits::max_live`].
    Live,
    /// [`Limits::max_stations`].
    Stations,
    /// [`Limits::max_runs`].
    Runs,
}

/// A refused operation. A refusal changes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum Error {
    /// One dot carries two records, so two writers used one station or a
    /// writer resumed from stale state. Retiring the dot settles it.
    #[error("conflicting records for {dot:?}")]
    Conflict {
        /// The dot written twice.
        dot: Dot,
    },
    /// A local operation names a dot not seen here. Retiring it would destroy
    /// a write in flight.
    #[error("{dot:?} has not been seen")]
    Unseen {
        /// The unseen dot.
        dot: Dot,
    },
    /// The writer's station has no counter left.
    #[error("station {station} has no counter left")]
    Exhausted {
        /// The spent station.
        station: u32,
    },
    /// The result would exceed a ceiling.
    #[error("{resource:?} would exceed the limit of {max}")]
    Limit {
        /// What there would be too much of.
        resource: Resource,
        /// The applicable ceiling.
        max: usize,
    },
}

/// Where a dot stands. It only ever moves down this list.
#[derive(Debug, PartialEq, Eq)]
pub enum Standing<'a, V> {
    /// Never heard of, or only as [`Told::Withheld`].
    Unseen,
    /// Written, with its record.
    Live(&'a V),
    /// Retired. It never returns.
    Gone,
}

impl<V> Copy for Standing<'_, V> {}

impl<V> Clone for Standing<'_, V> {
    fn clone(&self) -> Self {
        *self
    }
}

/// A record beside its print, so that no digest update runs caller code.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Held<V> {
    record: V,
    print: Print,
}

impl<V: Record> Held<V> {
    fn new(record: V) -> Self {
        let print = record.print();
        Self { record, print }
    }

    fn agrees_with(&self, told: &Told<V>) -> bool {
        match told {
            Told::Live(record) => *record == self.record,
            Told::Withheld(print) => *print == self.print,
        }
    }
}

/// One replica's records and the history they belong to.
///
/// Persist a [`snapshot`](Self::snapshot) before shipping the changes of a
/// writer that may resume. To restore it, commit it to a new domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Domain<V> {
    live: BTreeMap<Dot, Held<V>>,
    // Every live dot and every gone one.
    seen: DotRuns,
    // Exactly the live dots.
    support: Support,
    limits: Limits,
}

impl<V: Record> Domain<V> {
    /// Starts an empty domain.
    #[must_use]
    pub const fn new(limits: Limits) -> Self {
        Self {
            live: BTreeMap::new(),
            seen: DotRuns::new(),
            support: Support::new(),
            limits,
        }
    }

    /// The ceilings given to [`Self::new`].
    #[must_use]
    pub const fn limits(&self) -> Limits {
        self.limits
    }

    /// Every dot heard of, live or gone.
    #[must_use]
    pub const fn seen(&self) -> &DotRuns {
        &self.seen
    }

    /// Live records in ascending dot order.
    pub fn live(&self) -> impl Iterator<Item = (Dot, &V)> {
        self.live.iter().map(|(&dot, held)| (dot, &held.record))
    }

    /// The number of live records.
    #[must_use]
    pub fn live_len(&self) -> usize {
        self.live.len()
    }

    /// The record of a live dot.
    #[must_use]
    pub fn get(&self, dot: Dot) -> Option<&V> {
        self.live.get(&dot).map(|held| &held.record)
    }

    /// Where a dot stands.
    #[must_use]
    pub fn standing(&self, dot: Dot) -> Standing<'_, V> {
        match self.get(dot) {
            Some(record) => Standing::Live(record),
            None if self.seen.contains(dot) => Standing::Gone,
            None => Standing::Unseen,
        }
    }

    /// Mints the writer's next dot for a record and retires the dots it replaces.
    ///
    /// The dot is spent only by the commit. Ship [`Preview::change`] after it.
    ///
    /// # Errors
    ///
    /// [`Error::Unseen`] for a replaced dot not seen here, [`Error::Exhausted`]
    /// after counter `u64::MAX`, and [`Error::Limit`] for too many stations or
    /// runs. Replacing a gone dot is harmless.
    pub fn write(
        &mut self,
        writer: &Writer,
        record: V,
        replaces: impl IntoIterator<Item = Dot>,
    ) -> Result<(Dot, Preview<'_, V>), Error> {
        let station = writer.0;
        let dot = match self.seen.latest(station) {
            None => Dot::new(station, NonZeroU64::MIN),
            Some(latest) => crate::dots::next(latest).ok_or(Error::Exhausted { station })?,
        };
        let removed = self.retirable(replaces)?;
        let added = BTreeMap::from([(dot, Held::new(record))]);
        let learned = DotRuns::from_iter([dot]);
        Ok((dot, Preview::try_new(self, added, removed, learned)?))
    }

    /// Retires dots without minting one. Retiring a gone dot is harmless.
    ///
    /// # Errors
    ///
    /// [`Error::Unseen`] for a dot not seen here.
    pub fn retire(&mut self, dots: impl IntoIterator<Item = Dot>) -> Result<Preview<'_, V>, Error> {
        let removed = self.retirable(dots)?;
        Preview::try_new(self, BTreeMap::new(), removed, DotRuns::new())
    }

    // The live ones among dots that must all have been seen.
    fn retirable(&self, dots: impl IntoIterator<Item = Dot>) -> Result<DotRuns, Error> {
        let mut removed = DotRuns::new();
        for dot in dots {
            match self.standing(dot) {
                Standing::Unseen => return Err(Error::Unseen { dot }),
                Standing::Live(_) => removed.insert(dot.into()),
                Standing::Gone => {}
            }
        }
        Ok(removed)
    }

    /// Everything held, in outline.
    #[must_use]
    pub fn holdings(&self) -> Holdings {
        Holdings {
            seen: self.seen.clone(),
            digests: self.support.digests().clone(),
        }
    }

    /// The holdings of a store that admits only to these dots.
    ///
    /// They serve a host that abridges its claims in a way of its own. Send
    /// both parts of each [`Digest`]: a sum alone can hide a retirement.
    #[must_use]
    pub fn holdings_within(&self, seen: &DotRuns) -> Holdings {
        let hidden = self.seen.difference(seen);
        Holdings {
            seen: self.seen.difference(&hidden),
            digests: self.support_without(&hidden).digests().clone(),
        }
    }

    /// Describes everything held, so a peer can answer with what is missing.
    #[must_use]
    pub fn claim(&self) -> Claim {
        Claim::Exact(self.holdings())
    }

    /// Describes each station only up to its first gap.
    ///
    /// Its size follows stations alone. The answer repeats what lies past the
    /// gaps, so prefer [`Self::claim`] while that fits.
    #[must_use]
    pub fn abridged_claim(&self) -> Claim {
        let from_one = |run: &Run| run.first().counter() == 1;
        let floors = self.seen.runs().filter(from_one).collect();
        Claim::Abridged {
            part: self.holdings_within(&floors),
            whole: self.print(),
        }
    }

    // The print of the exact claim.
    fn print(&self) -> Print {
        claim::print(&self.seen, self.support.digests())
    }

    /// Whether a claim's sender may know something missing here. If so, answer
    /// with a claim as well as with [`Self::changes_since`].
    #[must_use]
    pub fn lags(&self, claim: &Claim) -> bool {
        match claim {
            Claim::Exact(peer) => {
                let novel = self.seen.difference(&peer.seen);
                !self.seen.covers(&peer.seen) || !self.disputed(&novel, peer).is_empty()
            }
            Claim::Abridged { whole, .. } => *whole != self.print(),
        }
    }

    // Stations whose live dots differ among those that both sides have seen, and
    // whether as many are live. `novel` is what the peer has not seen.
    fn disputed(&self, novel: &DotRuns, peer: &Holdings) -> BTreeMap<u32, bool> {
        let ours = self.support_without(novel);
        let stations = ours.digests().keys().chain(peer.digests.keys());
        let compared = stations.filter_map(|station| {
            let [ours, theirs] = [ours.digests(), &peer.digests]
                .map(|digests| digests.get(station).copied().unwrap_or_default());
            (ours != theirs).then_some((*station, ours.live() == theirs.live()))
        });
        compared.collect()
    }

    // The support of the live dots outside `runs`.
    fn support_without(&self, runs: &DotRuns) -> Support {
        let mut support = self.support.clone();
        for (dot, held) in self.live_in(runs) {
            support.subtract(dot, held.print);
        }
        support
    }

    fn live_in(&self, runs: &DotRuns) -> impl Iterator<Item = (Dot, &Held<V>)> {
        runs.runs()
            .flat_map(|run| self.live.range(run.first()..=run.last()))
            .map(|(&dot, held)| (dot, held))
    }
}

/// Records travel by copy, so these need [`Clone`]. An [`Arc`](alloc::sync::Arc)
/// makes one cheap.
impl<V: Record + Clone> Domain<V> {
    /// Computes the exact effect of applying a peer's change without mutating the store.
    ///
    /// Work scales with the change, what it removes, and the gaps it fills rather than the full
    /// store. Duplicate and overlapping delivery is idempotent.
    ///
    /// If an incoming change names a dot under the local writer's station past
    /// `seen().latest(station)`, the writer may have resumed from stale state (or received
    /// unauthenticated input); check before committing.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Conflict`] if the change and the store disagree on a live dot, or
    /// [`Error::Limit`] if stations or runs would exceed configured ceilings. Conflicts involving
    /// already-retired dots leave no live record to compare.
    pub fn preview(&mut self, change: &Change<V>) -> Result<Preview<'_, V>, Error> {
        let mut added = BTreeMap::new();
        // Burying these would destroy writes that are still on their way.
        let mut unlearned = DotRuns::new();
        for (&dot, told) in &change.told {
            match (self.live.get(&dot), told) {
                (Some(held), told) if !held.agrees_with(told) => {
                    return Err(Error::Conflict { dot });
                }
                (Some(_), _) => {}
                (None, _) if self.seen.contains(dot) => {}
                (None, Told::Live(record)) => {
                    added.insert(dot, Held::new(record.clone()));
                }
                (None, Told::Withheld(_)) => unlearned.insert(dot.into()),
            }
        }
        let gone = self.live_in(&change.spans).map(|(dot, _)| dot);
        let removed = gone.filter(|dot| !change.told.contains_key(dot)).collect();
        let learned = change.spans.difference(&self.seen).difference(&unlearned);
        Preview::try_new(self, added, removed, learned)
    }

    /// Collects what the sender of a claim lacks. See [`Self::changes_beyond`].
    #[must_use]
    pub fn changes_since(&self, claim: &Claim) -> Change<V> {
        match claim {
            Claim::Exact(holdings) => self.changes_beyond(holdings),
            Claim::Abridged { whole, .. } if *whole == self.print() => Change::default(),
            Claim::Abridged { part, .. } => self.changes_beyond(part),
        }
    }

    /// Computes every update that a peer with at least `peer` holdings may lack.
    ///
    /// Includes every dot unseen by `peer`. Where a station's live digests differ, includes
    /// retired spans for that station; if both sides report the same live count and the peer is
    /// not ahead, also includes [`Told::Withheld`] fingerprints for live records so conflicts
    /// surface.
    ///
    /// One round trip repairs missing data (when admitted within limits). A conflict masked by a
    /// lost retirement surfaces on the following round trip, during which [`Self::lags`] stays
    /// `true`. Conflicts disappear once either side retires the dot (including via derived
    /// retirement).
    ///
    /// Work scales with runs and live records rather than retired dots.
    #[must_use]
    pub fn changes_beyond(&self, peer: &Holdings) -> Change<V> {
        let novel = self.seen.difference(&peer.seen);
        let disputed = self.disputed(&novel, peer);
        let mut spans = novel;
        for (station, level) in disputed {
            let mut claimed = peer.seen.runs_of(station);
            let suspect = level && claimed.all(|run| self.seen.holds(run));
            for run in self.seen.runs_of(station) {
                if suspect {
                    spans.insert(run);
                } else {
                    let live = self.live.range(run.first()..=run.last());
                    let gone = run.outside(live.map(|(&dot, _)| dot.into()));
                    gone.for_each(|run| spans.insert(run));
                }
            }
        }
        let told = self.live_in(&spans).map(|(dot, held)| {
            let told = if peer.seen.contains(dot) {
                Told::Withheld(held.print)
            } else {
                Told::Live(held.record.clone())
            };
            (dot, told)
        });
        let told = told.collect();
        Change { spans, told }
    }

    /// Everything held, as one change. A new domain that commits it is equal
    /// to this one under the same limits.
    #[must_use]
    pub fn snapshot(&self) -> Change<V> {
        self.changes_beyond(&Holdings::default())
    }
}
