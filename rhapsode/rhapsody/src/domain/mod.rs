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
//! use rhapsody::domain::{Domain, DomainLimits, Fingerprint, Record, Writer};
//!
//! #[derive(Clone, PartialEq, Eq)]
//! struct Entry(&'static str);
//! impl Record for Entry {
//!     fn fingerprint(&self) -> Fingerprint {
//!         Fingerprint::of(self.0.as_bytes())
//!     }
//! }
//!
//! let limits = DomainLimits::default();
//! let (mut ada, mut bea) = (Domain::new(limits), Domain::new(limits));
//! let (dot, preview) = ada.write(&Writer::assume_exclusive(1), Entry("draft"), [])?;
//! let change = preview.change();
//! preview.commit()?;
//! let effect = bea.preview(&change)?.commit()?;
//! assert_eq!(effect.added, [dot]);
//! # Ok::<(), rhapsody::domain::DomainError>(())
//! ```
//!
//! Nothing here is bytes. A host can inspect every exchanged value through its accessors, encode
//! its [`Canonical`] records in a format of its own, and reconstruct the value from its parts. The
//! crate `rhapsode` has such a format.
//!
//! Always authenticate peers: any absorbed change can retire arbitrary live dots and advance
//! counters on any station.

mod canonical;
mod change;
mod claim;
mod fingerprint;
mod preview;

use alloc::collections::BTreeMap;
use core::cmp::Ordering;
use core::iter;
use core::num::NonZeroU64;

pub use crate::dots::{DotRuns, Run};
pub use crate::host::{Scope, Writer};
pub use canonical::Canonical;
pub use change::{Atom, Change, Told, Uncovered};
pub use claim::{Claim, Holdings};
pub use fingerprint::{Digest, Fingerprint, Record};
pub use minerva::metis::Dot;
pub use preview::{Effect, Preview, Ready};

use fingerprint::Support;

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
/// Later versions may add fields. Start from [`DomainLimits::default`] or [`Self::UNBOUNDED`], and
/// set those that differ:
///
/// ```
/// use rhapsody::domain::DomainLimits;
///
/// const LIMITS: DomainLimits = DomainLimits::UNBOUNDED.with_max_live(500).with_max_stations(8);
/// assert_eq!((LIMITS.max_live, LIMITS.max_stations), (500, 8));
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct DomainLimits {
    /// Live records.
    pub max_live: usize,
    /// Stations with a dot in the history.
    pub max_stations: usize,
    /// Maximal runs of dots in the history. Each gap costs one.
    pub max_runs: usize,
}

impl DomainLimits {
    /// No ceilings, for a host that counts in terms of its own.
    ///
    /// Such a host refuses by what a [`Preview`] shows, such as [`Preview::learned`] and
    /// [`Preview::live_len`], before it commits. A field added later has no ceiling here either.
    pub const UNBOUNDED: Self = Self {
        max_live: usize::MAX,
        max_stations: usize::MAX,
        max_runs: usize::MAX,
    };

    /// These limits with another [`Self::max_live`].
    #[must_use]
    pub const fn with_max_live(mut self, max_live: usize) -> Self {
        self.max_live = max_live;
        self
    }

    /// These limits with another [`Self::max_stations`].
    #[must_use]
    pub const fn with_max_stations(mut self, max_stations: usize) -> Self {
        self.max_stations = max_stations;
        self
    }

    /// These limits with another [`Self::max_runs`].
    #[must_use]
    pub const fn with_max_runs(mut self, max_runs: usize) -> Self {
        self.max_runs = max_runs;
        self
    }
}

/// 16,384 live records of 1,024 stations, in 65,536 runs.
impl Default for DomainLimits {
    fn default() -> Self {
        Self {
            max_live: 16_384,
            max_stations: 1_024,
            max_runs: 65_536,
        }
    }
}

/// The ceiling that a refused operation would have crossed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Resource {
    /// [`DomainLimits::max_live`].
    Live,
    /// [`DomainLimits::max_stations`].
    Stations,
    /// [`DomainLimits::max_runs`].
    Runs,
}

impl Resource {
    /// The name of the variant in lower case.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Live => "live",
            Self::Stations => "stations",
            Self::Runs => "runs",
        }
    }
}

/// A refused operation. A refusal changes nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum DomainError {
    /// One dot carries two records, so two writers used one station or a
    /// writer resumed from stale state. Retiring the dot settles it.
    #[error("conflicting records for {dot}")]
    Conflict {
        /// The dot written twice.
        dot: Dot,
    },
    /// A local operation names a dot not seen here. Retiring it would destroy
    /// a write in flight.
    #[error("{dot} has not been seen")]
    Unseen {
        /// The unseen dot.
        dot: Dot,
    },
    /// The writer's station has no counter left.
    #[error("station {station} has no counter left")]
    CounterExhausted {
        /// The spent station.
        station: u32,
    },
    /// The result would exceed a ceiling.
    #[error("{required} {} would exceed the limit of {limit}", .resource.name())]
    LimitExceeded {
        /// What there would be too much of.
        resource: Resource,
        /// The applicable ceiling.
        limit: usize,
        /// How much there would be.
        required: usize,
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

/// A record beside its fingerprint, so that no digest update runs caller code.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Held<V> {
    record: V,
    fingerprint: Fingerprint,
}

impl<V: Record> Held<V> {
    fn new(record: V) -> Self {
        let fingerprint = record.fingerprint();
        Self {
            record,
            fingerprint,
        }
    }

    fn agrees_with(&self, told: &Told<V>) -> bool {
        match told {
            Told::Live(record) => *record == self.record,
            Told::Withheld(fingerprint) => *fingerprint == self.fingerprint,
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
    limits: DomainLimits,
}

impl<V: Record> Domain<V> {
    /// Starts an empty domain.
    #[must_use]
    pub const fn new(limits: DomainLimits) -> Self {
        Self {
            live: BTreeMap::new(),
            seen: DotRuns::new(),
            support: Support::new(),
            limits,
        }
    }

    /// The ceilings given to [`Self::new`].
    #[must_use]
    pub const fn limits(&self) -> DomainLimits {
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

    /// The live records of these dots, in ascending dot order.
    ///
    /// Work follows the runs given and what is live in them, not the store.
    ///
    /// ```
    /// # use rhapsody::domain::{Domain, DomainLimits, DotRuns, Fingerprint, Record, Writer};
    /// # #[derive(Clone, PartialEq, Eq)]
    /// # struct Item(u8);
    /// # impl Record for Item {
    /// #     fn fingerprint(&self) -> Fingerprint { Fingerprint::of(&[self.0]) }
    /// # }
    /// let mut store = Domain::new(DomainLimits::default());
    /// let writer = Writer::assume_exclusive(1);
    /// let (d1, p1) = store.write(&writer, Item(1), [])?;
    /// p1.commit()?;
    /// let (d2, p2) = store.write(&writer, Item(2), [d1])?;
    /// p2.commit()?;
    ///
    /// let query = DotRuns::from_iter([d1, d2]);
    /// let live: Vec<_> = store.live_in(&query).map(|(dot, item)| (dot, item.0)).collect();
    /// assert_eq!(live, vec![(d2, 2)]);
    /// # Ok::<(), rhapsody::domain::DomainError>(())
    /// ```
    pub fn live_in(&self, dots: &DotRuns) -> impl Iterator<Item = (Dot, &V)> {
        self.held_in(dots).map(|(dot, held)| (dot, &held.record))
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
    /// [`DomainError::Unseen`] for a replaced dot not seen here, [`DomainError::CounterExhausted`]
    /// after counter `u64::MAX`, and [`DomainError::LimitExceeded`] for too many stations or
    /// runs. Replacing a gone dot is harmless.
    pub fn write(
        &mut self,
        writer: &Writer,
        record: V,
        replaces: impl IntoIterator<Item = Dot>,
    ) -> Result<(Dot, Preview<'_, V>), DomainError> {
        let station = writer.station();
        let dot = match self.seen.latest(station) {
            None => Dot::new(station, NonZeroU64::MIN),
            Some(latest) => {
                crate::dots::next(latest).ok_or(DomainError::CounterExhausted { station })?
            }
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
    /// [`DomainError::Unseen`] for a dot not seen here.
    pub fn retire(
        &mut self,
        dots: impl IntoIterator<Item = Dot>,
    ) -> Result<Preview<'_, V>, DomainError> {
        let removed = self.retirable(dots)?;
        Preview::try_new(self, BTreeMap::new(), removed, DotRuns::new())
    }

    // The live ones among dots that must all have been seen.
    fn retirable(&self, dots: impl IntoIterator<Item = Dot>) -> Result<DotRuns, DomainError> {
        let mut removed = DotRuns::new();
        for dot in dots {
            match self.standing(dot) {
                Standing::Unseen => return Err(DomainError::Unseen { dot }),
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
        let digests = if hidden.is_empty() {
            self.support.digests().clone()
        } else {
            self.support_without(&hidden).into_digests()
        };
        Holdings {
            seen: self.seen.intersection(seen),
            digests,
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
            whole: self.fingerprint(),
        }
    }

    /// The live dots for which a change and this domain have different records, in ascending order.
    ///
    /// [`Self::preview`] refuses the change for the first of them. Once all are
    /// [retired](Self::retire) here, it no longer does.
    ///
    /// ```
    /// # use rhapsody::domain::{Domain, DomainLimits, Fingerprint, Record, Standing, Writer};
    /// # #[derive(Clone, Debug, PartialEq, Eq)]
    /// # struct Item(u8);
    /// # impl Record for Item {
    /// #     fn fingerprint(&self) -> Fingerprint { Fingerprint::of(&[self.0]) }
    /// # }
    /// let mut ada = Domain::new(DomainLimits::default());
    /// let (dot, p1) = ada.write(&Writer::assume_exclusive(1), Item(1), [])?;
    /// p1.commit()?;
    /// // Simulate a stale writer resuming station 1 and minting a conflicting record under `dot`.
    /// let mut stale = Domain::new(DomainLimits::default());
    /// let (_, p2) = stale.write(&Writer::assume_exclusive(1), Item(2), [])?;
    /// let colliding = p2.change();
    /// p2.commit()?;
    ///
    /// let bad: Vec<_> = ada.conflicts(&colliding).collect();
    /// assert_eq!(bad, vec![dot]);
    /// ada.retire(bad)?.commit()?;
    /// assert!(ada.preview(&colliding)?.commit().is_ok());
    /// assert_eq!(ada.standing(dot), Standing::Gone);
    /// # Ok::<(), rhapsody::domain::DomainError>(())
    /// ```
    pub fn conflicts(&self, change: &Change<V>) -> impl Iterator<Item = Dot> {
        let differs = |(dot, told): &(&Dot, &Told<V>)| {
            let held = self.live.get(dot);
            held.is_some_and(|held| !held.agrees_with(told))
        };
        change.told.iter().filter(differs).map(|(&dot, _)| dot)
    }

    // The fingerprint of the exact claim.
    fn fingerprint(&self) -> Fingerprint {
        claim::fingerprint(&self.seen, self.support.digests())
    }

    /// Whether a claim's sender may know something missing here. If so, answer
    /// with a claim as well as with [`Self::changes_since`].
    #[must_use]
    pub fn is_behind(&self, claim: &Claim) -> bool {
        match claim {
            Claim::Exact(peer) => {
                // Comparing runs is cheap, while comparing digests visits records.
                if !self.seen.covers(&peer.seen) {
                    return true;
                }
                let novel = self.seen.difference(&peer.seen);
                let reduced;
                let ours = if novel.is_empty() {
                    self.support.digests()
                } else {
                    reduced = self.support_without(&novel);
                    reduced.digests()
                };
                let theirs = &peer.digests;
                ours != theirs && digest_diffs(ours, theirs).next().is_some()
            }
            Claim::Abridged { whole, .. } => *whole != self.fingerprint(),
        }
    }

    // The dots that a peer has not seen, and the stations whose digests differ over those that it
    // has, each with whether as many are live there.
    fn compare(&self, peer: &Holdings) -> (DotRuns, BTreeMap<u32, bool>) {
        let novel = self.seen.difference(&peer.seen);
        let reduced;
        let ours = if novel.is_empty() {
            self.support.digests()
        } else {
            reduced = self.support_without(&novel);
            reduced.digests()
        };
        let theirs = &peer.digests;
        if ours == theirs {
            return (novel, BTreeMap::new());
        }
        let disputed = digest_diffs(ours, theirs)
            .map(|(station, da, db)| (station, da.live() == db.live()))
            .collect();
        (novel, disputed)
    }

    // The support of the live dots outside `runs`.
    fn support_without(&self, runs: &DotRuns) -> Support {
        let mut support = self.support.clone();
        for (dot, held) in self.held_in(runs) {
            support.subtract(dot, held.fingerprint);
        }
        support
    }

    fn held_in(&self, runs: &DotRuns) -> impl Iterator<Item = (Dot, &Held<V>)> {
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
    /// Returns [`DomainError::Conflict`] if the change and the store disagree on a live dot, or
    /// [`DomainError::LimitExceeded`] if stations or runs would exceed configured ceilings.
    /// Conflicts involving already-retired dots leave no live record to compare.
    pub fn preview(&mut self, change: &Change<V>) -> Result<Preview<'_, V>, DomainError> {
        // Check conflicts on live dots first (conflict takes precedence over limit refusals) and
        // find withheld unseen dots before cloning or fingerprinting any record.
        let mut seen = self.seen.cursor();
        let mut unlearned = DotRuns::new();
        for (&dot, told) in &change.told {
            match (self.live.get(&dot), told) {
                (Some(held), told) if !held.agrees_with(told) => {
                    return Err(DomainError::Conflict { dot });
                }
                (Some(_), _) => {}
                (None, _) if seen.contains(dot) => {}
                (None, Told::Live(_)) => {}
                (None, Told::Withheld(_)) => unlearned.insert(dot.into()),
            }
        }
        let mut learned = change.spans.difference(&self.seen);
        if !unlearned.is_empty() {
            learned = learned.difference(&unlearned);
        }
        preview::check_history(&self.seen, self.limits, &learned)?;

        let mut added = BTreeMap::new();
        if !learned.is_empty() {
            let mut fresh = learned.cursor();
            for (&dot, told) in &change.told {
                if let Told::Live(record) = told
                    && fresh.contains(dot)
                {
                    added.insert(dot, Held::new(record.clone()));
                }
            }
        }
        let gone = self.held_in(&change.spans).map(|(dot, _)| dot);
        let removed = gone.filter(|dot| !change.told.contains_key(dot)).collect();
        Ok(Preview::from_checked(self, added, removed, learned))
    }

    /// Collects what the sender of a claim lacks. See [`Self::changes_beyond`].
    #[must_use]
    pub fn changes_since(&self, claim: &Claim) -> Change<V> {
        match claim {
            Claim::Exact(holdings) => self.changes_beyond(holdings),
            Claim::Abridged { whole, .. } if *whole == self.fingerprint() => Change::default(),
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
    /// lost retirement surfaces on the following round trip, during which [`Self::is_behind`] stays
    /// `true`. Conflicts disappear once either side retires the dot (including via derived
    /// retirement).
    ///
    /// Work scales with runs and live records rather than retired dots.
    #[must_use]
    pub fn changes_beyond(&self, peer: &Holdings) -> Change<V> {
        let (mut spans, disputed) = self.compare(peer);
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
        let mut seen = peer.seen.cursor();
        let told = self.held_in(&spans).map(|(dot, held)| {
            let told = if seen.contains(dot) {
                Told::Withheld(held.fingerprint)
            } else {
                Told::Live(held.record.clone())
            };
            (dot, told)
        });
        let told = told.collect();
        Change { spans, told }
    }

    /// Tells how these dots stand here, and nothing of those not seen.
    ///
    /// It suits any peer. But a removal comes without whatever replaced the record, unless you ask
    /// for that dot too.
    ///
    /// ```
    /// # use rhapsody::domain::{Domain, DomainLimits, DotRuns, Fingerprint, Record, Writer};
    /// # #[derive(Clone, PartialEq, Eq)]
    /// # struct Item(u8);
    /// # impl Record for Item {
    /// #     fn fingerprint(&self) -> Fingerprint { Fingerprint::of(&[self.0]) }
    /// # }
    /// let mut store = Domain::new(DomainLimits::default());
    /// let writer = Writer::assume_exclusive(1);
    /// let (d1, p1) = store.write(&writer, Item(1), [])?;
    /// p1.commit()?;
    /// let (d2, p2) = store.write(&writer, Item(2), [])?;
    /// p2.commit()?;
    ///
    /// let slice = store.changes_about(&DotRuns::from_iter([d2]));
    /// assert_eq!(slice.spans(), &DotRuns::from_iter([d2]));
    /// assert!(!slice.spans().contains(d1));
    /// # Ok::<(), rhapsody::domain::DomainError>(())
    /// ```
    #[must_use]
    pub fn changes_about(&self, dots: &DotRuns) -> Change<V> {
        let spans = dots.intersection(&self.seen);
        let told = self
            .held_in(&spans)
            .map(|(dot, held)| (dot, Told::Live(held.record.clone())));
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

// Yields stations where two digest maps disagree, treating absent stations as `Digest::default()`.
fn digest_diffs<'a>(
    ours: &'a BTreeMap<u32, Digest>,
    theirs: &'a BTreeMap<u32, Digest>,
) -> impl Iterator<Item = (u32, Digest, Digest)> + 'a {
    let (mut a, mut b) = (ours.iter().peekable(), theirs.iter().peekable());
    iter::from_fn(move || {
        loop {
            let (station, da, db) = match (a.peek(), b.peek()) {
                (None, None) => return None,
                (Some(&(&sa, &da)), None) => {
                    a.next();
                    (sa, da, Digest::default())
                }
                (None, Some(&(&sb, &db))) => {
                    b.next();
                    (sb, Digest::default(), db)
                }
                (Some(&(&sa, &da)), Some(&(&sb, &db))) => match sa.cmp(&sb) {
                    Ordering::Equal => {
                        a.next();
                        b.next();
                        (sa, da, db)
                    }
                    Ordering::Less => {
                        a.next();
                        (sa, da, Digest::default())
                    }
                    Ordering::Greater => {
                        b.next();
                        (sb, Digest::default(), db)
                    }
                },
            };
            if da != db {
                return Some((station, da, db));
            }
        }
    })
}
