//! The one replica behind every view.

use alloc::collections::BTreeMap;
use alloc::collections::btree_map::{self, Entry};
use alloc::vec::Vec;
use core::borrow::Borrow;
use core::marker::PhantomData;
use core::num::NonZeroU64;
use core::slice;

use super::limits::Counts;
use super::{Applied, Change, Claim, CollectionError, CollectionLimits, Snapshot};
use crate::domain::{
    self, Canonical, Digest, Domain, DomainError, DomainLimits, Dot, DotRuns, Holdings, Preview,
    Ready, Record, Run, Scope, Told, Writer,
};

/// A key, and the record that takes the place of all it has. Without one the key is removed.
pub(super) type Edit<K, R> = (K, Option<R>);

// A change, and the events of each edit that it makes.
type Draft<R> = (domain::Change<R>, Vec<Option<Run>>);

/// One replica of records under keys.
#[derive(Debug)]
pub(super) struct Owner<K, R, F> {
    pub(super) scope: Scope,
    pub(super) station: u32,
    pub(super) limits: CollectionLimits,
    // Without limits of its own, because those here also count keys.
    pub(super) domain: Domain<R>,
    // None for a register, whose one key has every live dot.
    pub(super) index: Option<Index<K, R>>,
    family: PhantomData<F>,
}

/// Which live dots each key has.
#[derive(Debug)]
pub(super) struct Index<K, R> {
    key: fn(&R) -> &K,
    // No key is without dots.
    dots: BTreeMap<K, Dots>,
}

/// Dots in ascending order. Most keys have one, which needs no buffer, and `Many` has at least two.
#[derive(Debug)]
pub(super) enum Dots {
    One(Dot),
    Many(Vec<Dot>),
}

impl Dots {
    pub(super) const fn as_slice(&self) -> &[Dot] {
        match self {
            Self::One(dot) => slice::from_ref(dot),
            Self::Many(dots) => dots.as_slice(),
        }
    }

    /// Takes out one of many, and gives back room, which a key needs only while it is contested.
    fn remove(&mut self, dot: Dot) {
        let Self::Many(dots) = self else { return };
        dots.retain(|other| *other != dot);
        if let [last] = dots[..] {
            *self = Self::One(last);
        } else if dots.len() <= dots.capacity() / 4 {
            dots.shrink_to(dots.len() * 2);
        }
    }
}

impl<K: Ord, R: Record> Index<K, R> {
    pub(super) const fn new(key: fn(&R) -> &K) -> Self {
        Self {
            key,
            dots: BTreeMap::new(),
        }
    }

    /// The keys in ascending order, with the dots of each.
    pub(super) fn iter(&self) -> btree_map::Iter<'_, K, Dots> {
        self.dots.iter()
    }

    pub(super) fn len(&self) -> usize {
        self.dots.len()
    }

    pub(super) fn dots<Q: Ord + ?Sized>(&self, key: &Q) -> &[Dot]
    where
        K: Borrow<Q>,
    {
        self.dots.get(key).map_or(&[], Dots::as_slice)
    }

    /// The most dots of any key.
    fn most(&self) -> usize {
        let counts = self.dots.values().map(|dots| dots.as_slice().len());
        counts.max().unwrap_or(0)
    }

    /// The keys that a preview leaves, and the most dots of any that it touches.
    fn counts_after(&self, preview: &Preview<'_, R>) -> (usize, usize) {
        let mut touched = preview
            .added()
            .map(|(_, record)| ((self.key)(record), 1_isize))
            .chain(
                preview
                    .removed()
                    .map(|(_, record)| ((self.key)(record), -1_isize)),
            );
        let Some((first_key, mut first_delta)) = touched.next() else {
            return (self.dots.len(), 0);
        };
        let mut multi: Option<Vec<(&K, isize)>> = None;
        for (key, delta) in touched {
            if let Some(vec) = &mut multi {
                vec.push((key, delta));
            } else if key == first_key {
                first_delta += delta;
            } else {
                let mut vec = Vec::with_capacity(8);
                vec.push((first_key, first_delta));
                vec.push((key, delta));
                multi = Some(vec);
            }
        }
        if let Some(mut touched) = multi {
            touched.sort_unstable_by(|a, b| a.0.cmp(b.0));
            let (mut keys, mut most) = (self.dots.len(), 0);
            for turns in touched.chunk_by(|one, next| one.0 == next.0) {
                let held = self.dots(turns[0].0).len();
                let left = held.strict_add_signed(turns.iter().map(|turn| turn.1).sum());
                keys = keys + usize::from(left > 0) - usize::from(held > 0);
                most = most.max(left);
            }
            (keys, most)
        } else {
            let held = self.dots(first_key).len();
            let left = held.strict_add_signed(first_delta);
            let keys = self.dots.len() + usize::from(left > 0) - usize::from(held > 0);
            (keys, left)
        }
    }

    fn insert(&mut self, dot: Dot, record: &R)
    where
        K: Clone,
    {
        // Most additions bring a new key, which needs the copy.
        match self.dots.entry((self.key)(record).clone()) {
            Entry::Vacant(free) => {
                free.insert(Dots::One(dot));
            }
            Entry::Occupied(mut held) => match held.get_mut() {
                Dots::One(other) => {
                    let other = *other;
                    let dots = if dot < other {
                        alloc::vec![dot, other]
                    } else {
                        alloc::vec![other, dot]
                    };
                    *held.get_mut() = Dots::Many(dots);
                }
                Dots::Many(dots) => {
                    dots.insert(dots.partition_point(|other| *other < dot), dot);
                }
            },
        }
    }

    fn remove(&mut self, dot: Dot, record: &R) {
        let key = (self.key)(record);
        match self.dots.get_mut(key) {
            Some(held @ Dots::Many(_)) => held.remove(dot),
            _ => drop(self.dots.remove(key)),
        }
    }
}

/// A change that fits. Nothing has moved yet.
#[derive(Debug)]
struct Admitted<'a, K, R> {
    ready: Ready<'a, R>,
    index: Option<&'a mut Index<K, R>>,
}

impl<K: Ord + Clone, R: Record> Admitted<'_, K, R> {
    fn commit(self) {
        if let Some(index) = self.index {
            for (dot, record) in self.ready.removed() {
                index.remove(dot, record);
            }
            for (dot, record) in self.ready.added() {
                index.insert(dot, record);
            }
        }
        self.ready.commit();
    }
}

/// Checked edits that are not made yet.
///
/// Encode or store [`Self::change`] first, since that can fail. Dropping this leaves no trace,
/// and [`Self::commit`] cannot be refused. Send the change only once it is committed: the next
/// edit uses the dots of one that was dropped.
#[derive(Debug)]
#[must_use = "edits change nothing until they are committed"]
pub struct Prepared<'a, K, R, F> {
    admitted: Admitted<'a, K, R>,
    applied: Applied<Change<R, F>>,
}

impl<K: Ord + Clone, R: Record, F> Prepared<'_, K, R, F> {
    /// The change that will tell of the edits.
    #[must_use]
    pub const fn change(&self) -> &Change<R, F> {
        &self.applied.change
    }

    /// The [events](Applied::events) that the commit will report, so that a host can build its
    /// own receipt while that may still fail.
    #[must_use]
    pub fn events(&self) -> &[Option<Run>] {
        self.applied.events()
    }

    /// Makes the edits.
    ///
    /// It compares, copies and drops keys. If one of those panics, discard the replica.
    pub fn commit(self) -> Applied<Change<R, F>> {
        self.admitted.commit();
        self.applied
    }
}

impl<K: Ord + Clone, R: Canonical + Clone, F> Owner<K, R, F> {
    pub(super) const fn new(
        scope: Scope,
        writer: Writer,
        limits: CollectionLimits,
        index: Option<Index<K, R>>,
    ) -> Self {
        Self {
            scope,
            station: writer.station(),
            limits,
            domain: Domain::new(DomainLimits::UNBOUNDED),
            index,
            family: PhantomData,
        }
    }

    pub(super) fn restore(
        snapshot: &Snapshot<R, F>,
        writer: Writer,
        limits: CollectionLimits,
        index: Option<Index<K, R>>,
    ) -> Result<Self, CollectionError> {
        let mut owner = Self::new(snapshot.scope(), writer, limits, index);
        owner.admit(snapshot.records())?.commit();
        Ok(owner)
    }

    /// The index of a view with keys.
    pub(super) const fn index(&self) -> &Index<K, R> {
        self.index.as_ref().expect("only a register has no index")
    }

    pub(super) fn set_limits(&mut self, limits: CollectionLimits) -> Result<(), CollectionError> {
        let (seen, live) = (self.domain.seen(), self.domain.live_len());
        let (keys, versions) = match &self.index {
            Some(index) => (index.dots.len(), index.most()),
            None => (0, live),
        };
        let counts = Counts {
            stations: seen.station_count(),
            runs: seen.run_count(),
            live,
            keys,
            versions,
        };
        counts.check(limits)?;
        self.limits = limits;
        Ok(())
    }

    pub(super) fn snapshot(&self) -> Snapshot<R, F> {
        Snapshot(Change::new(self.scope, self.domain.snapshot()))
    }

    pub(super) fn claim(&self) -> Claim<F> {
        Claim::new(self.scope, self.domain.holdings())
    }

    /// Refuses a peer of another object, or one that knows this writer better than it does.
    fn check_peer(&self, scope: Scope, seen: &DotRuns) -> Result<(), CollectionError> {
        if scope != self.scope {
            return Err(CollectionError::ScopeMismatch {
                expected: self.scope,
                received: scope,
            });
        }
        let station = self.station;
        let [held, incoming] = [self.domain.seen(), seen]
            .map(|seen| seen.latest(station).map_or(0, |dot| dot.counter()));
        if incoming > held {
            return Err(CollectionError::WriterBehind {
                station,
                held,
                incoming,
            });
        }
        Ok(())
    }

    /// Tells the sender of a claim all that it lacks.
    ///
    /// A peer that has seen every event here has seen every retirement, as `draft` sees to, so it
    /// lacks nothing whatever its digests say. They are compared all the same, as a guard against
    /// changes built by hand. A peer that lacks an event may lack a retirement too. Its digests
    /// cannot rule that out, since records can be forged for them to agree, so every retirement
    /// is told again.
    pub(super) fn changes_since(&self, claim: &Claim<F>) -> Result<Change<R, F>, CollectionError> {
        let (seen, theirs) = (self.domain.seen(), claim.holdings.seen());
        self.check_peer(claim.scope, theirs)?;
        let records = if theirs.covers(seen) {
            self.domain.changes_beyond(&claim.holdings)
        } else {
            // No station has as many live dots, so each one here differs from this.
            let unlike = seen
                .stations()
                .map(|station| (station, Digest::new(u64::MAX, 0)));
            let peer = Holdings::from_parts(theirs.clone(), unlike.collect());
            self.domain.changes_beyond(&peer)
        };
        Ok(Change::new(self.scope, records))
    }

    pub(super) fn receive(&mut self, change: &Change<R, F>) -> Result<bool, CollectionError> {
        self.check_peer(change.scope, change.spans())?;
        let admitted = self.admit(&change.records)?;
        let changed = !admitted.ready.is_empty();
        admitted.commit();
        Ok(changed)
    }

    /// Applies a peer's change and returns keys whose membership flipped
    /// (`added`, `removed`), both in strictly ascending order.
    ///
    /// Keys whose membership does not flip are never cloned.
    pub(super) fn receive_set_delta(
        &mut self,
        change: &Change<R, F>,
    ) -> Result<(Vec<K>, Vec<K>), CollectionError> {
        self.check_peer(change.scope, change.spans())?;
        let admitted = self.admit(&change.records)?;
        let mut added = Vec::new();
        let mut removed = Vec::new();
        if let Some(index) = admitted.index.as_deref() {
            let key_of = index.key;
            let mut events = admitted
                .ready
                .added()
                .map(|(_, record)| ((key_of)(record), 1_isize))
                .chain(
                    admitted
                        .ready
                        .removed()
                        .map(|(_, record)| ((key_of)(record), -1_isize)),
                );
            if let Some((first_key, mut first_delta)) = events.next() {
                let mut multi: Option<Vec<(&K, isize)>> = None;
                for (key, delta) in events {
                    if let Some(vec) = &mut multi {
                        vec.push((key, delta));
                    } else if key == first_key {
                        first_delta += delta;
                    } else {
                        let mut vec = Vec::with_capacity(8);
                        vec.push((first_key, first_delta));
                        vec.push((key, delta));
                        multi = Some(vec);
                    }
                }
                if let Some(mut touched) = multi {
                    touched.sort_unstable_by(|a, b| a.0.cmp(b.0));
                    for turns in touched.chunk_by(|one, next| one.0 == next.0) {
                        let key = turns[0].0;
                        let held = index.dots(key).len();
                        let left = held.strict_add_signed(turns.iter().map(|turn| turn.1).sum());
                        match (held > 0, left > 0) {
                            (false, true) => added.push(key.clone()),
                            (true, false) => removed.push(key.clone()),
                            _ => {}
                        }
                    }
                } else {
                    let held = index.dots(first_key).len();
                    let left = held.strict_add_signed(first_delta);
                    match (held > 0, left > 0) {
                        (false, true) => added.push(first_key.clone()),
                        (true, false) => removed.push(first_key.clone()),
                        _ => {}
                    }
                }
            }
        }
        admitted.commit();
        Ok((added, removed))
    }

    /// Applies a peer's change and passes every touched key (sorted ascending
    /// and deduplicated) to `build_delta` after the commit completes.
    pub(super) fn receive_touched_keys<T>(
        &mut self,
        change: &Change<R, F>,
        build_delta: impl FnOnce(&Self, Vec<K>) -> T,
    ) -> Result<T, CollectionError> {
        self.check_peer(change.scope, change.spans())?;
        let admitted = self.admit(&change.records)?;
        let keys: Vec<K> = match admitted.index.as_deref() {
            Some(index) => {
                let key_of = index.key;
                let mut events = admitted
                    .ready
                    .removed()
                    .chain(admitted.ready.added())
                    .map(|(_, record)| (key_of)(record));
                if let Some(first_key) = events.next() {
                    let mut multi: Option<Vec<&K>> = None;
                    for key in events {
                        if let Some(vec) = &mut multi {
                            vec.push(key);
                        } else if key != first_key {
                            let mut vec = Vec::with_capacity(8);
                            vec.push(first_key);
                            vec.push(key);
                            multi = Some(vec);
                        }
                    }
                    if let Some(mut touched) = multi {
                        touched.sort_unstable();
                        touched.dedup();
                        touched.into_iter().cloned().collect()
                    } else {
                        alloc::vec![first_key.clone()]
                    }
                } else {
                    Vec::new()
                }
            }
            None => Vec::new(),
        };
        admitted.commit();
        Ok(build_delta(self, keys))
    }

    pub(super) fn edit(
        &mut self,
        key: K,
        record: Option<R>,
    ) -> Result<Applied<Change<R, F>>, CollectionError> {
        Ok(self.prepare([(key, record)].into_iter())?.commit())
    }

    /// Removes all that a key has. An absent one need not be copied, since that is no edit.
    pub(super) fn remove<Q: Ord + ?Sized>(
        &mut self,
        key: &Q,
    ) -> Result<Applied<Change<R, F>>, CollectionError>
    where
        K: Borrow<Q>,
    {
        let held = self.index().dots.get_key_value(key);
        let Some(key) = held.map(|(key, _)| key.clone()) else {
            return Ok(Applied {
                change: Change::new(self.scope, domain::Change::default()),
                events: [None].into(),
            });
        };
        self.edit(key, None)
    }

    /// Works out edits in order, each upon the last, and holds what they leave to the limits.
    pub(super) fn prepare(
        &mut self,
        edits: impl ExactSizeIterator<Item = Edit<K, R>>,
    ) -> Result<Prepared<'_, K, R, F>, CollectionError> {
        let (records, events) = self.draft(edits)?;
        let change = Change::new(self.scope, records);
        Ok(Prepared {
            admitted: self.admit(&change.records)?,
            applied: Applied { change, events },
        })
    }

    // The one path into the domain. Every refusal comes before the commit.
    fn admit(&mut self, change: &domain::Change<R>) -> Result<Admitted<'_, K, R>, CollectionError> {
        let refusal = |error| match error {
            DomainError::Conflict { dot } => CollectionError::Conflict { dot },
            _ => unreachable!("a domain without limits refuses only conflicts"),
        };
        let index = self.index.as_mut();
        let preview = self.domain.preview(change).map_err(refusal)?;
        let (seen, learned) = (preview.before().seen(), preview.learned());
        let live = preview.live_len();
        // Sums bound the union, and live records bound keys and versions, so far from each
        // ceiling we skip the exact calculation for that dimension.
        let mut counts = Counts {
            stations: seen.station_count().saturating_add(learned.station_count()),
            runs: seen.run_count().saturating_add(learned.run_count()),
            live,
            keys: if index.is_some() { live } else { 0 },
            versions: live,
        };
        if counts.stations > self.limits.max_stations || counts.runs > self.limits.max_runs {
            (counts.runs, counts.stations) = seen.counts_with(learned);
        }
        Counts {
            keys: 0,
            versions: 0,
            ..counts
        }
        .check(self.limits)?;
        if counts.keys > self.limits.max_keys || counts.versions > self.limits.max_versions {
            (counts.keys, counts.versions) = match &index {
                Some(index) => index.counts_after(&preview),
                None => (0, live),
            };
            counts.check(self.limits)?;
        }
        let ready = preview.ready().map_err(refusal)?;
        Ok(Admitted { ready, index })
    }

    // The change that makes these edits, and the events of each.
    //
    // Whoever has seen every event has seen every retirement. A register keeps to that by telling
    // the whole state. Elsewhere a retirement of what others may have seen is an event by itself,
    // before that of what the edit adds. So nothing that was ever live retires anything, and to
    // hear of its end is not to miss what it replaced. An edit that does neither is no event.
    fn draft(
        &self,
        edits: impl ExactSizeIterator<Item = Edit<K, R>>,
    ) -> Result<Draft<R>, CollectionError> {
        let (station, seen) = (self.station, self.domain.seen());
        let mut latest = seen.latest(station);
        let mut mint = || {
            let next = latest.map_or(Some(Dot::new(station, NonZeroU64::MIN)), crate::dots::next);
            latest = Some(next.ok_or(CollectionError::CounterExhausted { station })?);
            Ok::<_, CollectionError>(next)
        };
        // The dot that each edited key has now. The last edit stays out until another comes, so
        // a single one needs no map.
        let (mut edited, mut last_edit) = (BTreeMap::<K, Option<Dot>>::new(), None);
        let mut spans = DotRuns::new();
        let (mut told, mut events) = (BTreeMap::new(), Vec::with_capacity(edits.len()));
        for (key, record) in edits {
            edited.extend(last_edit.take());
            let retires = match (edited.get(&key), &self.index) {
                (Some(own), _) => {
                    // Nobody else has seen it, so its end needs no event.
                    own.iter().for_each(|dot| drop(told.remove(dot)));
                    false
                }
                (None, Some(index)) => {
                    let dots = index.dots(&key);
                    dots.iter().for_each(|dot| spans.insert((*dot).into()));
                    !dots.is_empty()
                }
                (None, None) => record.is_none() && self.domain.live_len() > 0,
            };
            let retired = if retires { mint()? } else { None };
            let added = if record.is_some() { mint()? } else { None };
            let ends = retired.or(added).zip(added.or(retired));
            events.push(ends.and_then(|(first, last)| Run::new(first, last)));
            told.extend(added.zip(record.map(Told::Live)));
            last_edit = Some((key, added));
        }
        let mut made = events.iter().flatten();
        let Some(first) = made.next() else {
            return Ok((domain::Change::default(), events));
        };
        if self.index.is_none() {
            spans = seen.clone();
        }
        let last = made.last().unwrap_or(first);
        spans.insert(Run::new(first.first(), last.last()).expect("a station mints in order"));
        let change = domain::Change::from_parts(spans, told);
        Ok((change.expect("minted dots are spanned"), events))
    }
}

/// What every view offers alike, so that a view spells out only what is its own.
macro_rules! shared {
    ($view:ident<$($record:ident: $bound:ident $(+ $more:ident)*),+>, $change:ty, $claim:ty, $snapshot:ty, $index:expr) => {
        impl<$($record: $bound $(+ $more)*),+> $view<$($record),+> {
            /// Starts an empty replica under a station that has never written to this object.
            #[must_use]
            pub const fn new(scope: Scope, writer: Writer, limits: CollectionLimits) -> Self {
                Self(Owner::new(scope, writer, limits, $index))
            }

            /// Starts from a snapshot, under a fresh station or as the writer that took it.
            ///
            /// A station that has written needs its latest state, or it will give dots twice.
            ///
            /// # Errors
            ///
            /// [`CollectionError::LimitExceeded`] if the state does not fit.
            pub fn restore(
                snapshot: $snapshot,
                writer: Writer,
                limits: CollectionLimits,
            ) -> Result<Self, CollectionError> {
                Owner::restore(&snapshot, writer, limits, $index).map(Self)
            }

            /// The scope of this replica.
            #[must_use]
            pub const fn scope(&self) -> Scope {
                self.0.scope
            }

            /// The station of the writer.
            #[must_use]
            pub const fn station(&self) -> u32 {
                self.0.station
            }

            /// The ceilings on what is retained.
            #[must_use]
            pub const fn limits(&self) -> CollectionLimits {
                self.0.limits
            }

            /// Replaces the ceilings, which peers do not see.
            ///
            /// # Errors
            ///
            /// [`CollectionError::LimitExceeded`] if the present state would not fit.
            pub fn set_limits(&mut self, limits: CollectionLimits) -> Result<(), CollectionError> {
                self.0.set_limits(limits)
            }

            /// Copies the whole state, to keep or for a peer. It suits any replica.
            #[must_use]
            pub fn snapshot(&self) -> $snapshot {
                self.0.snapshot()
            }

            /// Describes what is held, so that a peer can answer with what is missing.
            #[must_use]
            pub fn claim(&self) -> $claim {
                self.0.claim()
            }

            /// Answers a claim with all that its sender lacks, which is nothing if it is level.
            ///
            /// The answer suits its claimant alone, since it leaves out what the claim covers.
            /// Anyone else could learn from it that something was removed, and not what. Send
            /// them a [snapshot](Self::snapshot).
            ///
            /// # Errors
            ///
            /// [`CollectionError::ScopeMismatch`] and [`CollectionError::WriterBehind`]. No limit
            /// applies: the work and the answer grow with what the two replicas hold.
            pub fn changes_since(&self, claim: &$claim) -> Result<$change, CollectionError> {
                self.0.changes_since(claim)
            }

            /// Applies a peer's change, and returns whether that taught this replica anything.
            /// Order and repetition do not matter.
            ///
            /// A lost change can matter, and only the answer to a claim is sure to make up for
            /// it. So a host must exchange claims, and not changes alone. [The type](Self) says
            /// what a replica may show until then.
            ///
            /// A truthful sender is a premise, so authenticate peers first. A change built by
            /// hand can remove anything, and one that retires a dot without bringing a new one
            /// can leave two replicas different with equal digests, which no claim between them
            /// then shows. Two records under one dot are noticed only while both survive.
            ///
            /// Applying it compares, copies and drops records. If one of those panics, discard
            /// this replica.
            ///
            /// # Errors
            ///
            /// [`CollectionError::ScopeMismatch`], [`CollectionError::WriterBehind`],
            /// [`CollectionError::Conflict`], and [`CollectionError::LimitExceeded`] if the merged
            /// state would not fit. The change by itself is never measured: an answer can have more
            /// runs than either replica may hold. So bound what is decoded.
            pub fn receive(&mut self, change: &$change) -> Result<bool, CollectionError> {
                self.0.receive(change)
            }
        }
    };
}
pub(super) use shared;
