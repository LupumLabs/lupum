//! The effect of a change, known before it happens.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::ops::Deref;
use core::{iter, mem};

use minerva::metis::Dot;

use super::{Change, Domain, DomainError, DotRuns, Held, Record, Resource, Standing, Told};

/// The exact effect that a change would have on the domain it borrows.
///
/// Dropping a preview leaves no trace. While it is open its domain cannot
/// change, so what it shows is what [`Self::commit`] does.
///
/// ```compile_fail,E0499
/// # use rhapsody::domain::{Domain, DomainError, Record};
/// fn reorder<V: Record>(domain: &mut Domain<V>) -> Result<(), DomainError> {
///     let preview = domain.retire([])?;
///     domain.retire([])?.commit()?; // the first would no longer hold
///     preview.commit()?;
///     Ok(())
/// }
/// ```
///
/// # Derived removals
///
/// An application rule may [retire](Self::retire) more before the commit, such
/// as a note whose subject is gone. Replicas still agree if the rule:
///
/// - reads only the state that the preview shows,
/// - retires in every later state what it retires in one, and
/// - runs until it retires nothing more, since each removal can condemn others.
#[derive(Debug)]
#[must_use = "a preview changes nothing until it is committed"]
pub struct Preview<'a, V> {
    domain: &'a mut Domain<V>,
    // Not seen by the domain, and within `learned`.
    added: BTreeMap<Dot, Held<V>>,
    // Live in the domain.
    removed: DotRuns,
    // Not seen by the domain. Whatever is not added is gone.
    learned: DotRuns,
}

/// What a commit did, in ascending dot order.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Effect<V> {
    /// Dots that became live. Their records are in the domain.
    pub added: Vec<Dot>,
    /// Dots that were live and are gone, with their records.
    pub removed: Vec<(Dot, V)>,
}

/// A validated preview whose [`commit`](Self::commit) is infallible.
///
/// Applications can update secondary indexes between [`Preview::ready`] and [`Self::commit`]:
/// every fallible check happens before `Ready` is constructed, so external indexes never record a
/// change that the domain later refuses, and no further mutations can be added to a `Ready`:
///
/// ```compile_fail,E0596
/// # use rhapsody::domain::{Domain, Dot, DomainError, Record};
/// fn too_late<V: Record>(domain: &mut Domain<V>, dot: Dot) -> Result<(), DomainError> {
///     let mut ready = domain.retire([])?.ready()?;
///     ready.retire(dot);
///     ready.commit();
///     Ok(())
/// }
/// ```
#[derive(Debug)]
#[must_use = "a preview changes nothing until it is committed"]
pub struct Ready<'a, V>(Preview<'a, V>);

impl<'a, V> Deref for Ready<'a, V> {
    type Target = Preview<'a, V>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

pub(super) fn check_history(
    seen: &DotRuns,
    limits: super::DomainLimits,
    learned: &DotRuns,
) -> Result<(), DomainError> {
    // The sums bound the union, so far from the ceilings nothing is looked up.
    let stations = seen.station_count().saturating_add(learned.station_count());
    let runs = seen.run_count().saturating_add(learned.run_count());
    if stations > limits.max_stations || runs > limits.max_runs {
        let (runs, stations) = seen.counts_with(learned);
        check(Resource::Stations, stations, limits.max_stations)?;
        check(Resource::Runs, runs, limits.max_runs)?;
    }
    Ok(())
}

impl<'a, V: Record> Preview<'a, V> {
    // Checks the history that no later narrowing can shrink.
    pub(super) fn try_new(
        domain: &'a mut Domain<V>,
        added: BTreeMap<Dot, Held<V>>,
        removed: DotRuns,
        learned: DotRuns,
    ) -> Result<Self, DomainError> {
        check_history(&domain.seen, domain.limits, &learned)?;
        Ok(Self::from_checked(domain, added, removed, learned))
    }

    // Constructs a preview whose history ceilings were already checked by `check_history`.
    pub(super) fn from_checked(
        domain: &'a mut Domain<V>,
        added: BTreeMap<Dot, Held<V>>,
        removed: DotRuns,
        learned: DotRuns,
    ) -> Self {
        Self {
            domain,
            added,
            removed,
            learned,
        }
    }

    /// The domain as it still is.
    ///
    /// A derived rule must not read it, since replicas reach one state from
    /// different ones. It reads [`Self::live`] instead.
    #[must_use]
    pub const fn before(&self) -> &Domain<V> {
        self.domain
    }

    /// Where a dot would stand after the commit.
    #[must_use]
    pub fn standing(&self, dot: Dot) -> Standing<'_, V> {
        if let Some(held) = self.added.get(&dot) {
            Standing::Live(&held.record)
        } else if self.removed.contains(dot) || self.learned.contains(dot) {
            Standing::Gone
        } else {
            self.domain.standing(dot)
        }
    }

    /// Records that would be live after the commit, in ascending dot order.
    ///
    /// Work follows the store, not the change.
    pub fn live(&self) -> impl Iterator<Item = (Dot, &V)> {
        let mut removed = self.removed.cursor();
        let mut kept = self
            .domain
            .live()
            .filter(move |&(dot, _)| !removed.contains(dot))
            .peekable();
        let mut added = self.added().peekable();
        iter::from_fn(move || {
            let first = |new: &(Dot, &V)| kept.peek().is_none_or(|old| new.0 < old.0);
            added.next_if(first).or_else(|| kept.next())
        })
    }

    /// Records that would become live, in ascending dot order.
    pub fn added(&self) -> impl Iterator<Item = (Dot, &V)> {
        self.added.iter().map(|(&dot, held)| (dot, &held.record))
    }

    /// Live records that would be gone, in ascending dot order.
    pub fn removed(&self) -> impl Iterator<Item = (Dot, &V)> {
        self.domain.live_in(&self.removed)
    }

    /// Dots that the domain would see for the first time, live or already gone.
    #[must_use]
    pub const fn learned(&self) -> &DotRuns {
        &self.learned
    }

    /// The number of records that would be live.
    #[must_use]
    pub fn live_len(&self) -> usize {
        // Each removed dot is a live record, so the cast is exact.
        self.domain.live_len() - self.removed.len() as usize + self.added.len()
    }

    /// Whether a commit would change nothing.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.removed.is_empty() && self.learned.is_empty()
    }

    /// Retires a dot as part of this change, including one it adds.
    ///
    /// Returns whether the dot was live in the state shown. Otherwise nothing
    /// happens.
    pub fn retire(&mut self, dot: Dot) -> bool {
        if self.added.remove(&dot).is_some() {
            return true;
        }
        let live = self.domain.live.contains_key(&dot) && !self.removed.contains(dot);
        if live {
            self.removed.insert(dot.into());
        }
        live
    }

    /// Builds the [`Change`] representing this preview for peers. Call after all derived
    /// retirements have been added, and publish only after persisting/committing.
    #[must_use]
    pub fn change(&self) -> Change<V>
    where
        V: Clone,
    {
        let mut spans = self.learned.clone();
        spans.extend(&self.removed);
        let added = self.added.iter();
        let told = added.map(|(&dot, held)| (dot, Told::Live(held.record.clone())));
        Change {
            spans,
            told: told.collect(),
        }
    }

    /// Ends the removals and makes the last check. See [`Ready`].
    ///
    /// # Errors
    ///
    /// [`DomainError::LimitExceeded`] if too many records would be live, which derived
    /// removals can prevent. The domain is then unchanged.
    pub fn ready(self) -> Result<Ready<'a, V>, DomainError> {
        let max = self.domain.limits.max_live;
        check(Resource::Live, self.live_len(), max)?;
        Ok(Ready(self))
    }

    /// Applies the effect shown, as [`Self::ready`] and [`Ready::commit`] in one.
    ///
    /// # Errors
    ///
    /// As for [`Self::ready`].
    pub fn commit(self) -> Result<Effect<V>, DomainError> {
        Ok(self.ready()?.commit())
    }
}

impl<V: Record> Ready<'_, V> {
    /// Applies the effect shown. It cannot fail, and it runs no caller code.
    pub fn commit(self) -> Effect<V> {
        let Preview {
            domain,
            mut added,
            removed,
            learned,
        } = self.0;
        let mut effect = Effect {
            added: added.keys().copied().collect(),
            removed: Vec::with_capacity(removed.len() as usize),
        };
        for dot in removed.dots() {
            if let Some(held) = domain.live.remove(&dot) {
                domain.support.subtract(dot, held.fingerprint);
                effect.removed.push((dot, held.record));
            }
        }
        for (&dot, held) in &added {
            domain.support.add(dot, held.fingerprint);
        }
        // The two share no dot, so the fewer can go in among the more.
        if domain.live.len() < added.len() {
            mem::swap(&mut domain.live, &mut added);
        }
        domain.live.extend(added);
        domain.seen.absorb(learned);
        effect
    }
}

fn check(resource: Resource, count: usize, limit: usize) -> Result<(), DomainError> {
    if count > limit {
        return Err(DomainError::LimitExceeded {
            resource,
            limit,
            required: count,
        });
    }
    Ok(())
}
