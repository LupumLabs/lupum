extern crate alloc;

mod schedule;
mod walk;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use thiserror::Error;

use super::{ClosedCut, Dot, Event, VersionVector};

pub use schedule::{ScheduleBudgetExhausted, ScheduleRankRefusal};
pub use walk::{HistoryWalk, WalkError};

/// Maximum occurrences a [`CausalHistory`] may retain.
///
/// The budget counts retained causal identities, not stations, dependency
/// coordinates, or bytes. It is the caller's acknowledged price ceiling
/// for the combinatorial reads: on an interval that is not
/// series-parallel, [`CausalHistory::count_schedules`] visits every
/// reachable cut, and the cut space is exponential in the interval's
/// concurrency width (PRD 0008 records the #P bound the budget prices
/// rather than removes); a series-parallel interval counts by closed
/// arithmetic without visiting the cut space (ruling R-105). Construction
/// and the frontier reads stay polynomial; the budget still binds them so
/// one validated value is total under every read it exposes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HistoryBudget(usize);

impl HistoryBudget {
    /// Builds a budget retaining at most `max_events` occurrences.
    #[must_use]
    pub const fn new(max_events: usize) -> Self {
        Self(max_events)
    }

    /// Maximum occurrences a history under this budget may retain.
    #[must_use]
    pub const fn max_events(self) -> usize {
        self.0
    }
}

/// Why a claimed base-relative interval is not a closed causal history.
///
/// The derived `Ord` fixes the report: [`CausalHistory::try_new`] returns
/// the least error of the earliest failing phase, so validation is
/// independent of input order (pinned by property). Identity errors (the
/// first four variants) precede the budget refusal, which precedes the
/// closure errors (the last two).
#[non_exhaustive]
#[derive(Error, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HistoryError {
    /// The event's dependency vector carries no nonzero self-coordinate,
    /// so the event has no causal identity.
    #[error("history event on station {station} carries no self-coordinate")]
    MissingSelfCoordinate {
        /// The authoring station whose coordinate is missing.
        station: u32,
    },
    /// The occurrence is already summarized by the declared base.
    #[error("history occurrence {dot} is at or below the declared base")]
    OccurrenceAtOrBelowBase {
        /// The occurrence the base already summarizes.
        dot: Dot,
    },
    /// Identical inputs repeat one causal identity.
    #[error("history occurrence {dot} is supplied more than once")]
    DuplicateOccurrence {
        /// The repeated causal identity.
        dot: Dot,
    },
    /// Disagreeing inputs contest one causal identity.
    #[error("history occurrence {dot} is contested by disagreeing inputs")]
    ConflictingOccurrence {
        /// The contested causal identity.
        dot: Dot,
    },
    /// The retained evidence exceeds the caller's [`HistoryBudget`].
    #[error("history retains {retained} occurrences, beyond the budget's {max_events}")]
    EvidenceBeyondBudget {
        /// The occurrences the interval would retain.
        retained: usize,
        /// The budget the caller declared.
        max_events: usize,
    },
    /// A dependency coordinate above the base has no retained occurrence.
    #[error(
        "history occurrence {event} claims {missing}, which is neither retained nor summarized"
    )]
    MissingPredecessor {
        /// The claiming occurrence.
        event: Dot,
        /// The claimed coordinate no retained occurrence covers.
        missing: Dot,
    },
    /// The event claims an occurrence whose own testimony does not happen
    /// before the event's, so the claim proves no precedence.
    #[error("history occurrence {event} claims {claimed} without dominating its testimony")]
    UndominatedClaim {
        /// The claiming occurrence.
        event: Dot,
        /// The claimed occurrence whose testimony is not dominated.
        claimed: Dot,
    },
}

/// Keeps the least error, so the identity phase reports one deterministic
/// failure for any input order.
fn note(slot: &mut Option<HistoryError>, error: HistoryError) {
    if slot.is_none_or(|existing| error < existing) {
        *slot = Some(error);
    }
}

/// One validated history interval above a causally closed base.
///
/// The value is `witnessed base + finite evidence closed above that base`.
/// Construction is the only path to it: no `is_closed` read exists because
/// no unclosed value does. [`try_new`](Self::try_new) establishes that
/// every retained occurrence lies strictly above the base; that causal
/// identities are unique, with identical repetition and disagreeing content
/// as distinct refusals; that every dependency coordinate above the base is
/// retained whole, because a vector coordinate summarizes a prefix and
/// never a sparse dot set; that every above-base claim is dominated, so
/// precedence strictly descends the vector order and the interval is
/// acyclic by theorem; and that the tip is derived, never declared. The
/// reads are then total over the validated value. This is the public
/// refinement of the S375/S376 specification models, which stay in the
/// suite as its oracles (ruling R-98).
///
/// # The base is a witness, not a parameter
///
/// The declared base is a [`ClosedCut`]: a coordinate proven to be a
/// down-set of one shared history. A bare [`Cut`](crate::metis::Cut) proves
/// per-station gap freedom only, and validating an interval above an
/// unclosed base would certify order the summarized region contradicts
/// (R-95). Non-genesis bases come from the witness's own constructor set or
/// from this type's closure theorem: [`tip`](Self::tip) and
/// [`HistoryWalk::cut`] mint the witness for every reachable cut, so a
/// consumer composes `H[b, c] ; H[c, t]` without replaying the summarized
/// prefix (the S375 decomposition law, pinned by property).
///
/// # Order is derived, never declared
///
/// The interval's strict order comes from dependency vectors alone; no
/// caller supplies an edge set and the causal gate is never consulted. Two
/// retained events are ordered exactly when one's identity coordinate is
/// covered by the other's vector, and concurrent otherwise.
///
/// # What this type deliberately is not
///
/// Read-only and process-local: no persistence, no codec, no transport, no
/// protocol meaning, and no semantic commutation claim. A payload fold may
/// distinguish two schedules of one class; whether it may is the consumer's
/// per-swap preservation proof, never this crate's (R-96). Untrusted
/// fragment evidence crossing a process boundary needs the decoder this
/// type does not carry (axis 14 keeps that gate).
#[derive(Debug)]
pub struct CausalHistory<'a, T> {
    /// The witnessed base: causal knowledge summarized before the interval.
    base: ClosedCut,
    /// The derived tip: the base joined with every retained dependency
    /// vector, closed by the construction theorem.
    tip: ClosedCut,
    /// Retained causal identities, ascending; positions index `events` and
    /// `predecessors`.
    dots: Vec<Dot>,
    /// Retained events in dot order.
    events: Vec<&'a Event<T>>,
    /// Strict predecessors of each retained event, by position.
    predecessors: Vec<Vec<usize>>,
}

impl<'a, T: PartialEq> CausalHistory<'a, T> {
    /// Validates a claimed interval above a witnessed base.
    ///
    /// Construction is the abstraction boundary. The refusal is the least
    /// [`HistoryError`] of the earliest failing phase, deterministic in
    /// every input order.
    ///
    /// # Errors
    ///
    /// [`HistoryError`], one variant per invalid state; the budget refusal
    /// carries the exact retained count.
    ///
    /// # Panics
    ///
    /// Only if an internal invariant is broken: the closure scan forms a
    /// successor coordinate solely above a base entry, where the counter is
    /// nonzero by construction.
    pub fn try_new(
        base: ClosedCut,
        events: impl IntoIterator<Item = &'a Event<T>>,
        budget: HistoryBudget,
    ) -> Result<Self, HistoryError> {
        let base_vector = base.as_vector();

        // Identity phase: derive each occurrence's dot and bucket by
        // identity, reporting the least error over the whole input.
        let mut buckets: BTreeMap<Dot, Vec<&'a Event<T>>> = BTreeMap::new();
        let mut worst: Option<HistoryError> = None;
        for event in events {
            let station = event.stamp.station_id();
            match Dot::from_parts(station, event.deps.get(station)) {
                Ok(dot) => buckets.entry(dot).or_default().push(event),
                Err(_) => note(&mut worst, HistoryError::MissingSelfCoordinate { station }),
            }
        }
        for (&dot, bucket) in &buckets {
            if dot.counter() <= base_vector.get(dot.station()) {
                note(&mut worst, HistoryError::OccurrenceAtOrBelowBase { dot });
            }
            if bucket.len() > 1 {
                let error = if bucket.iter().all(|event| *event == bucket[0]) {
                    HistoryError::DuplicateOccurrence { dot }
                } else {
                    HistoryError::ConflictingOccurrence { dot }
                };
                note(&mut worst, error);
            }
        }
        if let Some(error) = worst {
            return Err(error);
        }

        // The resource bound is explicit and constructor-enforced, so every
        // read below is total over validated values at the caller's own
        // acknowledged price.
        if buckets.len() > budget.max_events() {
            return Err(HistoryError::EvidenceBeyondBudget {
                retained: buckets.len(),
                max_events: budget.max_events(),
            });
        }

        // Closure phase, in dot order: every claimed coordinate above the
        // base is retained, and every retained claim proves precedence by
        // its own testimony. The second check is what makes acyclicity a
        // theorem: predecessor edges strictly descend the vector order,
        // which is well founded.
        for (&dot, bucket) in &buckets {
            let event = bucket[0];
            for (station, claimed) in &event.deps {
                let summarized = base_vector.get(station);
                if claimed <= summarized {
                    // The base satisfies the claim whole, including at the
                    // counter ceiling, where a saturating successor would
                    // fabricate an above-base coordinate.
                    continue;
                }
                for counter in (summarized + 1)..=claimed {
                    let needed = Dot::from_parts(station, counter)
                        .expect("a coordinate above a base entry is nonzero");
                    if needed == dot {
                        continue;
                    }
                    let Some(held) = buckets.get(&needed) else {
                        return Err(HistoryError::MissingPredecessor {
                            event: dot,
                            missing: needed,
                        });
                    };
                    if !held[0].deps.happens_before(&event.deps) {
                        return Err(HistoryError::UndominatedClaim {
                            event: dot,
                            claimed: needed,
                        });
                    }
                }
            }
        }

        let dots: Vec<Dot> = buckets.keys().copied().collect();
        let events: Vec<&'a Event<T>> = buckets.values().map(|bucket| bucket[0]).collect();
        let tip_vector = events
            .iter()
            .fold(base_vector.clone(), |tip, event| tip.merge(&event.deps));
        let predecessors = events
            .iter()
            .zip(&dots)
            .map(|(event, &own)| {
                dots.iter()
                    .enumerate()
                    .filter_map(|(index, &candidate)| {
                        (candidate != own
                            && event.deps.get(candidate.station()) >= candidate.counter())
                        .then_some(index)
                    })
                    .collect()
            })
            .collect();

        // Closed by the construction theorem: every cause of a covered
        // event is at or below the base (its witness) or retained, and
        // retention above the base is per-station contiguous, so the tip is
        // a gap-free down-set of the shared history.
        let tip = ClosedCut::from_witnessed(tip_vector);

        Ok(Self {
            base,
            tip,
            dots,
            events,
            predecessors,
        })
    }
}

impl<'a, T> CausalHistory<'a, T> {
    /// The witnessed base: causal knowledge summarized before the interval.
    #[must_use]
    pub const fn base(&self) -> &ClosedCut {
        &self.base
    }

    /// The derived tip: the least closed cut covering the base and every
    /// retained occurrence.
    ///
    /// A witness by the construction theorem, so `H[b, t] = H[b, c] ;
    /// H[c, t]` composes through [`try_new`](Self::try_new) with no replay
    /// of this interval's own evidence: the next interval's base is this
    /// one's tip.
    #[must_use]
    pub const fn tip(&self) -> &ClosedCut {
        &self.tip
    }

    /// The number of retained occurrences.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.dots.len()
    }

    /// Whether the interval retains no occurrence, so base and tip agree.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.dots.is_empty()
    }

    /// The retained causal identities, ascending.
    pub fn dots(&self) -> impl Iterator<Item = Dot> + '_ {
        self.dots.iter().copied()
    }

    /// The retained events, in dot order.
    pub fn events(&self) -> impl Iterator<Item = &'a Event<T>> + '_ {
        self.events.iter().copied()
    }

    /// The retained event carrying `dot`, if the interval retains it.
    #[must_use]
    pub fn event_of(&self, dot: Dot) -> Option<&'a Event<T>> {
        self.position(dot).map(|index| self.events[index])
    }

    /// A fresh traversal of the interval, starting at the base.
    #[must_use]
    pub fn walk(&self) -> HistoryWalk<'_, 'a, T> {
        HistoryWalk::new(self)
    }

    /// Partitions the interval into causal antichains by repeatedly taking
    /// the whole frontier.
    ///
    /// Each layer is pairwise concurrent, every event's strict predecessors
    /// lie in earlier layers, and the layers exhaust the interval (a
    /// validated interval is acyclic by theorem, so a residue always has a
    /// frontier). `O(n^2)` in retained occurrences.
    ///
    /// # Panics
    ///
    /// Only if an internal invariant is broken: dominated claims descend a
    /// well-founded order, so a validated residue always has a frontier.
    #[must_use]
    pub fn layers(&self) -> Vec<Vec<Dot>> {
        let mut delivered = alloc::vec![false; self.events.len()];
        let mut layers = Vec::new();
        while delivered.iter().any(|&present| !present) {
            let layer = self.frontier_indices(&delivered);
            assert!(
                !layer.is_empty(),
                "dominated claims descend a well-founded order, so a residue has a frontier"
            );
            for &event in &layer {
                delivered[event] = true;
            }
            layers.push(layer.iter().map(|&event| self.dots[event]).collect());
        }
        layers
    }

    /// The stamp-lexicographic least schedule: the class's normal form.
    ///
    /// Computed by the `Kairos`-greedy rule --- at every cut, deliver the
    /// stamp-minimal frontier event --- which S376 proves equal to the
    /// least schedule of the whole family, and equal to a causal buffer's
    /// full drain above the same base. Deterministic mechanism, not policy,
    /// and `O(n^2)`; no budget because no family materializes.
    ///
    /// # Panics
    ///
    /// Only if an internal invariant is broken: a validated residue always
    /// has a frontier, so the greedy step always finds a minimum.
    #[must_use]
    pub fn normal_schedule(&self) -> Vec<Dot> {
        let mut delivered = alloc::vec![false; self.events.len()];
        let mut schedule = Vec::with_capacity(self.events.len());
        while schedule.len() < self.events.len() {
            let next = self
                .frontier_indices(&delivered)
                .into_iter()
                .min_by_key(|&event| self.events[event].stamp)
                .expect("a validated residue has a frontier");
            delivered[next] = true;
            schedule.push(self.dots[next]);
        }
        schedule
    }

    /// The position of `dot` among the retained identities.
    fn position(&self, dot: Dot) -> Option<usize> {
        self.dots.binary_search(&dot).ok()
    }

    /// The retained identity at `position`.
    fn dot_at(&self, position: usize) -> Dot {
        self.dots[position]
    }

    /// Strict predecessors of the event at `position`.
    fn predecessors_of(&self, position: usize) -> &[usize] {
        &self.predecessors[position]
    }

    /// The retained event at `position`.
    fn event_at(&self, position: usize) -> &'a Event<T> {
        self.events[position]
    }

    /// The minimal complement of one reachable down-set, by position.
    fn frontier_indices(&self, delivered: &[bool]) -> Vec<usize> {
        self.predecessors
            .iter()
            .enumerate()
            .filter_map(|(event, predecessors)| {
                (!delivered[event]
                    && predecessors
                        .iter()
                        .all(|&predecessor| delivered[predecessor]))
                .then_some(event)
            })
            .collect()
    }

    /// The vector coordinate of one down-set, above the base.
    fn cut_vector(&self, delivered: &[bool]) -> VersionVector {
        let mut cut = self.base.as_vector().clone();
        for (&dot, &present) in self.dots.iter().zip(delivered) {
            if present {
                cut.observe(dot.station(), dot.counter());
            }
        }
        cut
    }
}
