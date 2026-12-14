extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use thiserror::Error;

use super::CausalHistory;
use crate::metis::Dot;

/// The typed refusal of an over-budget schedule enumeration.
///
/// The count comes from the counting preflight and is exact below the
/// saturation ceiling; `u64::MAX` means at least that many. The refusal
/// is priced before any schedule materializes: an over-budget family
/// costs one count, never one enumeration.
#[non_exhaustive]
#[derive(Error, Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[error("the interval has at least {count} schedules, exceeding or saturating the caller's budget")]
pub struct ScheduleBudgetExhausted {
    /// The preflight's count: exact below `u64::MAX`, a floor at it.
    pub count: u64,
}

/// The typed refusal of the rank read, split by what it means.
///
/// The two variants are different facts and a caller must not conflate
/// them: [`Exhausted`](Self::Exhausted) is invalid input (the rank
/// provably names no schedule), while
/// [`CountSaturated`](Self::CountSaturated) is a capability boundary at
/// exactly one rank --- under a saturated count every below-ceiling rank
/// still selects exactly (a saturated total proves at least `u64::MAX`
/// schedules exist, and every subtracted branch count is exact by the
/// saturating arithmetic), so only the ceiling rank itself is ambiguous.
#[non_exhaustive]
#[derive(Error, Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScheduleRankRefusal {
    /// The rank is at or beyond the exact count: no schedule bears it.
    #[error("no schedule at rank {rank}: the interval counts exactly {count}")]
    Exhausted {
        /// The refused rank.
        rank: u64,
        /// The exact count, below the saturation ceiling by construction.
        count: u64,
    },
    /// The count saturates the ceiling and the rank *is* the ceiling, the
    /// one value a saturated count cannot place inside or outside the
    /// family.
    #[error("rank {rank} is not decidable: the interval's count saturates the ceiling")]
    CountSaturated {
        /// The refused rank, always the ceiling.
        rank: u64,
    },
}

impl<T> CausalHistory<'_, T> {
    /// Counts the interval's schedules exactly: the enumeration preflight.
    ///
    /// A schedule is a maximal chain of the interval's cut lattice, a
    /// linearization that adjoins one frontier event per step. Shape is the
    /// first defense and the budget the second: a series-parallel interval
    /// is counted by closed arithmetic over its decomposition (round
    /// structures, the epoch protocol's own shape, are ordinal sums of
    /// antichains and always qualify), and every other interval pays the
    /// dynamic program over reachable cuts. Both paths saturate identically
    /// at `u64::MAX`, so the decomposition is observationally silent
    /// (ruling R-105; the agreement is pinned by property). Counting linear
    /// extensions is #P-hard in general and the reachable cut space is
    /// exponential in the interval's concurrency width (PRD 0008); the cure
    /// for the general case is the
    /// [`HistoryBudget`](super::HistoryBudget) the constructor already
    /// enforced, not an algorithm.
    #[must_use]
    pub fn count_schedules(&self) -> u64 {
        self.series_parallel_count().unwrap_or_else(|| {
            let mut memo: BTreeMap<Vec<bool>, u64> = BTreeMap::new();
            self.count_from(&alloc::vec![false; self.len()], &mut memo)
        })
    }

    /// Enumerates every schedule, or refuses with the preflight's count
    /// when the family exceeds `budget` or saturates the ceiling.
    ///
    /// Each schedule is the interval's identities in delivery order; the
    /// family is produced in a deterministic order (depth-first, frontier
    /// in ascending dot order at every step) and every member reaches the
    /// tip. The family is one class under adjacent concurrent swaps and
    /// [`normal_schedule`](Self::normal_schedule) is its least member
    /// (S376); whether two members are *semantically* interchangeable is
    /// the consumer's per-swap preservation proof, never this crate's
    /// claim (R-96).
    ///
    /// # Errors
    ///
    /// [`ScheduleBudgetExhausted`] with the preflight's count, priced
    /// before any schedule materializes. A saturated count (`u64::MAX`)
    /// names a family at or beyond the ceiling, so it refuses at every
    /// budget.
    pub fn schedules(&self, budget: u64) -> Result<Vec<Vec<Dot>>, ScheduleBudgetExhausted> {
        let count = self.count_schedules();
        if count > budget || count == u64::MAX {
            return Err(ScheduleBudgetExhausted { count });
        }
        let mut complete = Vec::new();
        let mut delivered = alloc::vec![false; self.len()];
        let mut chain = Vec::new();
        self.extend_schedules(&mut delivered, &mut chain, &mut complete);
        Ok(complete)
    }

    /// The schedule at `rank`, without materializing the family.
    ///
    /// The order is [`schedules`](Self::schedules)' own (depth-first, the
    /// frontier in ascending dot order at every step), so `schedule_at(k)`
    /// equals the enumeration's `k`-th member wherever the family is
    /// enumerable, and the ranks `0..count_schedules()` are a bijection
    /// with the family. One schedule materializes, so the read composes
    /// with an over-budget refusal instead of dying on it: a caller that
    /// draws ranks uniformly from the count samples the family exactly
    /// uniformly, holding its own randomness (this crate mints none), and
    /// a rank is a replayable name for the schedule it selects. The cost
    /// is one counting dynamic program over reachable cuts (PRD 0008's
    /// honest bound): where the general counting path runs, its memo is
    /// the unranking's own, and the series-parallel shortcut prices only
    /// the count and its refusal, never the walk.
    ///
    /// A saturated count does not close the read: every below-ceiling
    /// rank of a saturated family still selects exactly, because the
    /// walk's invariant (`rank` strictly below the residue's true count)
    /// survives saturating branch counts --- a branch too small to select
    /// carries an exact count, and a saturated branch always admits the
    /// remaining rank. What saturation forecloses is drawing ranks
    /// *uniformly*, since the true count is unknown; that regime stays
    /// behind its own gate.
    ///
    /// A saturated total does not saturate every part. The interval
    /// composes at any reachable cut (`H[b, t] = H[b, c] ; H[c, t]`, the
    /// witness minted by [`tip`](Self::tip) or
    /// [`HistoryWalk::cut`](super::HistoryWalk::cut)), and the family
    /// factorizes with it: the members passing through `c` are exactly
    /// the concatenations of the two halves' schedules (the segmentation
    /// law, ruling R-103). Where each half's count is exact, a caller
    /// unranks the halves independently and the half-rank pair is the
    /// replayable name of one member; the counts are never multiplied,
    /// so nothing widens and nothing saturates. Uniform pair draws are
    /// uniform *within* that stratum only: weighting strata against each
    /// other needs the whole count, which is exactly what saturation
    /// withholds (the depth-strata partition law and the saturated split
    /// are pinned; ruling R-115).
    ///
    /// # Errors
    ///
    /// [`ScheduleRankRefusal::Exhausted`] when the count is exact and
    /// `rank` is at or beyond it, and
    /// [`ScheduleRankRefusal::CountSaturated`] for the one undecidable
    /// ask: the ceiling rank of a family whose count saturates.
    ///
    /// # Panics
    ///
    /// Only if an internal invariant is broken: the two counting paths
    /// agree (ruling R-105), so every in-range rank selects a frontier
    /// event at every step.
    pub fn schedule_at(&self, rank: u64) -> Result<Vec<Dot>, ScheduleRankRefusal> {
        // One dynamic program, not two: the shape shortcut prices only the
        // count (and so the refusals), and where the general path runs, its
        // memo is the unranking's own.
        let mut memo: BTreeMap<Vec<bool>, u64> = BTreeMap::new();
        let count = self
            .series_parallel_count()
            .unwrap_or_else(|| self.count_from(&alloc::vec![false; self.len()], &mut memo));
        if count == u64::MAX {
            if rank == u64::MAX {
                return Err(ScheduleRankRefusal::CountSaturated { rank });
            }
        } else if rank >= count {
            return Err(ScheduleRankRefusal::Exhausted { rank, count });
        }
        // Below the ceiling every completion count is exact: each is at
        // most the whole family's count, so no branch ever saturated.
        let mut delivered = alloc::vec![false; self.len()];
        let mut schedule = Vec::with_capacity(self.len());
        let mut remaining = rank;
        while schedule.len() < self.len() {
            let frontier = self.frontier_indices(&delivered);
            let next = if let [only] = frontier.as_slice() {
                // A forced step selects without counting, so a chain-shaped
                // stretch prices no dynamic program at all.
                *only
            } else {
                let mut selected = None;
                for event in frontier {
                    let mut successor = delivered.clone();
                    successor[event] = true;
                    let completions = self.count_from(&successor, &mut memo);
                    if remaining < completions {
                        selected = Some(event);
                        break;
                    }
                    remaining -= completions;
                }
                selected.expect(
                    "the counting agreement selects a frontier event for every in-range rank",
                )
            };
            delivered[next] = true;
            schedule.push(self.dot_at(next));
        }
        Ok(schedule)
    }

    /// Counts the maximal chains from `cut` to the top, memoized.
    ///
    /// Iterative over an explicit worklist: the reachable cut space is the
    /// cost (PRD 0008), never the call stack, so a long interval cannot
    /// abort a total read by recursion depth.
    fn count_from(&self, cut: &[bool], memo: &mut BTreeMap<Vec<bool>, u64>) -> u64 {
        let mut worklist: Vec<Vec<bool>> = alloc::vec![cut.to_vec()];
        while let Some(state) = worklist.last() {
            if memo.contains_key(state) {
                let _ = worklist.pop();
                continue;
            }
            if state.iter().all(|&present| present) {
                let top = worklist.pop().expect("the worklist holds this state");
                let _ = memo.insert(top, 1);
                continue;
            }
            let mut count = 0u64;
            let mut ready = true;
            let mut missing: Vec<Vec<bool>> = Vec::new();
            for event in self.frontier_indices(state) {
                let mut successor = state.clone();
                successor[event] = true;
                if let Some(&completions) = memo.get(&successor) {
                    count = count.saturating_add(completions);
                } else {
                    ready = false;
                    missing.push(successor);
                }
            }
            if ready {
                let counted = worklist.pop().expect("the worklist holds this state");
                let _ = memo.insert(counted, count);
            } else {
                worklist.append(&mut missing);
            }
        }
        *memo.get(cut).expect("the worklist settled the asked state")
    }

    /// Counts by series-parallel decomposition, or `None` when the interval
    /// is not series-parallel.
    ///
    /// The recursion is the classical one, run over an explicit worklist:
    /// both compositions are pure products, so one saturating accumulator
    /// carries the whole count. Components of the comparability relation
    /// interleave freely (their counts multiply under the interleaving
    /// multinomial, whose factors depend only on part sizes). Components
    /// of the incomparability relation are totally ordered blocks (an
    /// ordinal sum), so their counts multiply bare. A part that neither
    /// relation separates is prime; the caller falls back to the cut
    /// dynamic program. Saturation matches the dynamic program exactly:
    /// every product clamps at `u64::MAX`, and the binomial's intermediate
    /// values are themselves binomials of the final one's prefix, so an
    /// early clamp is sound. Decomposition depth is a heap cost, never a
    /// stack one, exactly as in `count_from`.
    fn series_parallel_count(&self) -> Option<u64> {
        let comparable = |left: usize, right: usize| {
            self.predecessors[left].binary_search(&right).is_ok()
                || self.predecessors[right].binary_search(&left).is_ok()
        };
        let mut count = 1u64;
        let mut worklist: Vec<Vec<usize>> = alloc::vec![(0..self.len()).collect()];
        while let Some(members) = worklist.pop() {
            if members.len() <= 1 {
                continue;
            }
            let parts = connected_parts(&members, comparable);
            if parts.len() > 1 {
                // Parallel composition: independent parts interleave freely.
                let mut remaining = members.len();
                for part in &parts {
                    count = count.saturating_mul(saturating_binomial(remaining, part.len()));
                    remaining -= part.len();
                }
                worklist.extend(parts);
                continue;
            }
            let parts = connected_parts(&members, |left, right| !comparable(left, right));
            if parts.len() > 1 {
                // Series composition: incomparability components are totally
                // ordered blocks, so no interleaving factor exists.
                worklist.extend(parts);
                continue;
            }
            return None;
        }
        Some(count)
    }

    /// Extends `chain` by every frontier event in turn, collecting complete
    /// schedules.
    fn extend_schedules(
        &self,
        delivered: &mut Vec<bool>,
        chain: &mut Vec<Dot>,
        complete: &mut Vec<Vec<Dot>>,
    ) {
        if chain.len() == self.len() {
            complete.push(chain.clone());
            return;
        }
        for event in self.frontier_indices(delivered) {
            delivered[event] = true;
            chain.push(self.dot_at(event));
            self.extend_schedules(delivered, chain, complete);
            let _ = chain.pop();
            delivered[event] = false;
        }
    }
}

/// Partitions `members` into connected components of `adjacent`.
fn connected_parts(members: &[usize], adjacent: impl Fn(usize, usize) -> bool) -> Vec<Vec<usize>> {
    let mut assigned = alloc::vec![false; members.len()];
    let mut parts = Vec::new();
    for seed in 0..members.len() {
        if assigned[seed] {
            continue;
        }
        assigned[seed] = true;
        let mut part = alloc::vec![members[seed]];
        let mut cursor = 0;
        while cursor < part.len() {
            let current = part[cursor];
            cursor += 1;
            for (slot, &candidate) in members.iter().enumerate() {
                if !assigned[slot] && adjacent(current, candidate) {
                    assigned[slot] = true;
                    part.push(candidate);
                }
            }
        }
        part.sort_unstable();
        parts.push(part);
    }
    parts
}

/// The binomial coefficient `C(n, k)`, saturating at `u64::MAX`.
///
/// After step `i` the accumulator is exactly `C(n - k + i, i)`, a binomial
/// itself and monotone in `i`, so the division is exact and a clamp at any
/// step is final.
fn saturating_binomial(n: usize, k: usize) -> u64 {
    let k = k.min(n - k);
    let mut value: u128 = 1;
    for step in 1..=k {
        value = value * ((n - k + step) as u128) / (step as u128);
        if value > u128::from(u64::MAX) {
            return u64::MAX;
        }
    }
    u64::try_from(value).expect("the accumulator was clamped below the ceiling")
}
