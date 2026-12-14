//! Run-coalesced identity-plane behavior and value semantics.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use core::num::NonZeroU64;

use super::fiber::{PAGE_LEN, PAGE_LEN_U64, Page, StationFiber, page_slot};
use super::slot::{LIVE_CAP, RawHandle, Slot};

use super::super::placement::{Anchor, Dot, Locus};
use super::super::wire::{apply_chain_step, chain_step};
use crate::metis::dot::RawDot;

/// The run-coalesced interned identity plane: the skeleton's `dot -> Locus`
/// carrier.
///
/// Reads are `&self`, writes are `&mut self`, and nothing here is interior
/// mutable (the C8 constraint the maintained coordinates already obey).
#[derive(Clone, Debug, Default)]
pub(in crate::metis::rhapsody) struct IdentityPlane {
    /// Per station, its paged fiber of slots.
    stations: BTreeMap<u32, StationFiber>,
    /// The locus column, indexed by handle: chain heads and unchained
    /// entries only (a stepped element pays no column entry). A retired
    /// handle's slot is stale until the free list reuses it; no live
    /// explicit slot points at a stale entry.
    loci: Vec<Locus>,
    /// Retired handles, reused by the next intern so excision does not leak
    /// the column.
    free: Vec<RawHandle>,
    /// Live entry count, explicit and stepped alike.
    len: usize,
}

impl IdentityPlane {
    /// The empty plane.
    pub(in crate::metis::rhapsody) const fn new() -> Self {
        Self {
            stations: BTreeMap::new(),
            loci: Vec::new(),
            free: Vec::new(),
            len: 0,
        }
    }

    /// Live entries.
    pub(in crate::metis::rhapsody) const fn len(&self) -> usize {
        self.len
    }

    /// Whether the plane holds nothing.
    pub(in crate::metis::rhapsody) const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Whether `additional` more live entries fit under the live-entry
    /// ceiling: the one authoritative capacity read, shared by the bulk
    /// insert's refusal and the degrade path's all-or-nothing preflight
    /// (a per-dot fallback that outran the ceiling mid-run would weave a
    /// partial run; the S211 gate review's round-two finding).
    pub(in crate::metis::rhapsody) const fn has_capacity_for(&self, additional: usize) -> bool {
        // Saturating: an absurd `additional` must refuse, not overflow.
        self.len.saturating_add(additional) <= LIVE_CAP
    }

    /// Whether `dot` has an entry.
    pub(in crate::metis::rhapsody) fn contains(&self, dot: Dot) -> bool {
        let (station, index) = (dot.station(), dot.counter());
        let (page_number, slot) = page_slot(index);
        self.stations
            .get(&station)
            .and_then(|fiber| fiber.page(page_number))
            .is_some_and(|page| !page.slots[slot].is_empty())
    }

    /// The locus at `slot` of `page` (one fiber page of `station`), which
    /// must be occupied: an explicit slot reads the column; a stepped slot
    /// walks back to the nearest explicit slot and folds the chain law
    /// forward. The walk stays inside the page (slot zero never steps and a
    /// step's predecessor is always occupied, the two structural bounds),
    /// so materialization costs at most `PAGE_LEN - 1` step folds.
    fn materialize(&self, station: u32, page_number: u64, page: &Page, slot: usize) -> Locus {
        let mut explicit = slot;
        let handle = loop {
            if let Some(handle) = page.slots[explicit].as_explicit() {
                break handle;
            }
            debug_assert!(explicit > 0, "slot zero of a page is always explicit");
            explicit -= 1;
        };
        let mut locus = self.loci[handle.index()];
        // Dot index of slot `k` is `page_number * PAGE_LEN + k + 1`, so the
        // predecessor of slot `k`'s dot has index `page_number * PAGE_LEN + k`.
        for (k, entry) in page
            .slots
            .iter()
            .enumerate()
            .take(slot + 1)
            .skip(explicit + 1)
        {
            let step = entry
                .as_step()
                .expect("the walk back stopped at the nearest explicit slot");
            let prev_dot = (station, page_number * PAGE_LEN_U64 + k as u64);
            locus = apply_chain_step(prev_dot, &locus, step);
        }
        locus
    }

    /// The anchor of `dot`'s locus, if present, in constant time in the
    /// document (one station-map probe plus page arithmetic): a stepped
    /// slot is anchored `After` its predecessor by the chain law itself
    /// (`apply_chain_step` constructs exactly that anchor), and an explicit
    /// slot reads its column entry directly, so neither arm pays the
    /// walk-back materialization [`get`](Self::get) may. The read the
    /// coalesced child plane's chain-child probe rides (arc 11 phase four).
    pub(in crate::metis::rhapsody) fn anchor_of(&self, dot: &Dot) -> Option<Anchor> {
        let (station, index) = (dot.station(), dot.counter());
        let (page_number, slot) = page_slot(index);
        let page = self.stations.get(&station)?.page(page_number)?;
        let entry = page.slots[slot];
        if let Some(handle) = entry.as_explicit() {
            return Some(self.loci[handle.index()].anchor);
        }
        if entry.as_step().is_some() {
            return Some(Anchor::After(RawDot {
                station,
                counter: index - 1,
            }));
        }
        None
    }

    /// The locus of `dot`, if present, materialized by value (a stepped
    /// entry has no stored `Locus` to lend a reference to).
    pub(in crate::metis::rhapsody) fn get(&self, dot: &Dot) -> Option<Locus> {
        let (station, index) = (dot.station(), dot.counter());
        let (page_number, slot) = page_slot(index);
        let page = self.stations.get(&station)?.page(page_number)?;
        if page.slots[slot].is_empty() {
            return None;
        }
        Some(self.materialize(station, page_number, page, slot))
    }

    /// Interns one locus into the column, reusing a retired handle first.
    /// Total while live entries respect [`LIVE_CAP`]: the column holds one
    /// entry per explicit slot plus the free list, so its next index stays
    /// under the handle payload's ceiling.
    fn intern(&mut self, locus: Locus) -> RawHandle {
        if let Some(handle) = self.free.pop() {
            self.loci[handle.index()] = locus;
            handle
        } else {
            let handle = RawHandle::from_index(self.loci.len())
                .expect("the live-entry cap reserves column capacity for every explicit slot");
            self.loci.push(locus);
            handle
        }
    }

    /// Records `dot`'s locus, returning whether it was fresh. Refuses (no
    /// change) an occupied slot and the [`LIVE_CAP`] ceiling (which the
    /// wire's saturating count already treats as unrepresentable in
    /// memory, and which is what keeps removal's re-materialization
    /// total). The non-dot index `0` needs no arm: [`Dot`] carries that
    /// law (ruling R-91).
    ///
    /// The entry coalesces when it can: past slot zero, with the
    /// predecessor slot occupied and the locus continuing its chain under
    /// the codec's own law ([`chain_step`]), the slot stores the inline
    /// rank step and the column is untouched; everything else interns an
    /// explicit entry. A predecessor arriving later never re-compresses an
    /// explicit follower: the spelling is layout, not value.
    pub(in crate::metis::rhapsody) fn insert(&mut self, dot: Dot, locus: Locus) -> bool {
        self.insert_inner(dot, locus, None)
    }

    /// Folds ascending `(dot, locus)` entries in, rolling the predecessor
    /// forward so a chain interior's spelling probe is `O(1)` instead of a
    /// walk back over its whole run: the build-from-parts paths (decode,
    /// the pure merge, restriction) stay linear in the skeleton. The hint
    /// rolls only across an entry this fold itself just recorded (a
    /// refused duplicate drops it), so it always equals the stored
    /// predecessor's materialization.
    pub(in crate::metis::rhapsody) fn extend_ascending(
        &mut self,
        entries: impl IntoIterator<Item = (Dot, Locus)>,
    ) {
        let mut prev: Option<(Dot, Locus)> = None;
        for (dot, locus) in entries {
            let hint = match &prev {
                Some((prev_dot, prev_locus))
                    if prev_dot.station() == dot.station()
                        && prev_dot.counter().checked_add(1) == Some(dot.counter()) =>
                {
                    Some(prev_locus)
                }
                _ => None,
            };
            prev = if self.insert_inner(dot, locus, hint) {
                Some((dot, locus))
            } else {
                None
            };
        }
    }

    /// [`insert`](Self::insert)'s body. `prev_hint`, when supplied, must be
    /// the materialized locus of `dot`'s immediate predecessor as stored
    /// (the [`extend_ascending`](Self::extend_ascending) rolling duty); it
    /// replaces the walk-back materialization and nothing else, so a wrong
    /// hint could only mis-spell, never mis-value, and no caller can be
    /// wrong (the only hinting caller rolls the value it just stored).
    fn insert_inner(&mut self, dot: Dot, locus: Locus, prev_hint: Option<&Locus>) -> bool {
        let (station, index) = (dot.station(), dot.counter());
        if self.len >= LIVE_CAP {
            return false;
        }
        let (page_number, slot) = page_slot(index);
        // One immutable probe decides the refusal and the spelling.
        let mut inline: Option<Slot> = None;
        if let Some(page) = self
            .stations
            .get(&station)
            .and_then(|fiber| fiber.page(page_number))
        {
            if !page.slots[slot].is_empty() {
                return false;
            }
            if slot > 0 && !page.slots[slot - 1].is_empty() {
                let prev_dot = (station, index - 1);
                let step = prev_hint.map_or_else(
                    || {
                        let prev = self.materialize(station, page_number, page, slot - 1);
                        chain_step(prev_dot, &prev, (station, index), &locus)
                    },
                    |prev| chain_step(prev_dot, prev, (station, index), &locus),
                );
                inline = step.and_then(Slot::step);
            }
        }
        let entry = inline.unwrap_or_else(|| Slot::explicit(self.intern(locus)));
        let page = self
            .stations
            .entry(station)
            .or_default()
            .page_mut_or_create(page_number);
        page.slots[slot] = entry;
        page.occupancy += 1;
        self.len += 1;
        true
    }

    /// Records a contiguous run of loci for dots
    /// `(station, first) .. (station, first + loci.len())` in one pass:
    /// the bulk-ingest form of [`insert`](Self::insert), agreeing with the
    /// per-dot fold exactly (same refusals, same spellings). All-or
    /// -nothing: refuses (no change) when the run is empty, would pass the
    /// `u64::MAX` dot ceiling, would exceed the live-entry ceiling, or
    /// lands on ANY occupied slot; the caller gets one verdict for the
    /// whole run instead of a partial weave. The non-dot `0` needs no arm:
    /// [`Dot`] carries that law (ruling R-91).
    ///
    /// The cost leaves the per-dot form's station-map probe per element
    /// behind: one fiber traversal, each page created once and filled
    /// slot-wise, the chain law folded forward exactly as
    /// [`extend_ascending`](Self::extend_ascending) rolls it (chainable
    /// interiors spell as inline steps, page-boundary slots and
    /// unchainable entries intern explicit column entries).
    pub(in crate::metis::rhapsody) fn insert_run(
        &mut self,
        first_dot: Dot,
        loci: &[Locus],
    ) -> bool {
        let (station, first) = (first_dot.station(), first_dot.counter());
        let len = loci.len();
        if len == 0 {
            return false;
        }
        let Some(last) = first.checked_add(len as u64 - 1) else {
            return false;
        };
        if !self.has_capacity_for(len) {
            return false;
        }
        // The freshness sweep: every slot in the run's page range must be
        // empty. Absent pages are trivially free; present pages are
        // checked slot-wise within the run's span.
        if let Some(fiber) = self.stations.get(&station) {
            let (first_page, _) = page_slot(first);
            let (last_page, _) = page_slot(last);
            for page_number in first_page..=last_page {
                let Some(page) = fiber.page(page_number) else {
                    continue;
                };
                let from = if page_number == first_page {
                    page_slot(first).1
                } else {
                    0
                };
                let to = if page_number == last_page {
                    page_slot(last).1
                } else {
                    PAGE_LEN - 1
                };
                if page.slots[from..=to].iter().any(|slot| !slot.is_empty()) {
                    return false;
                }
            }
        }
        // The head takes the per-dot path whole: it may chain off a
        // predecessor slot already in the plane (the paste-at-own-tail
        // shape), and `insert_inner`'s probe is the one authority on that
        // spelling.
        if !self.insert_inner(first_dot, loci[0], None) {
            debug_assert!(false, "the freshness sweep admitted the head");
            return false;
        }
        // The interiors fill page-wise: one `page_mut_or_create` per page,
        // the chain law rolled forward off the predecessor locus in hand.
        let mut prev = loci[0];
        let mut at = 1usize;
        while at < len {
            let index = first + at as u64;
            let (page_number, slot_from) = page_slot(index);
            let take = (PAGE_LEN - slot_from).min(len - at);
            // Interned entries are decided against `prev` BEFORE the page
            // borrow (the intern owns the column).
            let mut entries: [Slot; PAGE_LEN] = [Slot::EMPTY; PAGE_LEN];
            for (k, entry) in entries.iter_mut().enumerate().take(take) {
                let locus = loci[at + k];
                let prev_dot = (station, index + k as u64 - 1);
                let inline = if slot_from + k > 0 {
                    chain_step(prev_dot, &prev, (station, index + k as u64), &locus)
                        .and_then(Slot::step)
                } else {
                    // Slot zero of a page never steps (the structural
                    // bound every read relies on).
                    None
                };
                *entry = inline.unwrap_or_else(|| Slot::explicit(self.intern(locus)));
                prev = locus;
            }
            let page = self
                .stations
                .entry(station)
                .or_default()
                .page_mut_or_create(page_number);
            for (slot, &entry) in page.slots[slot_from..slot_from + take]
                .iter_mut()
                .zip(&entries)
            {
                debug_assert!(slot.is_empty(), "the sweep verified");
                *slot = entry;
            }
            page.occupancy += u16::try_from(take).expect("a page holds at most PAGE_LEN slots");
            self.len += take;
            at += take;
        }
        true
    }

    /// Removes `dot`'s entry, returning its locus. The slot clears, an
    /// emptied page frees, the fiber's trailing freed prefix trims (an
    /// emptied fiber leaves the station map), and an explicit entry's
    /// handle retires to the free list. A stepped follower is
    /// re-materialized into an explicit entry first, so no surviving slot
    /// ever derives from a hole (the second structural bound; total under
    /// [`LIVE_CAP`]'s column reservation).
    pub(in crate::metis::rhapsody) fn remove(&mut self, dot: Dot) -> Option<Locus> {
        let (station, index) = (dot.station(), dot.counter());
        let (page_number, slot) = page_slot(index);
        let page = self.stations.get(&station)?.page(page_number)?;
        if page.slots[slot].is_empty() {
            return None;
        }
        let locus = self.materialize(station, page_number, page, slot);
        // The follower's re-materialization stays in-page: slot PAGE_LEN - 1
        // has no in-page follower, and the next page's slot zero is already
        // explicit by the structural bound.
        let follower = (slot + 1 < PAGE_LEN && page.slots[slot + 1].as_step().is_some())
            .then(|| self.materialize(station, page_number, page, slot + 1));
        let follower_entry =
            follower.map(|follower_locus| Slot::explicit(self.intern(follower_locus)));
        let fiber = self
            .stations
            .get_mut(&station)
            .expect("the fiber was probed above");
        let page = fiber
            .page_mut(page_number)
            .expect("the page was probed above");
        if let Some(entry) = follower_entry {
            page.slots[slot + 1] = entry;
        }
        let departing = page.slots[slot];
        page.slots[slot] = Slot::EMPTY;
        page.occupancy -= 1;
        let emptied = page.occupancy == 0;
        if let Some(handle) = departing.as_explicit() {
            self.free.push(handle);
        }
        if emptied {
            fiber.free_page(page_number);
        }
        if fiber.is_empty() {
            let _ = self.stations.remove(&station);
        }
        self.len -= 1;
        Some(locus)
    }

    /// Every entry, strictly ascending by `(station, index)`: stations in
    /// map order, each fiber's prefix pages then its exception pages (the
    /// exceptions all key past the prefix by invariant), slots in index
    /// order. Stepped entries materialize in rolling `O(1)`: ascending
    /// order visits a step's predecessor immediately before it, so the fold
    /// carries the last materialized locus instead of walking back.
    pub(in crate::metis::rhapsody) fn iter(&self) -> impl Iterator<Item = (Dot, Locus)> + '_ {
        self.stations.iter().flat_map(move |(&station, fiber)| {
            let prefix = fiber
                .prefix
                .iter()
                .enumerate()
                .filter_map(|(number, page)| page.as_deref().map(|page| (number as u64, page)));
            let above = fiber
                .above
                .iter()
                .map(|(&number, page)| (number, page.as_ref()));
            prefix.chain(above).flat_map(move |(number, page)| {
                let mut last: Option<Locus> = None;
                page.slots
                    .iter()
                    .enumerate()
                    .filter_map(move |(slot, entry)| {
                        if entry.is_empty() {
                            last = None;
                            return None;
                        }
                        let index = number * PAGE_LEN as u64 + slot as u64 + 1;
                        let locus = entry.as_explicit().map_or_else(
                            || {
                                let step = entry
                                    .as_step()
                                    .expect("an occupied slot is explicit or stepped");
                                let prev =
                                    last.expect("a stepped slot's predecessor is always occupied");
                                apply_chain_step((station, index - 1), &prev, step)
                            },
                            |handle| self.loci[handle.index()],
                        );
                        last = Some(locus);
                        // One-based page arithmetic: slot `s` of page `p`
                        // is index `p * 64 + s + 1`, so the counter is
                        // structurally at least one (ruling R-91).
                        let counter = NonZeroU64::new(index)
                            .expect("a page slot's one-based index is at least one");
                        Some((Dot::new(station, counter), locus))
                    })
            })
        })
    }

    /// Allocated pages across every fiber, the decode-amplification and
    /// sparse-survivor accounting read (deterministic counts, the
    /// measurements module's discipline).
    #[cfg(test)]
    fn pages_allocated(&self) -> usize {
        self.stations
            .values()
            .map(|fiber| {
                fiber.prefix.iter().filter(|page| page.is_some()).count() + fiber.above.len()
            })
            .sum()
    }

    /// The locus column's length (live explicit entries plus
    /// retired-but-unreused slots), the free-list-reuse accounting read.
    #[cfg(test)]
    const fn column_len(&self) -> usize {
        self.loci.len()
    }

    /// Live explicit column entries: chain heads plus everything unchained,
    /// the run-coalescing accounting read the closed-forms probe asserts
    /// (on honest chained traffic this is the run count, not the element
    /// count).
    #[cfg(any(test, feature = "instrumentation"))]
    pub(in crate::metis::rhapsody) const fn explicit_entries(&self) -> usize {
        self.loci.len() - self.free.len()
    }
}

// The layout (handles, step-versus-explicit spellings, page residency,
// free-list state) is never part of the value: equality and hashing read
// the ascending enumeration, exactly the map form's own semantics.
impl PartialEq for IdentityPlane {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}
impl Eq for IdentityPlane {}
impl core::hash::Hash for IdentityPlane {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(self.len);
        for entry in self.iter() {
            entry.hash(state);
        }
    }
}

#[cfg(test)]
mod tests;
