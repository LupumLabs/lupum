//! Bulk-run admission and coordinate transitions.

extern crate alloc;

use alloc::vec::Vec;

use super::super::placement::{Dot, RawDot};
use super::super::wire;
use super::super::{Anchor, Locus, Rhapsody};
use super::placed_anchor;

/// The `k`-th member of a chain run whose head is `first`: the run's dots
/// are consecutive counters of one station, so every member is an identity
/// by construction (ruling R-91).
const fn run_member(first: Dot, k: u64) -> Dot {
    Dot::new(first.station(), first.counter_nonzero().saturating_add(k))
}

impl Rhapsody {
    /// Weaves a whole chain run in one write: `run.len()` consecutive elements
    /// for dots `first_dot .. first_dot + run.len()`. The head sits at the
    /// caller's `anchor` and carries the reservation's first rank. Each
    /// interior is anchored `After` its predecessor with the successor rank.
    /// These are exactly the loci that many individual [`weave`](Self::weave)
    /// calls over the same reservation would record (the agreement law). The
    /// interior derivation is the codec's own chain law, so a woven run
    /// coalesces by construction in the identity plane, the order thread, the
    /// region segments, and the snapshot frame. The run-grade ingest door
    /// (ruling R-19): a paste, import, or file-open stops paying one skeleton
    /// probe, one bucket insert, and one thread descent per character.
    ///
    /// All-or-nothing: refuses (returns `false`, no change) a run passing
    /// the `u64::MAX` dot ceiling, a run past the identity plane's
    /// live-entry ceiling (refused in `O(1)`, before any run-sized
    /// allocation), and a run any
    /// of whose dots is already woven; on `true` every element was fresh
    /// and is now visible. A dangling `anchor` is accepted exactly as
    /// [`weave`](Self::weave) accepts it: the whole run parks unreachable
    /// until the anchor's locus arrives. The one contested corner, a
    /// parked dot already waiting on one of the run's own dots (a
    /// crossed out-of-order delivery), degrades to the per-dot path so
    /// its repair protocol runs unchanged; the honest bulk shapes never
    /// pay for that check beyond one emptiness read.
    ///
    /// All members share the reservation's station and kairotic (the
    /// chain law requires both), and the rank succession is the clock
    /// fold's own, so the run's guarantees are
    /// [`KairosRun`](crate::kairos::KairosRun)'s. The reservation is
    /// consumed BY VALUE, and the type is affine (no `Clone`), so spending
    /// one reservation under two identities is a move error rather than a
    /// discipline; a refused weave consumes it too (mint another, the
    /// clock only skips positions).
    // The by-value reservation is the API's affinity (a spend, not a cost):
    // the lint's advice would reopen exactly the reuse the type closes.
    #[allow(clippy::needless_pass_by_value)]
    #[must_use = "the write is refused (returns false) for a full plane, a ceiling-crossing run, or an already-woven dot"]
    pub fn weave_run(
        &mut self,
        first_dot: Dot,
        anchor: Anchor,
        run: crate::kairos::KairosRun,
    ) -> bool {
        let (station, first) = (first_dot.station(), first_dot.counter());
        let len = run.len();
        let Some(last) = first.checked_add(u64::from(len) - 1) else {
            return false;
        };
        // The capacity refusal comes BEFORE the locus derivation: a run
        // longer than the plane can ever hold must refuse in O(1), not
        // attempt a run-sized allocation first (the gate review's
        // round-three finding; `has_capacity_for` is the same
        // authoritative read the bulk insert refuses by).
        if !self.skeleton.has_capacity_for(len as usize) {
            return false;
        }
        // The run's loci, derived once: the head at the caller's anchor,
        // each interior one chain step (zero: the successor rank) past its
        // predecessor. This is the identity plane's own spelling and, by
        // the proven fold agreement, exactly the reservation's members.
        let head = Locus {
            anchor,
            rank: run.first(),
        };
        let mut loci = Vec::with_capacity(len as usize);
        loci.push(head);
        let (mut prev_dot, mut prev) = (RawDot::from(first_dot), head);
        for k in 1..u64::from(len) {
            let next = wire::apply_chain_step(prev_dot.into(), &prev, 0);
            loci.push(next);
            prev_dot = RawDot::new(station, first + k);
            prev = next;
        }
        // The contested corner: a parked dot waiting on one of the run's
        // own dots needs the per-dot repair protocol. Freshness is swept
        // here and capacity was swept above, so the degrade stays
        // all-or-nothing: without the capacity preflight, a run straddling
        // the identity plane's live-entry ceiling could weave its early
        // dots and refuse the rest (the gate review's round-two finding;
        // round three hoisted the check above the locus derivation).
        if !self.unplaced.is_empty() && self.a_parked_dot_waits_within(station, first, last) {
            for k in 0..u64::from(len) {
                if self.skeleton.contains(run_member(first_dot, k)) {
                    return false;
                }
            }
            for (k, &locus) in loci.iter().enumerate() {
                let woven = self.weave(run_member(first_dot, k as u64), locus);
                debug_assert!(woven, "the freshness and capacity sweeps admitted the run");
            }
            return true;
        }
        if !self.record_locus_run(first_dot, &loci, true) {
            return false;
        }
        // Visibility: the carried set first, then its occupancy realization (the
        // plane never leads its carried set), the same discipline the
        // per-dot choke point keeps. The thread's masks were threaded
        // visible at insertion.
        self.visible
            .insert_run(station, first_dot.counter_nonzero(), len);
        self.visible_pages.set_run(station, first, len);
        true
    }

    /// Whether any parked dot's anchor names a dot inside
    /// `(station, first ..= last)`: the [`weave_run`](Self::weave_run) and
    /// merge-fold degrade probe, `O(parked)` against a set that is empty on
    /// every honest in-order path.
    pub(in crate::metis::rhapsody) fn a_parked_dot_waits_within(
        &self,
        station: u32,
        first: u64,
        last: u64,
    ) -> bool {
        self.unplaced.iter().any(|dot| {
            self.skeleton
                .get(dot)
                .and_then(|locus| locus.anchor.dot())
                .is_some_and(|raw| {
                    raw.station == station && raw.counter >= first && raw.counter <= last
                })
        })
    }

    /// The ordering-state half of [`weave_run`](Self::weave_run): records a
    /// whole chain run into the skeleton and every maintained coordinate,
    /// in bulk. `loci` is the run's derived locus column (the head's anchor
    /// is the run's, each interior anchored `After` its predecessor: the
    /// caller guarantees the chain shape, which both callers derive by the
    /// chain law itself). Shared with the in-place causal merge's run arm,
    /// which is why visibility stays out: the survivor law owns that
    /// coordinate, and the thread masks are threaded from `visible`.
    ///
    /// All-or-nothing: the identity plane's bulk insert is the one
    /// freshness and ceiling authority, and nothing else moves on refusal.
    /// `thread_visible` is the mask the run's slots thread under: the local
    /// weave makes its run visible in the same stroke, while the merge arm
    /// threads invisible and lets the survivor fold's settle flip what it
    /// admits (the coordinate split the per-dot paths keep).
    pub(in crate::metis::rhapsody) fn record_locus_run(
        &mut self,
        first_dot: Dot,
        loci: &[Locus],
        thread_visible: bool,
    ) -> bool {
        let (station, first) = (first_dot.station(), first_dot.counter());
        if !self.skeleton.insert_run(first_dot, loci) {
            return false;
        }
        let len = u32::try_from(loci.len()).expect("a run is at most u32 long");
        let last = first + (u64::from(len) - 1);
        self.woven
            .insert_run(station, first_dot.counter_nonzero(), len);
        let anchor = loci[0].anchor;
        // Only the head enters a sibling bucket: each interior is its own
        // predecessor's sole chain child, the relation the coalesced child
        // plane derives from the identity plane per read (arc 11 phase
        // four), so storing it would only materialize what the plane
        // already spells.
        self.children.insert(&self.skeleton, anchor, first_dot);
        // The placement verdict is decided once for the whole run: the
        // interiors chain off the head, so they stand or park with it. An
        // anchor pointing into the run itself is the per-dot form's
        // self-reference refusal writ large: the head would have parked
        // before its anchor was woven, so the run parks.
        let anchor_in_run = anchor.dot().is_some_and(|raw| {
            raw.station == station && raw.counter >= first && raw.counter <= last
        });
        let placed = match anchor.dot().map(Dot::try_from) {
            None => true,
            Some(Ok(a)) => {
                !anchor_in_run && self.skeleton.contains(a) && !self.unplaced.contains(&a)
            }
            // A non-dot anchor coordinate names no woven element, so the
            // run parks exactly as it did before the type carried the law
            // (ruling R-91).
            Some(Err(_)) => false,
        };
        if placed {
            debug_assert!(
                !self.visible.contains(first_dot),
                "a fresh run's dots cannot be visible before the weave"
            );
            let region_begin = self.walk_slot_position(first_dot, anchor);
            self.thread.insert_run(
                region_begin,
                station,
                first_dot.counter_nonzero(),
                len,
                thread_visible,
            );
            let registered = self
                .thread
                .insert_region_run(first_dot, run_member(first_dot, u64::from(len) - 1));
            debug_assert!(registered, "a fresh run is uncovered by every segment");
            // The head landing as its anchor's stored tail moves the one
            // parent edge, exactly as the per-dot registration's tail arm;
            // the interiors' successor-shaped edges are the segment itself.
            let is_tail = self
                .children
                .bucket(&self.skeleton, anchor)
                .map(|bucket| bucket.last())
                == Some(first_dot);
            if is_tail {
                let linked = match anchor {
                    Anchor::Origin => true,
                    Anchor::Before(parent) => self
                        .thread
                        .replace_region_start(placed_anchor(parent), Some(first_dot)),
                    Anchor::After(parent) => self
                        .thread
                        .replace_region_end(placed_anchor(parent), Some(first_dot)),
                };
                debug_assert!(linked, "a placed anchor has a region node");
            }
        } else {
            self.unplaced
                .extend((0..u64::from(len)).map(|k| run_member(first_dot, k)));
        }
        true
    }

    /// Absorbs one maximal novel chain run from a merging store's skeleton
    /// (the in-place fold's run arm, R-19): the detector guarantees the
    /// dots are consecutive, same-station, absent here, and (past the
    /// head) each anchored `After` its predecessor, so the run takes the
    /// bulk machinery; the two contested corners (a parked dot waiting on
    /// a run dot, whose repair protocol is per-dot; a bulk refusal such as
    /// the live-entry ceiling) degrade to the per-dot fold, which absorbs
    /// whatever it lawfully can, exactly as before this arm existed.
    /// Visibility stays the survivor fold's: the run threads invisible and
    /// the settle flips what the fold admits.
    pub(in crate::metis::rhapsody) fn absorb_novel_run(&mut self, first_dot: Dot, loci: &[Locus]) {
        let (station, first) = (first_dot.station(), first_dot.counter());
        if loci.len() > 1 {
            let last = first + (loci.len() as u64 - 1);
            let contested =
                !self.unplaced.is_empty() && self.a_parked_dot_waits_within(station, first, last);
            if !contested && self.record_locus_run(first_dot, loci, false) {
                return;
            }
        }
        for (k, &locus) in loci.iter().enumerate() {
            let _ = self.record_locus(run_member(first_dot, k as u64), locus);
        }
    }
}
