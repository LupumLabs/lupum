//! Deterministic workload builders for the CRDT bench rig (S130).
//!
//! Every builder here is a plain deterministic loop: no randomness, not even
//! seeded rand, so every run of every bench measures byte-identical work. Where
//! variety is needed a tiny inline xorshift64 with a const seed supplies it (see
//! [`interleaved_dotset`]). The builders drive minerva's PUBLIC surface only,
//! the way `src/metis/tests/studio/editor.rs` drives it: a keystroke reads the
//! seam anchor, mints a rank above the anchor's current children off a
//! deterministic [`TickCounter`] clock, and composes through [`Composer`].
//!
//! Setup lives here so `benches/crdt.rs` stays thin; the immutable prebuilt
//! inputs a bench times against are built once outside its timing loop.

extern crate alloc;

use alloc::vec::Vec;

use minerva::kairos::{Clock, TickCounter};
use minerva::metis::{Anchor, Composer, Dot, DotSet, Dotted, Locus, Rhapsody};

mod lattice;
mod probes;
mod retirement;
mod synchronization;

pub use lattice::{dotset_pair, interleaved_dotset, punctured_dotset, version_vector, vv_pair};
pub use probes::{contested_bucket, delta_fixture, owed_fixture, recension_fixture};
pub use retirement::{bulk_retract_pair, churned_state, condense_fixture};
pub use synchronization::{absorb_fixture, absorb_run_fixture, divergent_replicas, paste_fixture};

/// An identity literal for the deterministic fixtures; every counter here is
/// one-based by construction.
fn d(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("bench fixture counters are one-based")
}

/// A composer over a rhapsody plus the deterministic clock that mints its ranks:
/// one replica's text-writing surface, exactly the studio editor's flow, kept
/// to the public API so the bench is an honest external consumer.
pub struct Typist {
    /// The station this typist writes as; every fresh dot is minted here.
    station: u32,
    /// The rhapsody carried through the write-discipline facade.
    text: Composer<Rhapsody>,
    /// The deterministic clock: one physical tick per read, so ranks are a
    /// function of the write history alone.
    clock: Clock<TickCounter>,
}

impl Typist {
    /// A fresh typist for `station` over the bottom pair. The clock is a fresh
    /// [`TickCounter`], the same build `src/metis/tests` uses.
    #[must_use]
    pub fn new(station: u32) -> Self {
        let clock = Clock::with_default_config(TickCounter::new(), station).unwrap();
        Self {
            station,
            text: Composer::new(station),
            clock,
        }
    }

    /// The held rhapsody state, for reads a bench times ([`Rhapsody::order`]).
    #[must_use]
    pub fn state(&self) -> &Dotted<Rhapsody> {
        self.text.state()
    }

    /// The document order (visible dots), the caret-chaining read the typing
    /// loops walk.
    #[must_use]
    pub fn order(&self) -> alloc::vec::Vec<Dot> {
        self.text.state().store().order()
    }

    /// Weaves one element at the seam-returned `anchor` with a rank ABOVE that
    /// anchor's current children: observe the highest-ranked child into the
    /// clock so the next mint strictly dominates it, then mint and compose. The
    /// studio's `weave_at_seam`, through the public surface. Returns the minted
    /// dot (the compose receipt).
    pub fn weave_at_seam(&mut self, anchor: Anchor) -> Dot {
        self.weave_at_seam_delta(anchor).0
    }

    /// [`weave_at_seam`](Self::weave_at_seam), returning the shipped delta
    /// beside the minted dot (the whole compose receipt), for benches that
    /// measure a peer merging exactly what one keystroke ships.
    pub fn weave_at_seam_delta(&mut self, anchor: Anchor) -> (Dot, Dotted<Rhapsody>) {
        if let Some(top_child) = self.text.state().store().children_of(anchor).next()
            && let Some(locus) = self.text.state().store().locus(top_child)
        {
            self.clock.observe(locus.rank);
        }
        let rank = self.clock.now(0u16);
        self.text.compose(|assigned| {
            let mut rhapsody = Rhapsody::new();
            let _ = rhapsody.weave(assigned, Locus { anchor, rank });
            (rhapsody, DotSet::new())
        })
    }

    /// Inserts at the visual slot immediately after visible element `after`
    /// (`None` at the document start), reading the anchor off the S127 seam
    /// [`Rhapsody::anchor_for_visual_insert`]. Returns the minted dot.
    pub fn insert_visual(&mut self, after: Option<Dot>) -> Dot {
        let anchor = self
            .text
            .state()
            .store()
            .anchor_for_visual_insert(after.map(Into::into));
        self.weave_at_seam(anchor)
    }

    /// Inserts at the visual slot immediately BEFORE visible element `before`
    /// (`None` at the document end), the S127 Before-chain descent: the slot
    /// before `before` is the slot after `before`'s visible predecessor.
    pub fn insert_before_visual(&mut self, before: Option<Dot>) -> Dot {
        let order = self.order();
        let after = before.map_or_else(
            || order.last().copied(),
            |target| {
                order
                    .iter()
                    .position(|&d| d == target)
                    .and_then(|idx| idx.checked_sub(1).map(|prev| order[prev]))
            },
        );
        let anchor = self
            .text
            .state()
            .store()
            .anchor_for_visual_insert(after.map(Into::into));
        self.weave_at_seam(anchor)
    }

    /// This typist's station id.
    #[must_use]
    pub const fn station(&self) -> u32 {
        self.station
    }
}

/// A forward typing session, write path only: a fresh typist types `n` elements
/// left to right, each anchored after the last (the caret chains off the prior
/// dot). Returns the built typist. The fixture builder; the bench that claims
/// the per-keystroke write-plus-render shape uses
/// [`typing_session_rendered`] instead.
#[must_use]
pub fn typing_session(station: u32, n: usize) -> Typist {
    let mut typist = Typist::new(station);
    let mut caret: Option<Dot> = None;
    for _ in 0..n {
        caret = Some(typist.insert_visual(caret));
    }
    typist
}

/// A forward typing session with a render per keystroke: exactly
/// [`typing_session`] plus one black-boxed [`Rhapsody::order`] read after every
/// insert, the write-plus-render path the studio measures per keystroke
/// (arc-1 / C8). The bench workload builder.
#[must_use]
pub fn typing_session_rendered(station: u32, n: usize) -> Typist {
    let mut typist = Typist::new(station);
    let mut caret: Option<Dot> = None;
    for _ in 0..n {
        caret = Some(typist.insert_visual(caret));
        let _ = core::hint::black_box(typist.order());
    }
    typist
}

/// A prepend session: a fresh typist inserts `n` elements at the document start,
/// every insert before the current head (`None`), exercising the S127
/// Before-chain descent.
#[must_use]
pub fn prepend_session(station: u32, n: usize) -> Typist {
    let mut typist = Typist::new(station);
    let mut head: Option<Dot> = None;
    for _ in 0..n {
        head = Some(typist.insert_before_visual(head));
    }
    typist
}

/// Two peers alternating insertions at one fixed caret, exchanging every delta.
/// Every insertion lengthens the caret's `Before` chain by one element.
#[must_use]
pub fn shared_caret_session(rounds: usize) -> (Typist, Typist) {
    let (mut left, mut right) = (Typist::new(1), Typist::new(2));
    let (caret, delta) = left.insert_visual_delta(None);
    right.absorb(1, &delta);
    for _ in 0..rounds {
        let (_, delta) = left.insert_visual_delta(Some(caret));
        right.absorb(1, &delta);
        let (_, delta) = right.insert_visual_delta(Some(caret));
        left.absorb(2, &delta);
    }
    (left, right)
}

/// A prebuilt rhapsody state of `n` forward-typed elements, for the cold-read
/// and encode benches (the whole `Dotted<Rhapsody>`, not just the store, since
/// wire encode is on the store and order is on the store).
#[must_use]
pub fn typed_state(station: u32, n: usize) -> Dotted<Rhapsody> {
    typing_session(station, n).state().clone()
}

/// The same `n`-element forward-typed document as [`typed_state`], built at
/// weave speed: direct [`Rhapsody::weave`] plus one covered
/// [`Dotted::try_new`], instead of `n` composed merges.
///
/// The composed builder pays the facade's per-keystroke state merge, which
/// clones the whole skeleton and rebuilds the whole child index (the S181
/// scale finding), so it is quadratic in `n` and cannot build an editor-scale
/// fixture in bench-setup time. This builder produces the byte-identical
/// document in `O(n log n)`: the rank sequence is the same (a fresh
/// [`TickCounter`] clock minting once per keystroke; a forward chain's anchor
/// bucket is always empty, so the seam observes nothing), the dots are the
/// same contiguous `1..=n`, and the fixture proves the equality once per call
/// against the composed builder at a small prefix.
#[must_use]
pub fn woven_state(station: u32, n: usize) -> Dotted<Rhapsody> {
    let state = woven_state_unproven(station, n);
    // The fixture proves its own shape (once, at setup): weave-speed and
    // composed construction agree exactly, checked at a small prefix so the
    // proof itself stays out of quadratic territory.
    let proof = n.min(256);
    assert_eq!(
        woven_state_unproven(station, proof),
        typed_state(station, proof),
        "fixture: weave-speed builder matches the composed builder"
    );
    state
}

/// The weave-speed builder body: no self-proof, so the proof prefix can reuse
/// it without recursing.
fn woven_state_unproven(station: u32, n: usize) -> Dotted<Rhapsody> {
    let clock = Clock::with_default_config(TickCounter::new(), station).unwrap();
    let mut rhapsody = Rhapsody::new();
    let mut context = DotSet::new();
    let mut prev: Option<Dot> = None;
    for index in 1..=(n as u64) {
        let anchor = prev.map_or(Anchor::Origin, |prev| Anchor::After(prev.into()));
        let rank = clock.now(0u16);
        let dot = d(station, index);
        assert!(
            rhapsody.weave(dot, Locus { anchor, rank }),
            "fixture: every woven dot is fresh"
        );
        let _ = context.insert(dot);
        prev = Some(dot);
    }
    Dotted::try_new(rhapsody, context).unwrap()
}

impl Typist {
    /// A typist resuming over an adopted state (the multiplayer peer shape):
    /// the composer adopts the prebuilt document and the clock is fresh.
    #[must_use]
    pub fn adopt_state(station: u32, state: Dotted<Rhapsody>) -> Self {
        let clock = Clock::with_default_config(TickCounter::new(), station).unwrap();
        Self {
            station,
            text: Composer::adopt(station, state),
            clock,
        }
    }

    /// [`insert_visual`](Self::insert_visual), returning the shipped delta
    /// beside the minted dot (the compose receipt's other half), for benches
    /// that measure a peer merging exactly what a keystroke ships.
    pub fn insert_visual_delta(&mut self, after: Option<Dot>) -> (Dot, Dotted<Rhapsody>) {
        let anchor = self
            .text
            .state()
            .store()
            .anchor_for_visual_insert(after.map(Into::into));
        self.weave_at_seam_delta(anchor)
    }

    /// Inserts `len` consecutive elements at the current document tail.
    ///
    /// The first element uses the existing tail as its visual seam and every
    /// later element chains from the preceding paste element. Returns the new
    /// tail, or the unchanged tail for an empty paste.
    pub fn paste_at_tail(&mut self, len: usize) -> Option<Dot> {
        let mut tail = self.order().last().copied();
        for _ in 0..len {
            tail = Some(self.insert_visual(tail));
        }
        tail
    }

    /// [`paste_at_tail`](Self::paste_at_tail) through the run door (R-19):
    /// one rank reservation, one `weave_run`, one composed delta, instead
    /// of `len` mints, weaves, and merges. Returns the new tail, or the
    /// unchanged tail for an empty paste.
    pub fn paste_at_tail_run(&mut self, len: usize) -> Option<Dot> {
        let Some(len) = u32::try_from(len).ok().and_then(core::num::NonZeroU32::new) else {
            return self.order().last().copied();
        };
        let after = self.order().last().copied();
        let anchor = self
            .text
            .state()
            .store()
            .anchor_for_visual_insert(after.map(Into::into));
        if let Some(top_child) = self.text.state().store().children_of(anchor).next()
            && let Some(locus) = self.text.state().store().locus(top_child)
        {
            self.clock.observe(locus.rank);
        }
        let run = self.clock.now_run(len, 0u16);
        let (first, _delta) = self.text.compose(|assigned| {
            let mut rhapsody = Rhapsody::new();
            assert!(
                rhapsody.weave_run(assigned, anchor, run),
                "a composed run is fresh by the context invariant"
            );
            (rhapsody, DotSet::new())
        });
        Some(d(
            first.station(),
            first.counter() + u64::from(len.get()) - 1,
        ))
    }

    /// Retracts exactly `superseded` and returns the delta to exchange.
    pub fn retract(&mut self, superseded: DotSet) -> Dotted<Rhapsody> {
        self.text.retract(superseded)
    }

    /// Absorbs one exchanged text delta.
    pub fn absorb(&mut self, from: u32, delta: &Dotted<Rhapsody>) {
        let _ = self
            .text
            .absorb(minerva::metis::Vouched::trust(from, delta));
    }
}

impl Typist {
    /// Absorbs a whole shared state as a delta and returns the document tail dot
    /// (the caret a concurrent arc types off), if any. The public read side; the
    /// `from` label (station 1, the base's station) only tags the receipt.
    fn absorb_shared(&mut self, shared: &Dotted<Rhapsody>) -> Option<Dot> {
        let _ = self.text.absorb(minerva::metis::Vouched::trust(1, shared));
        self.order().last().copied()
    }
}

/// A prebuilt encoded frame of an `n`-element typed rhapsody, for the decode
/// bench (decode times `from_bytes` of this frame).
#[must_use]
pub fn typed_frame(station: u32, n: usize) -> Vec<u8> {
    typed_state(station, n)
        .store()
        .to_bytes()
        .expect("bounded rhapsody encodes")
}
