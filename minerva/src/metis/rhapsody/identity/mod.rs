//! The run-coalesced interned identity plane.
//!
//! The skeleton's carrier: per dot, its [`Locus`](super::Locus), stored as an
//! intern table rather than a `BTreeMap<Dot, Locus>`. Dots are dense per-station
//! counters by construction, so the plane exploits that density the way the
//! have-set's compact form already does: each station keys a *fiber* of
//! fixed-size pages, a page slot holds the dot's entry, and lookup is a
//! station probe plus page arithmetic. Ascending enumeration is the fibers in
//! station order, pages in index order.
//!
//! # What a slot may hold
//!
//! Honest editing traffic factors into *chain runs*: consecutive dots of
//! one station, each anchored after its predecessor, kairotic and minting
//! station constant, and ranks stepping by the clock. The snapshot frame uses
//! the same factoring for wire compression. A slot is one of two things:
//!
//! * a *handle* into the contiguous locus column, for chain heads and
//!   everything unchained; or
//! * an inline *rank step*, for an element whose locus is derivable from its
//!   predecessor slot. A stepped element pays no column entry at all: its
//!   locus materializes on read by folding steps forward from the nearest
//!   explicit slot.
//!
//! One law decides what may step: the snapshot codec's own chain law,
//! imported as [`chain_step`](super::wire::chain_step) /
//! [`apply_chain_step`](super::wire::apply_chain_step). That interlock is the
//! point. The coalesced plane and the wire codec share one chain
//! derivation, so a plane run and a wire run can never name different chains,
//! and the rank column's agreement with the clock fold is already Kani-proven
//! at the codec.
//!
//! Two structural bounds keep every read cheap and total. Slot zero of a page
//! never steps, so a chain crossing a page boundary re-materializes and a
//! walk back to an explicit slot stays inside one page. And a step's
//! immediate predecessor slot is always occupied, because removal
//! re-materializes the follower before the predecessor leaves, so derivation
//! never dangles.
//!
//! # A realization, not a contract
//!
//! The contract form stays `BTreeMap<Dot, Locus>`; the plane
//! re-realizes it for cost, and the one law owed is agreement, pinned by a
//! twin property beside the value-level suites (`docs/metis-realization-discipline.adoc`).
//!
//! Layout is never part of a rhapsody's identity: equality and hashing read
//! the ascending enumeration. Thus, two planes with different handle
//! assignments, step-versus-handle spellings, or page residency compare equal
//! exactly when their skeletons
//! do.
//!
//! Three type rules hold that line:
//!
//! * [`RawHandle`](slot::RawHandle) is `Copy + Eq` and deliberately **not**
//!   `Ord`, so no read can depend on handle order, and a sort attempt fails at its
//!   own use site. Handles never escape this module tree.
//! * Fiber construction is **paged, never flat**: a decoded far dot buys
//!   exactly one [`PAGE_LEN`]-slot page parked in the fiber's exception map,
//!   never a vector sized by the dot value, so decode amplification stays
//!   bounded by the wire's existing per-record byte budget.
//! * Zero-cost assertions pin [`Slot`](slot::Slot) at four bytes, the width the
//!   uncoalesced `Option<RawHandle>` niche already paid, so coalescing is
//!   pure column savings.
//!
//! # Excision
//!
//! `condense` removes in place: the slot clears, an emptied page frees, a
//! fiber's trailing empty prefix trims, and a retired handle joins a free
//! list the next intern reuses, so the locus column does not leak under
//! retention rounds.
//!
//! Two residues survive that, both layout rather than value, and the
//! accounting reads watch them: sparse survivors can strand
//! partially-occupied pages, and churn can strand explicit entries where a
//! rebuilt plane would step, since materialization is never undone in
//! place.

mod fiber;
mod plane;
mod slot;

pub(super) use fiber::PAGE_LEN;
pub(super) use plane::IdentityPlane;
pub(in crate::metis::rhapsody) use slot::PLANE_CAPACITY;
