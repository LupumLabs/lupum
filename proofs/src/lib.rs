//! Deductive proofs for minerva's dual-homed pure cores (ruling R-18).
//!
//! Each module below is a `#[path]` inclusion of a source file that also
//! compiles inside minerva itself: the same tokens, two readings. Under a
//! normal minerva build every `#[cfg_attr(creusot, ...)]` attribute is
//! stripped before resolution, so the shipped crate carries no proof
//! dependency and no proof cost; under `cargo creusot` (which sets
//! `cfg(creusot)`) the pearlite contracts and loop invariants come alive
//! here and Why3 discharges the verification conditions. The proven source
//! body is the same file the normal build uses, never a mirrored shadow.
//! Compiler, runtime, and binary transfer remain outside this rung.
//!
//! Adding a core to the rung is one line here plus the subset discipline
//! there; the recipe and the current proof inventory live in
//! `proofs/README.adoc`.

/// The have-set frame's pure decode core (`DotSet::from_prefix`'s validating
/// half): totality and acceptance-shape contracts (PRD 0016; ruling R-18).
#[path = "../../minerva/src/metis/dot_set/wire/pure.rs"]
pub mod have_set_pure;

/// The rhapsody snapshot frame's pure decode core
/// (`Rhapsody::from_snapshot_prefix`'s validating half): totality and
/// consumed-bound contracts over the run table, the rank-step columns, the
/// free section, and the merged-order walk (PRD 0023; ruling R-25).
#[path = "../../minerva/src/metis/rhapsody/wire/snapshot/pure.rs"]
pub mod rhapsody_snapshot_pure;

/// The epoch re-foundation fold's pure re-mint core (`Rhapsody::refound`'s
/// identity-arithmetic half): totality, per-station order preservation,
/// injectivity, consecutiveness, and floor-perfection contracts, the R2
/// proof plan's deductive obligations (PRD 0024; rulings R-34/R-35).
#[path = "../../minerva/src/metis/rhapsody/refound/pure.rs"]
pub mod refound_remint_pure;
