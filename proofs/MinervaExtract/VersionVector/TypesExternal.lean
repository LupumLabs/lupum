/- Collection carriers for the extracted `VersionVector::merge` proof.

   Charon sees Rust's BTreeMap internals as opaque. This file gives the
   generated Lean program an explicit, executable list model. It is a model of
   the primitive collection contract, not a proof about alloc::BTreeMap. -/
import Aeneas

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.dupNamespace false

/-- Opaque reservation failure payload. The encoder maps it into its own
    stable error before exposing it. -/
@[rust_type "alloc::collections::TryReserveError"]
structure alloc.collections.TryReserveError where

/-- List carrier for the ordered finite-map contract. The carrier deliberately
    does not make sortedness or uniqueness structural; `FunsExternal` models
    the client-observed ordered operations, and correspondence with Rust's
    stronger `BTreeMap` invariant remains outside this artifact. -/
@[rust_type "alloc::collections::btree::map::BTreeMap"]
structure alloc.collections.btree.map.BTreeMap
    (K : Type) (V : Type) (_A : Type) where
  entries : List (K × V)

/-- Remaining iterator schedule. Its decreasing list length is the generated
    merge loop's termination measure. -/
@[rust_type "alloc::collections::btree::map::Iter"]
structure alloc.collections.btree.map.Iter (K : Type) (V : Type) where
  remaining : List (K × V)

/-- A vacant cursor remembers the two map fragments around the insertion
    point and the missing key. -/
@[rust_type "alloc::collections::btree::map::entry::VacantEntry"
  (mutRegions := #[0])]
structure alloc.collections.btree.map.entry.VacantEntry
    (K : Type) (V : Type) (_A : Type) where
  before : List (K × V)
  key : K
  after : List (K × V)

/-- An occupied cursor additionally owns the value at its selected key. -/
@[rust_type "alloc::collections::btree::map::entry::OccupiedEntry"
  (mutRegions := #[0])]
structure alloc.collections.btree.map.entry.OccupiedEntry
    (K : Type) (V : Type) (_A : Type) where
  before : List (K × V)
  key : K
  value : V
  after : List (K × V)

/-- Remaining key iteration schedule. -/
@[rust_type "alloc::collections::btree::map::Keys"]
structure alloc.collections.btree.map.Keys (K : Type) (_V : Type) where
  remaining : List K
