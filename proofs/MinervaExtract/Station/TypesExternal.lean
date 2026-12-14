/- Shared finite-collection carriers for the extracted station contact. -/
import CollectionModel
import Epoch.TypesExternal
import VersionVector.TypesExternal

open Aeneas Aeneas.Std Result ControlFlow Error

set_option linter.dupNamespace false

/-- Remaining ordered range schedule. -/
@[rust_type "alloc::collections::btree::set::Range"]
structure alloc.collections.btree.set.Range (T : Type) where
  remaining : List T

/-- Remaining ordered intersection schedule. -/
@[rust_type "alloc::collections::btree::set::Intersection"]
structure alloc.collections.btree.set.Intersection
    (T : Type) (_A : Type) where
  remaining : List T
