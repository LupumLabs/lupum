import Aeneas

/- Primitive string observations. Native allocation and alloc correspondence
   remain outside this functional model. -/

open Aeneas Aeneas.Std Result

@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqString.eq
    (left right : String) : Result Bool :=
  ok (left == right)

@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone (value : String) : Result String :=
  ok value

/-- info: 'alloc.string.String.Insts.CoreCmpPartialEqString.eq' does not depend on any axioms -/
#guard_msgs in
#print axioms alloc.string.String.Insts.CoreCmpPartialEqString.eq

/-- info: 'alloc.string.String.Insts.CoreCloneClone.clone' does not depend on any axioms -/
#guard_msgs in
#print axioms alloc.string.String.Insts.CoreCloneClone.clone
