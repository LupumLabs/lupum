/- Lexicographic pair comparison through the supplied scalar operations. -/
import Aeneas

open Aeneas Aeneas.Std Result

namespace minerva

@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq {U T : Type}
    (leftEq : core.cmp.PartialEq U U) (rightEq : core.cmp.PartialEq T T)
    (left right : U × T) : Result Bool := do
  let equal ← leftEq.eq left.1 right.1
  if equal then rightEq.eq left.2 right.2 else ok false

@[rust_fun "core::tuple::{core::cmp::PartialOrd<(@U, @T), (@U, @T)>}::partial_cmp"]
def Pair.Insts.CoreCmpPartialOrdPair.partial_cmp {U T : Type}
    (leftOrd : core.cmp.PartialOrd U U) (rightOrd : core.cmp.PartialOrd T T)
    (left right : U × T) : Result (Option Ordering) := do
  let ordering ← leftOrd.partial_cmp left.1 right.1
  match ordering with
  | some .eq => rightOrd.partial_cmp left.2 right.2
  | _ => ok ordering

@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne"]
def Pair.Insts.CoreCmpPartialEqPair.ne {U T : Type}
    (leftEq : core.cmp.PartialEq U U) (rightEq : core.cmp.PartialEq T T)
    (left right : U × T) : Result Bool := do
  let different ← leftEq.ne left.1 right.1
  if different then ok true else rightEq.ne left.2 right.2

@[rust_fun "core::tuple::{core::cmp::Ord<(@U, @T)>}::cmp"]
def Pair.Insts.CoreCmpOrd.cmp {U T : Type}
    (leftOrd : core.cmp.Ord U) (rightOrd : core.cmp.Ord T)
    (left right : U × T) : Result Ordering := do
  let ordering ← leftOrd.cmp left.1 right.1
  match ordering with
  | .eq => rightOrd.cmp left.2 right.2
  | _ => ok ordering

end minerva
