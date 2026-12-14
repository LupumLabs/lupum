import Minerva.Affect.DependentCode.TypedNormalForm
import Minerva.Affect.DependentCode.TypedWitnessExamples

/-! Opt-in pins for the normal form. Every normal form below is the output audit
oracle (`/mine/core.py`, function `nf`) on the same word, and `decide` checks it.
Identity verdicts come from `instDecidableStrEq`, so they are kernel decisions of `StrEq`.
-/

namespace Minerva.Affect.DependentCode.TypedNormalForm.Examples

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Minerva.Affect.DependentCode.TypedWitness.Examples (q v z R w3 S cE k c0 ctrl swapKeys sibling)

/-- `Split[0,0]; Inv(Split[0,0])` (C6 cancellation). -/
abbrev cancel : Map (.fin 0) (.fin 0) := .comp q (.inv q)
/-- `SwapProduct[Fin 1, Fin 1]`. -/
abbrev x : Map (.product (.fin 1) (.fin 1)) (.product (.fin 1) (.fin 1)) :=
  .atom (.swapProduct (.fin 1) (.fin 1))
/-- The `Radix[1,1]` conjugate `R; x; Inv R`. -/
abbrev g : Map (.fin 1) (.fin 1) := .comp (.comp R x) (.inv R)
/-- `R; Pair(g, Id); Inv R`: `Radix[1,1]` inside a lift on its own target. -/
abbrev gconj : Map (.fin 1) (.fin 1) := .comp (.comp R (.pair g (.id _))) (.inv R)
/-- The commutator `g; gconj; Inv g; Inv gconj`. -/
abbrev gcomm : Map (.fin 1) (.fin 1) := .comp (.comp (.comp g gconj) (.inv g)) (.inv gconj)
/-- `kL 0 = v`, `kL (d+1) = q; Either(kL d, Id); Inv q`: `Split[0,0]` nests in its own target. -/
def kL : Nat → Map (.fin 0) (.fin 0)
  | 0 => v
  | d + 1 => .comp (.comp q (.either (kL d) (.id _))) (.inv q)
/-- `kR 0 = v`, `kR (d+1) = q; Either(Id, kR d); Inv q`. -/
def kR : Nat → Map (.fin 0) (.fin 0)
  | 0 => v
  | d + 1 => .comp (.comp q (.either (.id _) (kR d))) (.inv q)
/-- The commutator `[kL 3, kL 2]`, lift depth 3. -/
abbrev deepComm : Map (.fin 0) (.fin 0) :=
  .comp (.comp (.comp (kL 3) (kL 2)) (.inv (kL 3))) (.inv (kL 2))
/-- The sibling commutator `[kL 3, kR 3]`, lift depth 3: a structural identity by (XE). -/
abbrev deepSib : Map (.fin 0) (.fin 0) :=
  .comp (.comp (.comp (kL 3) (kR 3)) (.inv (kL 3))) (.inv (kR 3))

/-! ### Normal forms, equal to the oracle output -/

theorem c2_nf : normalize (v) =
    (.atom (.split 0 0) true (.atom (.swapSum (.fin 0) (.fin 0)) true (.atom (.split 0 0) false
    .nil))) := by decide

theorem c3_nf : normalize (w3) =
    (.atom (.split 0 1) true (.atom (.swapSum (.fin 0) (.fin 1)) true (.atom (.split 1 0) false
    .nil))) := by decide

theorem cE_nf : normalize (cE) =
    (.lift true (.atom (.split 0 1) true (.atom (.swapSum (.fin 0) (.fin 1)) true (.atom (.split
    1 0) false .nil))) .nil (.atom (.swapSum (.fin 1) (.fin 1)) true (.lift true (.atom (.split
    1 0) true (.atom (.swapSum (.fin 0) (.fin 1)) false (.atom (.split 0 1) false .nil))) .nil
    (.atom (.swapSum (.fin 1) (.fin 1)) false .nil)))) := by decide

theorem c0_nf : normalize (c0) =
    (.atom (.split 0 0) true (.atom (.swapSum (.fin 0) (.fin 0)) true (.lift true (.atom (.split
    0 0) true (.atom (.swapSum (.fin 0) (.fin 0)) true (.atom (.split 0 0) false .nil))) .nil
    (.atom (.swapSum (.fin 0) (.fin 0)) false (.lift true (.atom (.split 0 0) true (.atom
    (.swapSum (.fin 0) (.fin 0)) false (.atom (.split 0 0) false .nil))) .nil (.atom (.split 0
    0) false .nil)))))) := by decide

theorem ctrl_nf : normalize (ctrl) =
    .nil := by decide

theorem sibling_nf : normalize (sibling) =
    .nil := by decide

theorem swapKeys_nf : normalize (swapKeys) =
    (.atom (.swapProduct (.fin 2) (.fin 3)) true (.atom (.swapProduct (.fin 3) (.fin 2)) true
    .nil)) := by decide

theorem cancel_nf : normalize (cancel) =
    .nil := by decide

theorem g_nf : normalize (g) =
    (.atom (.radix 1 1) true (.atom (.swapProduct (.fin 1) (.fin 1)) true (.atom (.radix 1 1)
    false .nil))) := by decide

theorem gconj_nf : normalize (gconj) =
    (.atom (.radix 1 1) true (.lift false (.atom (.radix 1 1) true (.atom (.swapProduct (.fin 1)
    (.fin 1)) true (.atom (.radix 1 1) false .nil))) .nil (.atom (.radix 1 1) false .nil))) :=
    by decide

theorem gcomm_nf : normalize (gcomm) =
    (.atom (.radix 1 1) true (.atom (.swapProduct (.fin 1) (.fin 1)) true (.lift false (.atom
    (.radix 1 1) true (.atom (.swapProduct (.fin 1) (.fin 1)) true (.atom (.radix 1 1) false
    .nil))) .nil (.atom (.swapProduct (.fin 1) (.fin 1)) false (.lift false (.atom (.radix 1 1)
    true (.atom (.swapProduct (.fin 1) (.fin 1)) false (.atom (.radix 1 1) false .nil))) .nil
    (.atom (.radix 1 1) false .nil)))))) := by decide

theorem kL3_nf : normalize (kL 3) =
    (.atom (.split 0 0) true (.lift true (.atom (.split 0 0) true (.lift true (.atom (.split 0
    0) true (.lift true (.atom (.split 0 0) true (.atom (.swapSum (.fin 0) (.fin 0)) true (.atom
    (.split 0 0) false .nil))) .nil (.atom (.split 0 0) false .nil))) .nil (.atom (.split 0 0)
    false .nil))) .nil (.atom (.split 0 0) false .nil))) := by decide

theorem deepComm_nf : normalize (deepComm) =
    (.atom (.split 0 0) true (.lift true (.atom (.split 0 0) true (.lift true (.atom (.split 0
    0) true (.lift true (.atom (.split 0 0) true (.atom (.swapSum (.fin 0) (.fin 0)) true (.atom
    (.split 0 0) false .nil))) .nil (.atom (.swapSum (.fin 0) (.fin 0)) true (.lift true (.atom
    (.split 0 0) true (.atom (.swapSum (.fin 0) (.fin 0)) false (.atom (.split 0 0) false
    .nil))) .nil (.atom (.swapSum (.fin 0) (.fin 0)) false (.atom (.split 0 0) false .nil))))))
    .nil (.atom (.split 0 0) false .nil))) .nil (.atom (.split 0 0) false .nil))) := by decide

theorem deepSib_nf : normalize (deepSib) =
    .nil := by decide

/-! ### Kernel decisions of `StrEq` -/

theorem c2_nonidentity : ¬ StrEq (v) (.id _) := by decide

theorem c3_nonidentity : ¬ StrEq (w3) (.id _) := by decide

theorem cE_nonidentity : ¬ StrEq (cE) (.id _) := by decide

theorem c0_nonidentity : ¬ StrEq (c0) (.id _) := by decide

theorem ctrl_identity : StrEq (ctrl) (.id _) := by decide

theorem sibling_identity : StrEq (sibling) (.id _) := by decide

theorem swapKeys_nonidentity : ¬ StrEq (swapKeys) (.id _) := by decide

theorem cancel_identity : StrEq (cancel) (.id _) := by decide

theorem g_nonidentity : ¬ StrEq (g) (.id _) := by decide

theorem gconj_nonidentity : ¬ StrEq (gconj) (.id _) := by decide

theorem gcomm_nonidentity : ¬ StrEq (gcomm) (.id _) := by decide

theorem kL3_nonidentity : ¬ StrEq (kL 3) (.id _) := by decide

theorem deepComm_nonidentity : ¬ StrEq (deepComm) (.id _) := by decide

theorem deepSib_identity : StrEq (deepSib) (.id _) := by decide

/-! ### Shape of the normal forms -/

theorem deep_liftDepth : (normalize (kL 3)).liftDepth = 3 ∧ (normalize deepComm).liftDepth = 3 := by
  decide

theorem c0_typed : (normalize c0).Typed (.fin 0) (.fin 0) ∧ (normalize c0).Reduced := by decide

theorem gcomm_typed : (normalize gcomm).Typed (.fin 1) (.fin 1) ∧ (normalize gcomm).rootEdges =
    4 := by
  decide

/-- C6: the two swap keys do not cancel, and `SwapProduct[Fin 2, Fin 3]` is not `StrEq` to the
inverse of `SwapProduct[Fin 3, Fin 2]`. -/
theorem swapKeys_not_inverse :
    ¬ StrEq (.atom (.swapProduct (.fin 2) (.fin 3)) :
        Map (.product (.fin 2) (.fin 3)) (.product (.fin 3) (.fin 2)))
      (.inv (.atom (.swapProduct (.fin 3) (.fin 2)))) := by decide

/-- A typed word in segment form: the normal form of `c0` has one lift between root letters. -/
theorem c0_segmented : (normalize c0).Segmented := normalize_segmented c0

end Minerva.Affect.DependentCode.TypedNormalForm.Examples

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.cancel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.cancel

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.x' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.x

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.g' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.g

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.gconj' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.gconj

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.kL' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.kL

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.kR' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.kR

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepComm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepComm

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepSib' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepSib

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c2_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c2_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c3_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c3_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.cE_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.cE_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.ctrl_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.ctrl_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.sibling_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.sibling_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.swapKeys_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.swapKeys_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.cancel_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.cancel_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.g_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.g_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.gconj_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.gconj_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.kL3_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.kL3_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepComm_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepComm_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepSib_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepSib_nf

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c2_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c2_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c3_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c3_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.cE_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.cE_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.ctrl_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.ctrl_identity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.sibling_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.sibling_identity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.swapKeys_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.swapKeys_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.cancel_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.cancel_identity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.g_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.g_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.gconj_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.gconj_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.kL3_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.kL3_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepComm_nonidentity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepComm_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepSib_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.deepSib_identity

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.deep_liftDepth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.deep_liftDepth

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_typed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_typed

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm_typed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.gcomm_typed

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.swapKeys_not_inverse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.swapKeys_not_inverse

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_segmented' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Examples.c0_segmented
