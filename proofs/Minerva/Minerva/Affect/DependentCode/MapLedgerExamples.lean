import Minerva.Affect.DependentCode.MapLedger

/-! Opt-in ledger controls. Pins agree with the audit scripts (`own/invsw_attack.py`).

A refutation carries the ledger of its model. The SP pair and the self square are
structural nonidentities and `invsw` identities. A self row of order three respects
`structural` and not `invsw`. The ER loop `p` and the E0 loop `v` stay nonidentities under
`invsw`; their erasure needs the ER and E0 packages, which are not ledgers yet.
-/

namespace Minerva.Affect.DependentCode.MapLedger.Examples

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Minerva.Affect.DependentCode.TypedWitness
open Minerva.Affect.DependentCode.MapLedger

/-! ### The validator tables -/

/-- Refutation side: a format ledger accepts the queries it contains. Equality side: a
query ledger accepts the witnesses it contains. -/
theorem contains_table :
    Ledger.structural.contains .structural = true ∧ Ledger.invsw.contains .structural = true ∧
      Ledger.invsw.contains .invsw = true ∧ Ledger.structural.contains .invsw = false := by
  decide

theorem schemas_table :
    Ledger.structural.schemas = [] ∧ Ledger.invsw.schemas = [.sp, .se] := ⟨rfl, rfl⟩

/-! ### Control 1, SP -/

/-- The intended interpretation fixes the SP pair. -/
theorem spPair_denote : spPair.denote = Equiv.refl _ := by
  ext ⟨a, b⟩
  rfl

/-- The tag witness of the kernel agrees: the SP pair is a structural nonidentity. -/
theorem spPair_tagWitness : ¬ StrEq spPair (.id _) :=
  accepts_sound (tags := []) (limit := 1000) (by decide)

/-- A structural refutation of the SP pair is refused for the `invsw` query. -/
theorem spPair_refutation_refused : Ledger.structural.contains .invsw = false ∧
    ¬ LedgerEq .structural spPair (.id _) ∧ LedgerEq .invsw spPair (.id _) :=
  ⟨by decide, spPair_not_structural, spPair_invsw⟩

/-! ### The SE pair -/

/-- `SwapSum[Fin 2,Fin 3]; SwapSum[Fin 3,Fin 2]`. -/
abbrev sePair : Map (.sum (.fin 2) (.fin 3)) (.sum (.fin 2) (.fin 3)) :=
  .comp (.atom (.swapSum (.fin 2) (.fin 3))) (.atom (.swapSum (.fin 3) (.fin 2)))

theorem sePair_invsw : LedgerEq .invsw sePair (.id _) := .se (by decide) _ _

/-- The transposition of the left summand of `Fin 2 ⊕ Fin 3`. -/
def twistLeft : Fin 2 ⊕ Fin 3 ≃ Fin 2 ⊕ Fin 3 := Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)

/-- The intended model with the row of `SwapSum[Fin 3,Fin 2]` followed by `twistLeft`. -/
def seTwist : Model :=
  override intended (.swapSum (.fin 3) (.fin 2))
    ((intended.atom (.swapSum (.fin 3) (.fin 2))).trans twistLeft)

/-- The start point `inl 0` of the SE pair. -/
def seStart : Val seTwist.carrier (.sum (.fin 2) (.fin 3)) := (Sum.inl 0 : Fin 2 ⊕ Fin 3)

theorem seTwist_moves : seTwist.eval sePair seStart ≠ seStart := by
  intro h
  have h1 := congrArg (fun q : Fin 2 ⊕ Fin 3 => Sum.elim (fun a => a.val) (fun b => b.val + 2) q) h
  revert h1
  decide

theorem sePair_not_structural : ¬ LedgerEq .structural sePair (.id _) :=
  refutation_descends (respectsLedger_structural seTwist) (Ledger.le_refl _) sePair seStart
    seTwist_moves

/-! ### The self square and the order-three self row -/

/-- `SwapProduct[Fin 2,Fin 2]; SwapProduct[Fin 2,Fin 2]`. -/
abbrev selfSq : Map (.product (.fin 2) (.fin 2)) (.product (.fin 2) (.fin 2)) :=
  .comp (.atom (.swapProduct (.fin 2) (.fin 2))) (.atom (.swapProduct (.fin 2) (.fin 2)))

/-- (SP) at `X = U`: the self square is an `invsw` identity. -/
theorem selfSq_invsw : LedgerEq .invsw selfSq (.id _) := .sp (by decide) _ _

/-- A three-cycle on `Fin 2 × Fin 2`: `(0,0) ↦ (1,0) ↦ (0,1) ↦ (0,0)`. -/
def cycle3 : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 :=
  (Equiv.swap (0, 0) (0, 1)).trans (Equiv.swap (0, 1) (1, 0))

theorem cycle3_cube : ∀ a b : Fin 2, cycle3 (cycle3 (cycle3 (a, b))) = (a, b) := by decide

theorem cycle3_square_moves : cycle3 (cycle3 (0, 0)) ≠ (0, 0) := by decide

/-- The intended model with a self row of order three at `SwapProduct[Fin 2,Fin 2]`. -/
def order3 : Model := override intended (.swapProduct (.fin 2) (.fin 2)) cycle3

/-- The start point `(0, 0)` of the self square. -/
def selfStart : Val order3.carrier (.product (.fin 2) (.fin 2)) := ((0, 0) : Fin 2 × Fin 2)

theorem order3_moves : order3.eval selfSq selfStart ≠ selfStart := by
  intro h
  have h1 := congrArg (fun q : Fin 2 × Fin 2 => (q.1.val, q.2.val)) h
  revert h1
  decide

theorem order3_respects_structural : RespectsLedger order3 .structural :=
  respectsLedger_structural order3

/-- The order-three self row breaks (SP) at `X = U`. -/
theorem order3_not_respects_invsw : ¬ RespectsLedger order3 .invsw := fun h =>
  order3_moves (by rw [h selfSq_invsw]; rfl)

theorem order3_not_reversal : ¬ Reversal order3 := fun h =>
  order3_not_respects_invsw (respectsLedger_invsw_of_reversal h)

theorem selfSq_not_structural : ¬ LedgerEq .structural selfSq (.id _) :=
  refutation_descends order3_respects_structural (Ledger.le_refl _) selfSq selfStart order3_moves

/-! ### The hidden E0 square -/

/-- `Pair(Id[Fin 0], SwapProduct[Fin 2,Fin 2]^2)`. -/
abbrev hiddenSq :
    Map (.product (.fin 0) (.product (.fin 2) (.fin 2)))
      (.product (.fin 0) (.product (.fin 2) (.fin 2))) :=
  .pair (.id _) selfSq

/-- `invsw` erases the hidden square through (SP) at `X = U`, (FP) and congruence. -/
theorem hiddenSq_invsw : LedgerEq .invsw hiddenSq (.id _) :=
  .trans (.pair (.refl _) selfSq_invsw) (.str (.pairid _ _))

/-- The kernel tag witness separates the hidden square structurally. -/
theorem hiddenSq_not_structural : ¬ LedgerEq .structural hiddenSq (.id _) := fun h =>
  (accepts_sound (w := hiddenSq) (tags := []) (limit := 1000) (by decide))
    (ledgerEq_structural_iff.mp h)

/-! ### ER loop `p` and E0 loop `v`: nonidentities under `invsw` -/

/-- Control 1, ER: `p = Split[0,1]; SwapSum[Fin 0,Fin 1]; Inv(Split[1,0])` on `Fin 1`. -/
abbrev erLoop : Map (.fin 1) (.fin 1) :=
  .comp (.comp (.atom (.split 0 1)) (.atom (.swapSum (.fin 0) (.fin 1)))) (.inv (.atom (.split 1 0)))

/-- Control 1, E0: `v = Split[0,0]; SwapSum[Fin 0,Fin 0]; Inv(Split[0,0])` on `Fin 0`. -/
abbrev e0Loop : Map (.fin 0) (.fin 0) :=
  .comp (.comp (.atom (.split 0 0)) (.atom (.swapSum (.fin 0) (.fin 0)))) (.inv (.atom (.split 0 0)))

/-- A model over `Nat` carriers with canonical swaps. Radix and split rows are the Mathlib
pairing and parity equivalences. -/
def natCanon : Model where
  carrier _ := Nat
  atom
    | .radix _ _ => Nat.pairEquiv.symm
    | .split _ _ => Equiv.natSumNatEquivNat.symm
    | .swapProduct _ _ => Equiv.prodComm _ _
    | .swapSum _ _ => Equiv.sumComm _ _

theorem natCanon_reversal : Reversal natCanon :=
  ⟨fun _ _ => Equiv.ext fun _ => rfl, fun _ _ => Equiv.ext fun z => by cases z <;> rfl⟩

theorem natCanon_respects_invsw : RespectsLedger natCanon .invsw :=
  respectsLedger_invsw_of_reversal natCanon_reversal

/-- The start label `0`. -/
def natStart (n : Nat) : Val natCanon.carrier (.fin n) := (0 : Nat)

theorem erLoop_moves : natCanon.eval erLoop (natStart 1) ≠ natStart 1 := by
  intro h
  have h1 := congrArg (fun q : Nat => q) h
  revert h1
  decide

theorem e0Loop_moves : natCanon.eval e0Loop (natStart 0) ≠ natStart 0 := by
  intro h
  have h1 := congrArg (fun q : Nat => q) h
  revert h1
  decide

/-- `invsw` does not erase the ER loop. -/
theorem erLoop_not_invsw : ¬ LedgerEq .invsw erLoop (.id _) :=
  refutation_descends natCanon_respects_invsw (Ledger.le_refl _) erLoop _ erLoop_moves

/-- `invsw` does not erase the E0 loop. -/
theorem e0Loop_not_invsw : ¬ LedgerEq .invsw e0Loop (.id _) :=
  refutation_descends natCanon_respects_invsw (Ledger.le_refl _) e0Loop _ e0Loop_moves

/-- The same refutation descends to `structural`. -/
theorem erLoop_not_structural : ¬ LedgerEq .structural erLoop (.id _) :=
  refutation_descends natCanon_respects_invsw (Ledger.structural_le _) erLoop _ erLoop_moves

/-- The intended interpretation fixes the ER loop: `Fin 1` has one point. -/
theorem erLoop_denote : erLoop.denote = Equiv.refl _ :=
  Equiv.ext fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The intended interpretation fixes the E0 loop: `Fin 0` is empty. -/
theorem e0Loop_denote : e0Loop.denote = Equiv.refl _ :=
  Equiv.ext fun a => (a : Fin 0).elim0

/-! ### Equality ascends -/

/-- A structural equality is an `invsw` equality. -/
theorem cancel_ascends :
    LedgerEq .invsw (.comp (.atom (.split 0 0)) (.inv (.atom (.split 0 0)))) (.id (.fin 0)) :=
  equality_valid_of_contains (witness := .structural) (by decide) (.str (.invr _))

end Minerva.Affect.DependentCode.MapLedger.Examples

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.contains_table' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.contains_table

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.schemas_table' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.schemas_table

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.spPair_denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.spPair_denote

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.spPair_tagWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.spPair_tagWitness

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.spPair_refutation_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.spPair_refutation_refused

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.sePair' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.sePair

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.sePair_invsw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.sePair_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.twistLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.twistLeft

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.seTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.seTwist

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.seStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.seStart

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.seTwist_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.seTwist_moves

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.sePair_not_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.sePair_not_structural

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.selfSq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.selfSq

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.selfSq_invsw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.selfSq_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.cycle3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.cycle3

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.cycle3_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.cycle3_cube

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.cycle3_square_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.cycle3_square_moves

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.order3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.order3

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.selfStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.selfStart

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.order3_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.order3_moves

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.order3_respects_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.order3_respects_structural

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.order3_not_respects_invsw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.order3_not_respects_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.order3_not_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.order3_not_reversal

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.selfSq_not_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.selfSq_not_structural

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.hiddenSq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.hiddenSq

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.hiddenSq_invsw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.hiddenSq_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.hiddenSq_not_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.hiddenSq_not_structural

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.erLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.erLoop

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.natCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.natCanon

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.natCanon_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.natCanon_reversal

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.natCanon_respects_invsw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.natCanon_respects_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.natStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.natStart

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_moves

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop_moves

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_not_invsw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_not_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop_not_invsw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop_not_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_not_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_not_structural

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.erLoop_denote

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop_denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.e0Loop_denote

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Examples.cancel_ascends' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Examples.cancel_ascends
