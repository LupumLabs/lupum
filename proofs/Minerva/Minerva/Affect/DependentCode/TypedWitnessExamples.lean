import Minerva.Affect.DependentCode.TypedWitnessSpecialization

/-! Opt-in controls for the tag witness. Pins agree with the audit oracle.

`false` is the left tag. A moved run is a structural verdict only: `swapKeys` moves under
a typed model, but its intended interpretation is the identity.
-/

namespace Minerva.Affect.DependentCode.TypedWitness.Examples

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Minerva.Affect.DependentCode.TypedWitness.Generic (accepts run validate Refusal)

/-- The call limit of every pin. -/
abbrev limit : Nat := 1000

/-- The end of a run, its movement and its row count. -/
def summary {x : Code} (w : Map x x) (tags : List Bool) : Option (Bool × Nat) :=
  match run w tags limit with
  | .ok o => some (decide (o.start ≠ o.finish), o.state.rows.length)
  | .error _ => none

/-- The refusal of the witness check, if any. -/
def refusal {x : Code} (w : Map x x) (tags : List Bool) : Option Refusal :=
  match validate w tags limit with
  | .ok _ => none
  | .error r => some r

/-- All complete transcripts at the pin limit (`Generic.complete`). -/
abbrev complete {x : Code} (w : Map x x) : Nat → List Bool → List (List Bool) :=
  Generic.complete w limit

/-- `Split[0,0]`. -/
abbrev q : Map (.fin 0) (.sum (.fin 0) (.fin 0)) := .atom (.split 0 0)
/-- C2: `q; SwapSum[Fin 0, Fin 0]; Inv(q)`. -/
abbrev v : Map (.fin 0) (.fin 0) := .comp (.comp q (.atom (.swapSum (.fin 0) (.fin 0)))) (.inv q)
/-- `Split[0,1]; SwapSum[Fin 0, Fin 1]; Inv(Split[1,0])`. -/
abbrev z : Map (.fin 1) (.fin 1) :=
  .comp (.comp (.atom (.split 0 1)) (.atom (.swapSum (.fin 0) (.fin 1))))
    (.inv (.atom (.split 1 0)))
/-- `Radix[1,1]`. -/
abbrev R : Map (.fin 1) (.product (.fin 1) (.fin 1)) := .atom (.radix 1 1)
/-- C3: `z; Radix[1,1]; Inv(Radix[1,1])`. -/
abbrev w3 : Map (.fin 1) (.fin 1) := .comp (.comp z R) (.inv R)
/-- `SwapSum[Fin 1, Fin 1]`. -/
abbrev S : Map (.sum (.fin 1) (.fin 1)) (.sum (.fin 1) (.fin 1)) :=
  .atom (.swapSum (.fin 1) (.fin 1))
/-- C4 `cE`: `Either(z, Id); S; Either(Inv z, Id); Inv S`. -/
abbrev cE : Map (.sum (.fin 1) (.fin 1)) (.sum (.fin 1) (.fin 1)) :=
  .comp (.comp (.comp (.either z (.id _)) S) (.either (.inv z) (.id _))) (.inv S)
/-- `q; Either(v, Id); Inv(q)`. -/
abbrev k : Map (.fin 0) (.fin 0) := .comp (.comp q (.either v (.id _))) (.inv q)
/-- C4 `c0`: the commutator `v; k; Inv v; Inv k`. -/
abbrev c0 : Map (.fin 0) (.fin 0) := .comp (.comp (.comp v k) (.inv v)) (.inv k)
/-- The C4 identity control `v; k; Inv k; Inv v`. -/
abbrev ctrl : Map (.fin 0) (.fin 0) := .comp (.comp (.comp v k) (.inv k)) (.inv v)
/-- C6: `SwapProduct[Fin 2, Fin 3]; SwapProduct[Fin 3, Fin 2]`. -/
abbrev swapKeys : Map (.product (.fin 2) (.fin 3)) (.product (.fin 2) (.fin 3)) :=
  .comp (.atom (.swapProduct (.fin 2) (.fin 3))) (.atom (.swapProduct (.fin 3) (.fin 2)))
/-- `Pair(z, Id)`. -/
abbrev zL : Map (.product (.fin 1) (.fin 1)) (.product (.fin 1) (.fin 1)) := .pair z (.id _)
/-- `Pair(Id, z)`. -/
abbrev zR : Map (.product (.fin 1) (.fin 1)) (.product (.fin 1) (.fin 1)) := .pair (.id _) z
/-- The sibling commutator `[Pair(z, Id), Pair(Id, z)]`. -/
abbrev sibling : Map (.product (.fin 1) (.fin 1)) (.product (.fin 1) (.fin 1)) :=
  .comp (.comp (.comp zL zR) (.inv zL)) (.inv zR)

/-! ### C2 and C3 -/

theorem c2_allLeft : summary v [false, false] = some (true, 3) := by decide

theorem c2_complete :
    complete v 4 [] = [[false, false], [false, true], [true, false], [true, true]] ∧
    (complete v 4 []).all (fun t => accepts v t limit) = true := by decide

theorem c2_nonidentity : ¬ StrEq v (.id _) :=
  accepts_sound (tags := [false, false]) (limit := limit) (by decide)

theorem c3_allLeft : summary w3 [false, false] = some (true, 4) := by decide

theorem c3_complete : (complete w3 4 []).length = 4 ∧
    (complete w3 4 []).all (fun t => accepts w3 t limit) = true := by decide

theorem c3_nonidentity : ¬ StrEq w3 (.id _) :=
  accepts_sound (tags := [false, false]) (limit := limit) (by decide)

/-! ### C4: tags are witness data -/

theorem cE_allLeft : summary cE (List.replicate 7 false) = some (true, 8) := by decide

theorem cE_rightRight_fixed : summary cE [true, true] = some (false, 1) ∧
    refusal cE [true, true] = some .fixed := by decide

theorem cE_complete : (complete cE 8 []).length = 45 ∧
    (complete cE 8 []).filter (fun t => !accepts cE t limit) = [[true, true]] := by decide

theorem cE_nonidentity : ¬ StrEq cE (.id _) :=
  accepts_sound (tags := List.replicate 7 false) (limit := limit) (by decide)

theorem c0_allLeft : summary c0 (List.replicate 7 false) = some (true, 13) := by decide

theorem c0_rightRight_fixed : summary c0 [true, true] = some (false, 3) ∧
    refusal c0 [true, true] = some .fixed := by decide

theorem c0_complete : (complete c0 8 []).length = 45 ∧
    (complete c0 8 []).filter (fun t => !accepts c0 t limit) = [[true, true]] := by decide

theorem c0_nonidentity : ¬ StrEq c0 (.id _) :=
  accepts_sound (tags := List.replicate 7 false) (limit := limit) (by decide)

/-! ### Identities, proved in the ledger -/

/-- `v; k; Inv k; Inv v` is a structural identity. -/
theorem ctrl_strEq : StrEq ctrl (.id _) :=
  .trans (.comp (.assoc v k (.inv k)) (.refl _)) <|
  .trans (.comp (.comp (.refl v) (.invr k)) (.refl _)) <|
  .trans (.comp (.idr v) (.refl _)) (.invr v)

/-- No finished run moves the control. -/
theorem ctrl_fixed {tags : List Bool} {o : Generic.Outcome} (h : run ctrl tags limit = .ok o) :
    o.start = o.finish :=
  run_fixed_of_strEq ctrl_strEq h

theorem ctrl_complete : (complete ctrl 6 []).length = 10 ∧
    (complete ctrl 6 []).all (fun t => !accepts ctrl t limit) = true := by decide

/-- `[Pair(z, Id), Pair(Id, z)]` is a structural identity by (XP), (IP), (FP). -/
theorem sibling_strEq : StrEq sibling (.id _) := by
  have invL : StrEq (.inv zL) (.pair (.inv z) (.id _)) :=
    .trans (.invpair _ _) (.pair (.refl _) (.invid _))
  have invR : StrEq (.inv zR) (.pair (.id _) (.inv z)) :=
    .trans (.invpair _ _) (.pair (.invid _) (.refl _))
  have left : StrEq (.comp (.comp (.comp z (.id _)) (.inv z)) (.id _)) (.id (.fin 1)) :=
    .trans (.idr _) (.trans (.comp (.idr z) (.refl _)) (.invr z))
  have right : StrEq (.comp (.comp (.comp (.id _) z) (.id _)) (.inv z)) (.id (.fin 1)) :=
    .trans (.comp (.idr _) (.refl _)) (.trans (.comp (.idl z) (.refl _)) (.invr z))
  exact .trans (.comp (.comp (.refl _) invL) invR) <|
    .trans (.comp (.comp (.paircomp _ _ _ _) (.refl _)) (.refl _)) <|
    .trans (.comp (.paircomp _ _ _ _) (.refl _)) <|
    .trans (.paircomp _ _ _ _) <|
    .trans (.pair left right) (.pairid _ _)

theorem sibling_complete : (complete sibling 6 []).length = 16 ∧
    (complete sibling 6 []).all (fun t => !accepts sibling t limit) = true := by decide

/-- `g; Inv g` never moves (C6). -/
theorem cancel_strEq : StrEq (.comp q (.inv q)) (.id _) := .invr q

/-! ### C6: swap keys -/

/-- `SwapProduct[Fin 3, Fin 2]` and `SwapProduct[Fin 2, Fin 3]` are different keys. -/
theorem swapKeys_distinct :
    AtomKey.swapProduct (.fin 3) (.fin 2) ≠ AtomKey.swapProduct (.fin 2) (.fin 3) := by decide

theorem swapKeys_moves : summary swapKeys [] = some (true, 2) := by decide

/-- The swap word is a structural nonidentity. -/
theorem swapKeys_nonidentity : ¬ StrEq swapKeys (.id _) :=
  accepts_sound (tags := []) (limit := limit) (by decide)

/-- `SwapProduct[Y,X]` is not structurally the inverse of `SwapProduct[X,Y]`. -/
theorem swapKeys_not_inverse :
    ¬ StrEq (.atom (.swapProduct (.fin 3) (.fin 2)))
      (.inv (.atom (.swapProduct (.fin 2) (.fin 3)))) :=
  fun h => swapKeys_nonidentity (.trans (.comp (.refl _) h) (.invr _))

/-- The intended interpretation fixes the swap word. `NonIdentity` is not intended
inequality. -/
theorem swapKeys_denote : swapKeys.denote = Equiv.refl _ := by
  ext ⟨a, b⟩; rfl


/-! ### Exact transcript sets -/

/-- Fuel 64 exceeds the transcript bound of `cE` and of `c0`. -/
theorem fuel_exceeds_bound : sums (.sum (.fin 1) (.fin 1)) + cE.visits * Generic.tagBound cE < 64 ∧
    sums (.fin 0) + c0.visits * Generic.tagBound c0 < 64 := by decide

/-- `cE` has exactly these 45 finished transcripts, and only `[T, T]` is rejected. -/
theorem cE_transcripts_exact :
    (∀ t, (∃ o, run cE t limit = .ok o) ↔ t ∈ complete cE 64 []) ∧
      (complete cE 64 []).length = 45 ∧
      (complete cE 64 []).filter (fun t => !accepts cE t limit) = [[true, true]] :=
  ⟨fun t => (mem_complete_iff cE limit 64 fuel_exceeds_bound.1 t).symm, by decide⟩

/-- `c0` has exactly these 45 finished transcripts, and only `[T, T]` is rejected. -/
theorem c0_transcripts_exact :
    (∀ t, (∃ o, run c0 t limit = .ok o) ↔ t ∈ complete c0 64 []) ∧
      (complete c0 64 []).length = 45 ∧
      (complete c0 64 []).filter (fun t => !accepts c0 t limit) = [[true, true]] :=
  ⟨fun t => (mem_complete_iff c0 limit 64 fuel_exceeds_bound.2 t).symm, by decide⟩

/-! ### Specialization in the intended model -/

/-- The intended model moves `inl 0` under `SwapSum[Fin 1, Fin 1]`. -/
theorem S_intended_moves :
    Model.intended.eval S (Sum.inl (0 : Fin 1)) ≠ Sum.inl (0 : Fin 1) := by
  intro h
  cases h

/-- Specialization gives a finished moving transcript for `S`. -/
theorem S_tagWitness : ∃ tags o, run S tags S.visits = .ok o ∧ o.start ≠ o.finish :=
  moves_of_model_moves Model.intended S (Sum.inl (0 : Fin 1)) S_intended_moves

/-- The transcript read off the concrete run: the start tag, then the tag of the answer. -/
theorem S_transcript :
    readTags Fin (.sum (.fin 1) (.fin 1)) (Sum.inl (0 : Fin 1)) ++
        readTags Fin (.sum (.fin 1) (.fin 1)) (Model.intended.eval S (Sum.inl (0 : Fin 1))) =
      [false, true] ∧ accepts S [false, true] S.visits = true := by decide

/-! ### Specialization in a model that is not intended -/

/-- Twist `SwapProduct[Fin 3, Fin 2]`; read every other key as intended. -/
def twistAtom : (k : AtomKey) → Val Fin k.src ≃ Val Fin k.tgt
  | .swapProduct (.fin 3) (.fin 2) =>
    (Equiv.prodComm (Fin 3) (Fin 2)).trans (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl (Fin 3)))
  | k => Model.intended.atom k

/-- The twisted model. -/
abbrev twist : Model := ⟨Fin, twistAtom⟩

/-- The twisted model moves `(0, 0)` under the C6 swap word. -/
theorem swapKeys_twist_moves :
    twist.eval swapKeys ((0 : Fin 2), (0 : Fin 3)) ≠ ((0 : Fin 2), (0 : Fin 3)) := fun h =>
  absurd (congrArg (fun p : Fin 2 × Fin 3 => p.1) h) (by decide)

/-- Specialization gives a finished moving transcript for the swap word. -/
theorem swapKeys_tagWitness :
    ∃ tags o, run swapKeys tags swapKeys.visits = .ok o ∧ o.start ≠ o.finish :=
  moves_of_model_moves twist swapKeys ((0 : Fin 2), (0 : Fin 3)) swapKeys_twist_moves

end Minerva.Affect.DependentCode.TypedWitness.Examples

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.limit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.limit

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.summary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.summary

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.refusal

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.q' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.q

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.v' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.v

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.z' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.z

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.R' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.R

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.w3' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.w3

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.S' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.S

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.cE' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.cE

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.k' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.k

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c0' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c0

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.zL' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.zL

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.zR' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.zR

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.sibling' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.sibling

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c2_allLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c2_allLeft

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c2_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c2_complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c2_nonidentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c2_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c3_allLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c3_allLeft

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c3_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c3_complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c3_nonidentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c3_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.cE_allLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.cE_allLeft

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.cE_rightRight_fixed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.cE_rightRight_fixed

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.cE_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.cE_complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.cE_nonidentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.cE_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c0_allLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c0_allLeft

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c0_rightRight_fixed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c0_rightRight_fixed

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c0_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c0_complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c0_nonidentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c0_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl_strEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl_strEq

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl_fixed

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.ctrl_complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.sibling_strEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.sibling_strEq

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.sibling_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.sibling_complete

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.cancel_strEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.cancel_strEq

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_distinct

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_moves' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_moves

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_nonidentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_nonidentity

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_not_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_not_inverse

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_denote

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.fuel_exceeds_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.fuel_exceeds_bound

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.cE_transcripts_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.cE_transcripts_exact

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.c0_transcripts_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.c0_transcripts_exact

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.S_intended_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.S_intended_moves

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.S_tagWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.S_tagWitness

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.S_transcript' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.S_transcript

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.twistAtom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.twistAtom

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.twist

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_twist_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_twist_moves

/-- info: 'Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_tagWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedWitness.Examples.swapKeys_tagWitness
