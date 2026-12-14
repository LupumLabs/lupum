import Minerva.Transition.PathCutFeasibility

/-! # Checkpoint observations at attained image cuts

Fix one reached checkpoint profile and its observation projection. A monotone
boundary map has interval fibres. Agreement across each erased occurrence
therefore characterizes when the projected value is determined by the image cut.
A reader on `Set.range p` takes an attained target coordinate as its only data.
For a further stage, the first reader must agree at the attained intermediate
coordinates that the new map identifies. The statements concern the supplied run.
-/

namespace Minerva.Transition.CheckpointDescent

open PathCutFeasibility

variable {n m k : Nat} {State Value : Type*}

/-- An erased occurrence has the same image cut on its two sides. -/
def AgreesOnErased (p : Cut n →o Cut m) (checkpoint : Cut n → State)
    (observe : State → Value) : Prop :=
  ∀ i : Fin n, p i.castSucc = p i.succ →
    observe (checkpoint i.castSucc) = observe (checkpoint i.succ)

/-- For a substitution's width-prefix map, an adjacent equality tests exactly
whether the occurrence at that index has width zero. -/
theorem prefixMap_adjacent_eq_iff {α : Type*} (word : List α) (width : α → Nat)
    (i : Fin word.length) :
    prefixMap word width i.castSucc = prefixMap word width i.succ ↔ width word[i.val] = 0 := by
  rw [Fin.ext_iff]
  change ((word.take i.val).map width).sum = ((word.take (i.val + 1)).map width).sum ↔ _
  rw [List.take_succ_eq_append_getElem i.isLt, List.map_append, List.sum_append_nat]
  simp

/-- Every source occurrence boundary reads back its projected checkpoint. -/
def IsCoordinateRead (p : Cut n →o Cut m) (checkpoint : Cut n → State)
    (observe : State → Value) (read : Set.range p → Value) : Prop :=
  ∀ i, read (Set.rangeFactorization p i) = observe (checkpoint i)

variable {p : Cut n →o Cut m} {checkpoint : Cut n → State} {observe : State → Value}

private theorem agree_of_le (adjacent : AgreesOnErased p checkpoint observe) (y : Cut n) :
    ∀ x : Cut n, x ≤ y → p x = p y → observe (checkpoint x) = observe (checkpoint y) := by
  induction y using Fin.induction with
  | zero =>
    intro x hx _
    rw [le_antisymm hx (Fin.zero_le x)]
  | succ i ih =>
    intro x hx same
    obtain before | rfl := lt_or_eq_of_le hx
    · have prev : x ≤ i.castSucc := Fin.le_castSucc_iff.mpr before
      have erased : p i.castSucc = p i.succ :=
        le_antisymm (p.monotone (Fin.castSucc_le_succ i)) (same ▸ p.monotone prev)
      exact (ih x prev (same.trans erased.symm)).trans (adjacent i erased)
    · rfl

/-- Constancy on every exact fibre is equivalent to agreement across each
zero-width occurrence of this word. -/
theorem agreesOnErased_iff_factorsThrough :
    AgreesOnErased p checkpoint observe ↔ (observe ∘ checkpoint).FactorsThrough p := by
  constructor
  · intro adjacent x y same
    obtain order | order := le_total x y
    · exact agree_of_le adjacent y x order same
    · exact (agree_of_le adjacent x y order same.symm).symm
  · exact fun constant i same => constant same

theorem IsCoordinateRead.factorsThrough {read : Set.range p → Value}
    (correct : IsCoordinateRead p checkpoint observe read) :
    (observe ∘ checkpoint).FactorsThrough p := by
  intro x y same
  exact (correct x).symm.trans ((congrArg read (Subtype.ext same)).trans (correct y))

/-- A unique reader on the attained target cuts exists exactly when the
source observation is constant on each fibre. -/
theorem existsUnique_coordinateRead_iff :
    (∃! read, IsCoordinateRead p checkpoint observe read) ↔
      (observe ∘ checkpoint).FactorsThrough p := by
  constructor
  · rintro ⟨read, correct, _⟩
    exact correct.factorsThrough
  · intro constant
    let read (target : Set.range p) := observe (checkpoint (Set.rangeSplitting p target))
    have correct : IsCoordinateRead p checkpoint observe read :=
      fun i => constant (Set.apply_rangeSplitting p (Set.rangeFactorization p i))
    refine ⟨read, correct, ?_⟩
    intro other agrees
    funext target
    obtain ⟨i, rfl⟩ := Set.rangeFactorization_surjective target
    exact (agrees i).trans (correct i).symm

/-- Given an exact first-stage reader, a composite reader exists precisely
when the first reader agrees on the fibres of the second map restricted to
attained intermediate coordinates. The composite reader is itself unique. -/
theorem existsUnique_coordinateRead_comp_iff (next : Cut m →o Cut k)
    {read : Set.range p → Value} (first : IsCoordinateRead p checkpoint observe read) :
    (∃! finalRead, IsCoordinateRead (next.comp p) checkpoint observe finalRead) ↔
      read.FactorsThrough (fun target : Set.range p => next target.val) := by
  rw [existsUnique_coordinateRead_iff]
  constructor
  · intro composite u v same
    obtain ⟨x, rfl⟩ := Set.rangeFactorization_surjective u
    obtain ⟨y, rfl⟩ := Set.rangeFactorization_surjective v
    exact (first x).trans ((composite same).trans (first y).symm)
  · intro constant x y same
    exact (first x).symm.trans ((constant (a := Set.rangeFactorization p x)
      (b := Set.rangeFactorization p y) same).trans (first y))

end Minerva.Transition.CheckpointDescent

/-- info: 'Minerva.Transition.CheckpointDescent.prefixMap_adjacent_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescent.prefixMap_adjacent_eq_iff

/-- info: 'Minerva.Transition.CheckpointDescent.agreesOnErased_iff_factorsThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescent.agreesOnErased_iff_factorsThrough

/-- info: 'Minerva.Transition.CheckpointDescent.IsCoordinateRead.factorsThrough' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescent.IsCoordinateRead.factorsThrough

/-- info: 'Minerva.Transition.CheckpointDescent.existsUnique_coordinateRead_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescent.existsUnique_coordinateRead_iff

/-- info: 'Minerva.Transition.CheckpointDescent.existsUnique_coordinateRead_comp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescent.existsUnique_coordinateRead_comp_iff
