import MinervaOrder.RestrictedEvidence
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Tactic.FinCases

namespace MinervaOrder.RestrictedEvidence.Examples

open CategoryTheory FunctorToTypesSlice

abbrev World := Fin 2

def step : (0 : World) ⟶ 1 := homOfLE (by decide)

def merging : World ⥤ Type := ComposableArrows.mk₁ (↾fun _ : Bool ↦ ())

def growing : World ⥤ Type := ComposableArrows.mk₁ (↾fun x : Empty ↦ (x.elim : Unit))

def infiniteMerging : World ⥤ Type := ComposableArrows.mk₁ (↾fun _ : Nat ↦ ())

theorem infinite_merge_rejected : ¬FiniteTransport infiniteMerging := by
  intro h
  have all : (Set.univ : Set Nat).Finite := (h step ()).subset (fun _ _ => rfl)
  exact Set.infinite_univ all

theorem merging_finite : FiniteTransport merging := by
  intro s t f y
  fin_cases s
  · change Set.Finite (α := Bool) _
    exact Set.toFinite _
  · change Set.Finite (α := Unit) _
    exact Set.toFinite _

theorem growing_finite : FiniteTransport growing := by
  intro s t f y
  fin_cases s
  · change Set.Finite (α := Empty) _
    exact Set.toFinite _
  · change Set.Finite (α := Unit) _
    exact Set.toFinite _

theorem merging_weakening : Lifts (forget merging) := by
  apply (forget_lifts_iff merging).2
  intro s t f y
  fin_cases s <;> fin_cases t
  · exact ⟨y, rfl⟩
  · exact ⟨false, Unit.ext _ _⟩
  · have h := leOfHom f
    contradiction
  · exact ⟨y, rfl⟩

theorem merging_rejects_contraction : ¬Lifts (diagonal merging) := by
  intro h
  have injective := (diagonal_lifts_iff merging).1 h step
  have bad : false = true := injective (by rfl)
  cases bad

theorem merging_weakening_not_cartesian : ¬Cartesian (forget merging) := by
  intro h
  have bad : false = true := h.2 step rfl rfl
  cases bad

theorem growing_rejects_weakening : ¬Lifts (forget growing) := by
  intro h
  obtain ⟨x, _⟩ := (forget_lifts_iff growing).1 h step ()
  exact x.elim

def stable : World ⥤ Type := (Functor.const World).obj Unit

def selectFalse : stable ⟶ merging :=
  ComposableArrows.homMk₁ (↾fun _ ↦ false) (↾fun _ ↦ ()) rfl

def value : ReadOnlyValue (CategoryOfElements.π stable ⋙ merging) :=
  ReadOnlyValue.ofMap selectFalse

theorem natural_value_rejects_substitution : ¬Lifts value.graph := by
  intro h
  let source : stable.Elements := ⟨0, ()⟩
  let target : stable.Elements := ⟨1, ()⟩
  let f : source ⟶ target := CategoryOfElements.homMk _ _ step rfl
  have bad : true = false := (graph_lifts_iff value).1 h f true rfl
  cases bad

/-- Two successive dependent extensions retain their certified base substitution. -/
def mergingSubstitution : Substitution merging ((Functor.const World).obj PUnit) where
  map := forget merging
  lifts := merging_weakening

def mergingTail : Tail World := ⟨merging, merging_finite⟩

def unitTail : Tail World := ⟨(Functor.const World).obj PUnit, finite_constant PUnit⟩

def twiceExtendedTail (B : Tail unitTail.diagram.Elements)
    (C : Tail (unitTail.extend B).diagram.Elements) : Tail World :=
  (mergingTail.extend (B.reindex mergingSubstitution.map)).extend
    (C.reindex (mergingSubstitution.extend B.diagram).map)

def twiceExtended (B : Tail unitTail.diagram.Elements)
    (C : Tail (unitTail.extend B).diagram.Elements) :
    Substitution (twiceExtendedTail B C).diagram ((unitTail.extend B).extend C).diagram :=
  (mergingSubstitution.extend B.diagram).extend C.diagram

end MinervaOrder.RestrictedEvidence.Examples


/-- info: 'MinervaOrder.RestrictedEvidence.Examples.merging_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.merging_finite

/-- info: 'MinervaOrder.RestrictedEvidence.Examples.growing_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.growing_finite

/-- info: 'MinervaOrder.RestrictedEvidence.Examples.merging_weakening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.merging_weakening

/-- info: 'MinervaOrder.RestrictedEvidence.Examples.merging_rejects_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.merging_rejects_contraction

/-- info: 'MinervaOrder.RestrictedEvidence.Examples.merging_weakening_not_cartesian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.merging_weakening_not_cartesian

/-- info: 'MinervaOrder.RestrictedEvidence.Examples.growing_rejects_weakening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.growing_rejects_weakening

/-- info: 'MinervaOrder.RestrictedEvidence.Examples.natural_value_rejects_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.natural_value_rejects_substitution

/-- info: 'MinervaOrder.RestrictedEvidence.Examples.infinite_merge_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Examples.infinite_merge_rejected
