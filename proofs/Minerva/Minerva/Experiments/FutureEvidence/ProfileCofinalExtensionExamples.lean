import Minerva.Experiments.FutureEvidence.ProfileCofinalExtension
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
An independent infinite-world positive control: the one-object group ℤ acts
trivially on (ℕ, max, 0). The selected lift and square data are constructed
directly, before the resulting full or thin action. Neither finite outgoing
arrows nor ascending-chain termination is an assumption.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileAdmissible ProfileCofinalExtension

abbrev World := SingleObj (Multiplicative ℤ)

abbrev values : World ⥤ Type where
  obj _ := ℕ
  map _ := ↾id
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev joins : Joins values where
  order _ := inferInstanceAs (SemilatticeSup ℕ)
  bottom _ := 0
  bottom_le _ _ := Nat.zero_le _
  map_bottom _ := rfl
  map_sup _ _ _ := rfl

noncomputable def selection : Selection World := by
  classical
  exact ⟨fun c => {⟨c, 𝟙 c⟩}⟩

theorem selected_eq {c : World} (e : Selected selection c) : e.1 = ⟨c, 𝟙 c⟩ :=
  Finset.mem_singleton.mp e.2

theorem cofinal : Cofinal joins selection := by
  intro c d f
  refine ⟨⟨⟨⟨c, 𝟙 c⟩, Finset.mem_singleton_self _⟩, inv f, ?_, ?_⟩⟩
  · exact IsIso.hom_inv_id f
  · exact fun below => below

def adjoints : Adjoints joins selection where
  delta _ a := a.1
  adjunction _ _ _ := Iff.rfl

theorem all_admissible {c d : World} (f : c ⟶ d) (a : ℕ) :
    Admissible (X := values) f a := by
  intro e h
  apply (Set.finite_singleton a).subset
  rintro z ⟨g, _, value⟩
  exact Set.mem_singleton_iff.mpr value.symm

theorem derived_lift_eq {c d : World} (f : c ⟶ d) (a : Atom values f) :
    adjoints.lift cofinal f a = a.1 := by
  apply joins.antisymm
  · exact (adjoints.lift_adjunction cofinal f a a.1).mpr (joins.refl _)
  · exact (adjoints.lift_adjunction cofinal f a _).mp (joins.refl _)

theorem squareValues_id {c b : World} (h : c ⟶ b) (a : ℕ)
    (ha : Admissible (X := values) (𝟙 c) a) :
    squareValues (X := values) (𝟙 c) h a ha (𝟙 b) = {a} := by
  classical
  ext z
  rw [mem_squareValues, Finset.mem_singleton]
  constructor
  · rintro ⟨g, _, value⟩
    exact value.symm
  · intro value
    exact ⟨h, by simp, value.symm⟩

theorem squareSup_eq {c b : World} (e : Selected selection c) (h : c ⟶ b)
    (a : Atom values e.1.2) : adjoints.squareSup e h a = a.1 := by
  classical
  obtain ⟨s, member⟩ := e
  have same : s = ⟨c, 𝟙 c⟩ := Finset.mem_singleton.mp member
  subst s
  apply joins.antisymm
  · apply (joins.finiteSup_le_iff _ _ _).mpr
    intro k _
    rcases k with ⟨s, hk⟩
    have same : s = ⟨b, 𝟙 b⟩ := Finset.mem_singleton.mp hk
    subst s
    apply (joins.finiteSup_le_iff _ _ _).mpr
    intro z _
    have hz : z.1 = a.1 := by
      obtain ⟨g, _, value⟩ := (mem_squareValues _ _ _ _ _ _).mp z.2
      exact value.symm
    exact hz.le
  · unfold Adjoints.squareSup
    apply joins.trans (y := adjoints.delta ⟨⟨b, 𝟙 b⟩, Finset.mem_singleton_self _⟩
      ⟨a.1, square_value_admissible (h := h) (k := 𝟙 b) a.2
        (by rw [squareValues_id]; exact Finset.mem_singleton_self _)⟩)
    · exact joins.refl _
    · have outer := (joins.finiteSup_le_iff _ _ _).mp (joins.refl
        (adjoints.squareSup ⟨⟨c, 𝟙 c⟩, member⟩ h a))
      have inner := (joins.finiteSup_le_iff _ _ _).mp
        (outer ⟨⟨b, 𝟙 b⟩, Finset.mem_singleton_self _⟩ (Finset.mem_attach _ _))
      exact inner ⟨a.1, by rw [squareValues_id]; exact Finset.mem_singleton_self _⟩
        (Finset.mem_attach _ _)

def lifts : Lifts joins selection where
  adjoints := adjoints
  square e h a := (squareSup_eq e h a).symm

noncomputable def thin : ThinAlgebra World := restrict (lifts.suprema cofinal).algebra

/-- The thin action is the restriction of the action constructed from the
explicit selected data above, rather than an assumed extension. -/
noncomputable def criterion : CofinalCriterion thin joins selection where
  cofinal := cofinal
  compatible := (Extension.ofAlgebra (lifts.suprema cofinal).algebra).compatible joins
    (fun _ x y => lifts.evaluate_pure_union cofinal x y)
  lifts := lifts

noncomputable def currentMax {c : World} (R : Behavior values c) : ℕ :=
  joins.finiteSup (R.app (𝟙 c)) id

theorem evaluate_currentMax {c : World} (R : Behavior values c) :
    adjoints.evaluate R = currentMax R := by
  apply joins.antisymm
  · apply (adjoints.evaluate_le_iff cofinal _ _).mpr
    apply (selected_upperBound_iff joins selection cofinal _ _).mpr
    intro e he a ha
    obtain rfl : e = ⟨c, 𝟙 c⟩ := Finset.mem_singleton.mp he
    exact (joins.finiteSup_le_iff _ _ _).mp (joins.refl (currentMax R)) a ha
  · apply (joins.finiteSup_le_iff _ _ _).mpr
    intro a ha
    exact adjoints.evaluate_upper cofinal R c (𝟙 c) a ha

theorem action_currentMax {c : World} (R : Behavior values c) :
    criterion.extension.action.app c R = currentMax R := evaluate_currentMax R

theorem thin_currentMax {c : World} (R : ProfilePartialElements.ThinProfile values c) :
    thin.a.app c R = currentMax R.1 := evaluate_currentMax R.1

theorem outgoing_infinite (c : World) : Infinite (Σ d : World, c ⟶ d) := by
  apply Infinite.of_injective (fun n : Multiplicative ℤ => (⟨c, n⟩ : Σ d, c ⟶ d))
  intro n m same
  exact eq_of_heq (Sigma.mk.inj_iff.mp same).2

theorem not_finiteFutures : ¬ FiniteFutures World := by
  intro finite
  haveI : FiniteFutures World := finite
  haveI := outgoing_infinite (SingleObj.star (Multiplicative ℤ))
  exact not_finite (Σ d : World, SingleObj.star (Multiplicative ℤ) ⟶ d)

/-- An explicit infinite strictly increasing chain rules out an ascending-chain
termination premise on the value order; it says nothing about computation. -/
theorem strictly_ascending : StrictMono (fun n : ℕ => (n : values.obj
    (SingleObj.star (Multiplicative ℤ)))) := fun _ _ below => below

theorem no_ascending_acc (n : ℕ) : ¬ Acc (fun a b : ℕ => b < a) n := by
  intro accessible
  induction accessible with
  | intro n _ ih => exact ih (n + 1) (Nat.lt_succ_self n)

theorem currentMax_unbounded (n : ℕ) :
    currentMax (Behavior.pure (B := values) (c := SingleObj.star (Multiplicative ℤ)) (n + 1)) > n := by
  unfold currentMax
  rw [Behavior.pure_current]
  change ({n + 1} : Finset ℕ).sup id > n
  rw [Finset.sup_singleton]
  exact Nat.lt_succ_self n

end Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.World

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.values

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.joins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.joins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.selection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.selection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.selected_eq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.selected_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.cofinal

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.adjoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.adjoints

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.all_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.all_admissible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.derived_lift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.derived_lift_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.squareValues_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.squareValues_id

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.squareSup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.squareSup_eq

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.lifts

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.thin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.criterion

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.currentMax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.currentMax

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.evaluate_currentMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.evaluate_currentMax

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.action_currentMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.action_currentMax

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.thin_currentMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.thin_currentMax

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.outgoing_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.outgoing_infinite

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.not_finiteFutures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.not_finiteFutures

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.strictly_ascending' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.strictly_ascending

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.no_ascending_acc' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.no_ascending_acc

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.currentMax_unbounded' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCofinalExtensionExamples.currentMax_unbounded
