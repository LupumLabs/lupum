import Mathlib.Data.Set.Basic

set_option warningAsError true

/-! Assignment cylinders have the 2-Helly property, without a finite-domain assumption. -/

namespace Minerva.Order.PartialAssignment

variable {I K V : Type*}

/-- A joint partial assignment retains every binding of the given assignment. -/
def Extends (joint assignment : K → Option V) : Prop :=
  ∀ k v, assignment k = some v → joint k = some v

/-- All overlaps agree, including overlaps within a single indexed family. -/
def Compatible (family : I → K → Option V) : Prop :=
  ∀ i j k v w, family i k = some v → family j k = some w → v = w

theorem compatible_iff_joint (family : I → K → Option V) :
    Compatible family ↔ ∃ joint, ∀ i, Extends joint (family i) := by
  constructor
  · intro h
    classical
    let joint := fun k =>
      if found : ∃ v, ∃ i, family i k = some v then some (Classical.choose found) else none
    refine ⟨joint, ?_⟩
    intro i k v hv
    have found : ∃ w, ∃ j, family j k = some w := ⟨v, i, hv⟩
    obtain ⟨j, hj⟩ := Classical.choose_spec found
    have equal := h j i k _ v hj hv
    simp only [joint, dif_pos found, equal]
  · rintro ⟨joint, h⟩ i j k v w hv hw
    exact Option.some.inj ((h i k v hv).symm.trans (h j k w hw))

/-- An exact joint contains every family binding and no unsupported binding. -/
def ExactJoint (family : I → K → Option V) (joint : K → Option V) : Prop :=
  ∀ k v, joint k = some v ↔ ∃ i, family i k = some v

theorem ExactJoint.extends {family : I → K → Option V} {joint : K → Option V}
    (jointSpec : ExactJoint family joint) (i : I) : Extends joint (family i) := by
  intro k v binding
  exact (jointSpec k v).mpr ⟨i, binding⟩

theorem ExactJoint.least {family : I → K → Option V} {joint : K → Option V}
    (jointSpec : ExactJoint family joint) (candidate : K → Option V)
    (preserves : ∀ i, Extends candidate (family i)) : Extends candidate joint := by
  intro k v binding
  obtain ⟨i, present⟩ := (jointSpec k v).mp binding
  exact preserves i k v present

theorem ExactJoint.unique {family : I → K → Option V} {left right : K → Option V}
    (leftSpec : ExactJoint family left) (rightSpec : ExactJoint family right) : left = right := by
  funext k
  cases held : left k with
  | none =>
    cases other : right k with
    | none => rfl
    | some v =>
      have bad := (leftSpec k v).mpr ((rightSpec k v).mp other)
      simp [held] at bad
  | some v => exact ((rightSpec k v).mpr ((leftSpec k v).mp held)).symm

theorem compatible_iff_exact_joint (family : I → K → Option V) :
    Compatible family ↔ ∃ joint, ExactJoint family joint := by
  constructor
  · intro compatible
    classical
    obtain ⟨candidate, preserves⟩ := (compatible_iff_joint family).mp compatible
    let joint := fun k => if ∃ i v, family i k = some v then candidate k else none
    refine ⟨joint, ?_⟩
    intro k v
    constructor
    · intro binding
      by_cases support : ∃ i w, family i k = some w
      · have held : candidate k = some v := by simpa [joint, support] using binding
        obtain ⟨i, w, present⟩ := support
        have same : w = v := Option.some.inj ((preserves i k w present).symm.trans held)
        exact ⟨i, same ▸ present⟩
      · simp [joint, support] at binding
    · rintro ⟨i, present⟩
      have support : ∃ i w, family i k = some w := ⟨i, v, present⟩
      simpa [joint, support] using preserves i k v present
  · rintro ⟨joint, jointSpec⟩
    exact (compatible_iff_joint family).mpr ⟨joint, jointSpec.extends⟩

/-- Checking the exact union loses neither an original constraint nor an admissible extension. -/
theorem ExactJoint.agreement_iff {family : I → K → Option V} {joint : K → Option V}
    (jointSpec : ExactJoint family joint) (incoming : K → Option V) :
    (∀ k v w, joint k = some v → incoming k = some w → v = w) ↔
      (∀ i k v w, family i k = some v → incoming k = some w → v = w) := by
  constructor
  · intro agrees i k v w held added
    exact agrees k v w ((jointSpec k v).mpr ⟨i, held⟩) added
  · intro agrees k v w held added
    obtain ⟨i, present⟩ := (jointSpec k v).mp held
    exact agrees i k v w present added

/-- Pairwise intersections of assignment cylinders construct a joint extension. -/
theorem assignment_helly (family : I → K → Option V)
    (pairs : ∀ i j, ∃ joint, Extends joint (family i) ∧ Extends joint (family j)) :
    ∃ joint, ∀ i, Extends joint (family i) := by
  apply (compatible_iff_joint family).mp
  intro i j k v w hv hw
  obtain ⟨joint, hi, hj⟩ := pairs i j
  exact Option.some.inj ((hi k v hv).symm.trans (hj k w hw))

/-- An unequal overlap is an obstruction witnessed by two assignments. -/
theorem conflicting_pair_has_no_joint (a b : K → Option V) (k : K) (v w : V)
    (ha : a k = some v) (hb : b k = some w) (hne : v ≠ w) :
    ¬ ∃ joint, Extends joint a ∧ Extends joint b := by
  rintro ⟨joint, hja, hjb⟩
  exact hne (Option.some.inj ((hja k v ha).symm.trans (hjb k w hb)))

/-- Pairwise intersections alone do not certify arbitrary constraint families. -/
theorem pairwise_not_joint :
    (∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) ∧
      ¬ (∃ k : Fin 3, ∀ i : Fin 3, k ≠ i) := by decide

end Minerva.Order.PartialAssignment

/-- info: 'Minerva.Order.PartialAssignment.compatible_iff_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.compatible_iff_joint

/-- info: 'Minerva.Order.PartialAssignment.assignment_helly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.assignment_helly

/-- info: 'Minerva.Order.PartialAssignment.conflicting_pair_has_no_joint' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.conflicting_pair_has_no_joint

/-- info: 'Minerva.Order.PartialAssignment.pairwise_not_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.pairwise_not_joint

/-- info: 'Minerva.Order.PartialAssignment.ExactJoint.extends' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.ExactJoint.extends

/-- info: 'Minerva.Order.PartialAssignment.ExactJoint.least' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.ExactJoint.least

/-- info: 'Minerva.Order.PartialAssignment.ExactJoint.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.ExactJoint.unique

/-- info: 'Minerva.Order.PartialAssignment.compatible_iff_exact_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.compatible_iff_exact_joint

/-- info: 'Minerva.Order.PartialAssignment.ExactJoint.agreement_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.PartialAssignment.ExactJoint.agreement_iff
