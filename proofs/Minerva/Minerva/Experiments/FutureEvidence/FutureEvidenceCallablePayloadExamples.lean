import MinervaOrder.FutureEvidenceCallablePayload

/-!+# Native payload admission and future equality

The same nonempty data is admitted by a full-output callable and rejected by
an empty-output callable. A delayed callable becomes full after its birth.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples

open CategoryTheory Seeds

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom}

private def emptyOutput (Atom : Type u) (root : Finset Atom) : NativeCallable Atom root :=
  ⟨Behavior.empty, Behavior.empty, .refl _⟩

private def fullOutput (Atom : Type u) (root : Finset Atom) : NativeCallable Atom root :=
  ⟨Behavior.pure PUnit.unit, Behavior.pure PUnit.unit, .refl _⟩

private noncomputable def delayed (name : Atom) (root : Finset Atom) : NativeCallable Atom root :=
  let region := (unitSeed (insert name root) (Finset.subset_insert _ _)).trajectory
  ⟨region, region, .refl _⟩

omit [DecidableEq Atom] in
theorem empty_list_admitted (input : Behavior (unitDisplay Atom) root) :
    ∃ payload : Payload (emptyOutput Atom root), payload.input = input ∧ payload.bits = [] :=
  ⟨Payload.empty _ input, rfl, rfl⟩

omit [DecidableEq Atom] in
theorem nonempty_list_rejected (input : Behavior (unitDisplay Atom) root)
    (bits : List Bool) (nonempty : bits ≠ []) :
    ¬ ∃ payload : Payload (emptyOutput Atom root), payload.input = input ∧ payload.bits = bits := by
  rw [Payload.nonempty_iff _ _ _ nonempty, NativeCallable.mem_apply]
  simp [emptyOutput, Behavior.empty]

omit [DecidableEq Atom] in
theorem full_list_admitted (input : Behavior (unitDisplay Atom) root) (bits : List Bool) :
    ∃ payload : Payload (fullOutput Atom root), payload.input = input ∧ payload.bits = bits := by
  refine ⟨⟨input, bits, Or.inr ?_⟩, rfl, rfl⟩
  rw [NativeCallable.mem_apply]
  left
  exact Finset.mem_singleton_self _

theorem delayed_list_admitted_iff (name : Atom) (input : Behavior (unitDisplay Atom) root)
    (bits : List Bool) (nonempty : bits ≠ []) :
    (∃ payload : Payload (delayed name root), payload.input = input ∧ payload.bits = bits) ↔
      name ∈ root := by
  rw [Payload.nonempty_iff _ _ _ nonempty, NativeCallable.mem_apply]
  change (PUnit.unit ∈ (unitSeed (insert name root) (Finset.subset_insert _ _)).trajectory.app (𝟙 root) ∨
    PUnit.unit ∈ (unitSeed (insert name root) (Finset.subset_insert _ _)).trajectory.app (𝟙 root) ∧
      PUnit.unit ∈ input.app (𝟙 root)) ↔ name ∈ root
  rw [or_iff_left_of_imp And.left, Seed.mem_trajectory, unitSeed_reaches]
  exact ⟨fun included => included (Finset.mem_insert_self _ _),
    fun present => Finset.insert_subset present (Finset.Subset.refl _)⟩

theorem delayed_ne_full (name : Atom) (absent : name ∉ root) :
    delayed name root ≠ fullOutput Atom root := by
  intro same
  obtain ⟨payload, input, bits⟩ :=
    full_list_admitted (Atom := Atom) (root := root) Behavior.empty [true]
  have admitted : ∃ p : Payload (delayed name root),
      p.input = Behavior.empty ∧ p.bits = [true] :=
    ⟨payload.cast same.symm, (Payload.cast_input _ _).trans input,
      (Payload.cast_bits _ _).trans bits⟩
  exact absent ((delayed_list_admitted_iff name Behavior.empty [true] (by decide)).mp admitted)

theorem delayed_becomes_full (name : Atom) :
    (delayed name root).restrict (homOfLE (Finset.subset_insert name root)) =
      fullOutput Atom (insert name root) := by
  have components :
      ((unitSeed (insert name root) (Finset.subset_insert _ _)).trajectory).restrict
        (homOfLE (Finset.subset_insert name root)) = Behavior.pure PUnit.unit := by
    apply Behavior.ext
    intro endpoint f
    ext b
    have unique : b = PUnit.unit := Subsingleton.elim _ _
    subst b
    change (PUnit.unit ∈ (unitSeed (insert name root) (Finset.subset_insert _ _)).trajectory.app
      (homOfLE (Finset.subset_insert name root) ≫ f)) ↔ PUnit.unit ∈ {PUnit.unit}
    rw [Seed.mem_trajectory, unitSeed_reaches]
    exact iff_of_true (leOfHom f) (Finset.mem_singleton_self _)
  exact Refinement.ext components components

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.empty_list_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.empty_list_admitted

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.nonempty_list_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.nonempty_list_rejected

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.full_list_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.full_list_admitted

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_list_admitted_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_list_admitted_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_ne_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_ne_full

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_becomes_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_becomes_full
