import MinervaOrder.FutureEvidenceCallableClosure

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples

open CategoryTheory Seeds

private def full : NativeCallable Nat ∅ :=
  ⟨Behavior.pure PUnit.unit, Behavior.pure PUnit.unit, .refl _⟩

private def fullPayload : Payload full where
  input := Behavior.empty
  bits := [true, false]
  admitted := Or.inr (by
    rw [NativeCallable.mem_apply]
    exact Or.inl (Finset.mem_singleton_self _))

theorem transform_flips_nonempty_bits : fullPayload.transform.bits = [false, true] := rfl

theorem transform_changes_input : fullPayload.transform.input ≠ fullPayload.input := by
  intro same
  have equal := congrArg (fun input => input.app (𝟙 (∅ : Finset Nat))) same
  have member : PUnit.unit ∈ fullPayload.transform.input.app (𝟙 (∅ : Finset Nat)) := by
    change PUnit.unit ∈ (full.apply Behavior.empty).app (𝟙 (∅ : Finset Nat))
    rw [NativeCallable.apply_empty]
    exact Finset.mem_singleton_self _
  rw [equal] at member
  exact Finset.notMem_empty _ member

private def growth : (∅ : Finset Nat) ⟶ {0} := homOfLE (Finset.empty_subset _)

private noncomputable def birth : Behavior (unitDisplay Nat) ∅ :=
  (unitSeed {0} (Finset.empty_subset _)).trajectory

private noncomputable def delayedIndex : NativeCallable Nat ∅ := ⟨birth, birth, .refl _⟩

private theorem birth_absent : PUnit.unit ∉ birth.app (𝟙 (∅ : Finset Nat)) := by
  rw [birth, Seed.mem_trajectory, unitSeed_reaches]
  intro included
  have absent : 0 ∈ (∅ : Finset Nat) := included (Finset.mem_singleton_self _)
  exact Finset.notMem_empty _ absent

theorem delayed_initial_bits_empty (payload : Payload delayedIndex) : payload.bits = [] := by
  rcases payload.admitted with empty | member
  · exact empty
  · rw [NativeCallable.mem_apply] at member
    exact (birth_absent (member.elim id And.left)).elim

private noncomputable def laterPayload : Payload (delayedIndex.restrict growth) where
  input := Behavior.empty
  bits := [true, false]
  admitted := Or.inr (by
    rw [NativeCallable.mem_apply]
    left
    change PUnit.unit ∈ birth.app (growth ≫ 𝟙 _)
    rw [birth, Seed.mem_trajectory, unitSeed_reaches])

theorem later_payload_not_from_root (payload : Payload delayedIndex) :
    payload.restrict growth ≠ laterPayload := by
  intro same
  have bits := congrArg Payload.bits same
  rw [restrict_bits, delayed_initial_bits_empty payload] at bits
  cases bits

private noncomputable def initial : (NativeCallable.diagram Nat).Elements := ⟨∅, delayedIndex⟩

private noncomputable def later : (Closure.context Nat).Elements :=
  ⟨{0}, ⟨delayedIndex.restrict growth, laterPayload⟩⟩

private noncomputable def futureArgument :
    initial ⟶ (CategoryOfElements.map (Closure.projection Nat)).obj later :=
  CategoryOfElements.homMk _ _ growth rfl

theorem later_argument_evaluation :
    (Algebra.dependentFamilyEquiv (Closure.projection Nat) (Closure.resultAlgebra Nat).A initial
      ((Closure.value Nat).app initial PUnit.unit)).app futureArgument =
        Behavior.pure (Output.transform laterPayload) :=
  Closure.at_future Nat initial later futureArgument

theorem later_output_bits : (Output.transform laterPayload).value.bits = [false, true] := rfl

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.transform_flips_nonempty_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.transform_flips_nonempty_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.transform_changes_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.transform_changes_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_initial_bits_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.delayed_initial_bits_empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.later_payload_not_from_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.later_payload_not_from_root

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.later_argument_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.later_argument_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.later_output_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Examples.later_output_bits
