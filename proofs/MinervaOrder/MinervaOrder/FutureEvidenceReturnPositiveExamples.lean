import MinervaOrder.FutureEvidenceReturnPositive
import MinervaOrder.RestrictedEvidenceExamples

/-! A current-empty return witness recovers when two values merge at a later world. -/

namespace MinervaOrder.FutureEvidence.ReturnAdmission.Examples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement
open RestrictedEvidence.Examples (World merging step)

noncomputable def mixed : Behavior merging 0 := (Behavior.pure false).union (Behavior.pure true)

noncomputable def point : (tailContext (tail merging)).Elements :=
  ⟨0, ⟨⟨Behavior.pure false, mixed, fun _ f a member =>
    (CurrentGenerated.mem_union_iff _ _ f a).mpr (Or.inl member)⟩, PUnit.unit⟩⟩

noncomputable def future : (tailContext (tail merging)).Elements :=
  ⟨1, (tailContext (tail merging)).map step point.2⟩

noncomputable def later : point ⟶ future := CategoryOfElements.homMk _ _ step rfl

noncomputable def seed : (lowerFamily merging).obj point := ⟨false, rfl⟩

theorem future_singleton : future.2.1.upper = Behavior.pure (B := merging) (c := 1) () := by
  change mixed.restrict step = _
  rw [mixed, Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure]
  change (Behavior.pure (B := merging) (c := 1) ()).union (Behavior.pure (B := merging) (c := 1) ()) = _
  exact Behavior.union_self _

theorem current_empty : (transferProfile merging point seed).app (𝟙 point) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b member
  have same := (mem_transferProfile merging point seed (𝟙 point) b).mp member
  change b.val = false at same
  have profile : mixed = Behavior.pure (B := merging) (c := 0) false :=
    b.property.trans (congrArg Behavior.pure same)
  have current := congrArg (fun R : Behavior merging 0 => R.app (𝟙 0)) profile
  have present : true ∈ mixed.app (𝟙 0) :=
    (CurrentGenerated.mem_union_iff _ _ _ _).mpr
      (Or.inr (by rw [Behavior.pure_current]; exact Finset.mem_singleton_self _))
  rw [current, Behavior.pure_current] at present
  cases Finset.mem_singleton.mp present

theorem future_nonempty : ((transferProfile merging point seed).app later).Nonempty := by
  refine ⟨⟨(), future_singleton⟩, ?_⟩
  exact (mem_transferProfile merging point seed later _).mpr rfl

theorem transfer_nonbottom : transferProfile merging point seed ≠ Behavior.empty := by
  intro same
  have nonempty := future_nonempty
  rw [same] at nonempty
  exact Finset.not_nonempty_empty nonempty

end MinervaOrder.FutureEvidence.ReturnAdmission.Examples

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.mixed

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.point

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.future

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.later

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.seed

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.future_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.future_singleton

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.current_empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.future_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.future_nonempty

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Examples.transfer_nonbottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Examples.transfer_nonbottom
