import MinervaOrder.FutureEvidenceCouplingReindex

/-!
# A nontransparent index quotient

At one world, collapsing the two Boolean indices loses the distinction between
selection before and after the quotient. A nonzero Boolean motive refuses the
canonical full comparison.
-/

namespace MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

abbrev World := PUnit
noncomputable abbrev twoIndex := (LateWorld.ofOrderTop World).aggregate Bool
noncomputable abbrev oneIndex := (LateWorld.ofOrderTop World).aggregate PUnit

noncomputable def quotient : twoIndex ⟶ oneIndex where
  f := { app _ := ↾fun _ => PUnit.unit, naturality _ _ _ := rfl }
  h := by ext c R; change @Eq PUnit _ _; exact Subsingleton.elim _ _

noncomputable def fibreLate : LateWorld (C := oneIndex.A.Elements) ⟨PUnit.unit, PUnit.unit⟩ where
  terminal := CategoryTheory.Limits.IsTerminal.ofUniqueHom
    (fun x => CategoryOfElements.homMk _ _ (homOfLE le_top) (by change @Eq PUnit _ _; exact Subsingleton.elim _ _))
    (fun _ _ => by apply CategoryOfElements.ext; exact Subsingleton.elim _ _)
  thin := fun _ _ _ => by apply CategoryOfElements.ext; exact Subsingleton.elim _ _

noncomputable abbrev motive := fibreLate.aggregate Bool

theorem quotient_noninjective : ¬ Function.Injective (quotient.f.app PUnit.unit) := by
  intro injective
  have same : (false : Bool) = true := injective (a₁ := false) (a₂ := true) rfl
  cases same

theorem motive_not_transparent : ¬ Transparent motive (fiberFunctor (Over.mk quotient.f)) := by
  intro transparent
  let x : oneIndex.A.Elements := ⟨PUnit.unit, PUnit.unit⟩
  let h : (fiberFunctor (Over.mk quotient.f)).obj x := ⟨false, rfl⟩
  let h' : (fiberFunctor (Over.mk quotient.f)).obj x := ⟨true, rfl⟩
  have separated : Separated (fiberFunctor (Over.mk quotient.f)) h h' := by
    intro y f same
    have impossible : (false : Bool) = true := congrArg Subtype.val same
    cases impossible
  have zero := transparent.eq_bottom_of_separated separated (true : motive.A.obj x)
  rw [LateWorld.aggregate_bottom] at zero
  change true = false at zero
  cases zero

theorem no_full_comparison :
    ¬ ∃ m : coupling twoIndex ((Algebra.reindex quotient.f).obj motive) ⟶ coupling oneIndex motive,
      m.f = extensionMap quotient.f motive.A :=
  fun full => motive_not_transparent ((reindex_full_iff quotient motive).mp full)

noncomputable def branchProfile :
    Behavior (totalFunctor ((Algebra.reindex quotient.f).obj motive).A) PUnit.unit :=
  (Behavior.pure (B := totalFunctor ((Algebra.reindex quotient.f).obj motive).A)
    (c := PUnit.unit) ⟨false, true⟩).union (Behavior.pure ⟨true, false⟩)

theorem branchProfile_resolved : resolve twoIndex branchProfile = true := by
  unfold resolve branchProfile
  rw [Behavior.map_union, Behavior.map_pure, Behavior.map_pure]
  exact (LateWorld.ofOrderTop World).aggregate_join Bool false true

theorem merge_marker_bottom :
    mergeCut motive (fiberFunctor (Over.mk quotient.f))
      (c := ⟨PUnit.unit, PUnit.unit⟩) ⟨false, rfl⟩ ⟨true, rfl⟩ true = false := by
  have separated : Separated (fiberFunctor (Over.mk quotient.f))
      (c := ⟨PUnit.unit, PUnit.unit⟩) ⟨false, rfl⟩ ⟨true, rfl⟩ := by
    intro y f same
    have impossible : (false : Bool) = true := congrArg Subtype.val same
    cases impossible
  exact (MergeCut.of_separated motive _ separated true).trans
    (fibreLate.aggregate_bottom Bool _)

set_option backward.isDefEq.respectTransparency false in
theorem source_action :
    (coupling twoIndex ((Algebra.reindex quotient.f).obj motive)).a.app PUnit.unit branchProfile =
      ⟨true, false⟩ := by
  have filtered := congrArg ((totalNatTrans ((Algebra.reindex quotient.f).obj motive).a).app PUnit.unit)
    (filter_eq twoIndex branchProfile true branchProfile_resolved)
  change (coupling twoIndex ((Algebra.reindex quotient.f).obj motive)).a.app PUnit.unit branchProfile =
    ⟨true, motive.a.app _ ((selectProfile ⟨PUnit.unit, true⟩ branchProfile).extendContext quotient.f)⟩ at filtered
  refine filtered.trans ?_
  apply congrArg (fun p : motive.A.obj ⟨PUnit.unit, PUnit.unit⟩ =>
    (⟨true, p⟩ : (totalFunctor ((Algebra.reindex quotient.f).obj motive).A).obj PUnit.unit))
  dsimp only [branchProfile]
  erw [extend_select_union quotient.f (B := motive.A) ⟨PUnit.unit, true⟩,
    extend_select_pure quotient.f (B := motive.A) ⟨PUnit.unit, true⟩ ⟨false, true⟩ true rfl,
    extend_select_pure quotient.f (B := motive.A) ⟨PUnit.unit, true⟩ ⟨true, false⟩ false rfl,
    Merge.self, Behavior.mask_top, AlgebraOrder.action_union, Algebra.action_pure]
  change AlgebraOrder.join motive (mergeCut motive _ _ _ true) false = false
  rw [merge_marker_bottom]
  exact AlgebraOrder.join_self motive false

set_option backward.isDefEq.respectTransparency false in
theorem target_action :
    (coupling oneIndex motive).a.app PUnit.unit (branchProfile.map (extensionMap quotient.f motive.A)) =
      ⟨PUnit.unit, true⟩ := by
  have resolved := action_extension quotient motive branchProfile
  rw [branchProfile_resolved] at resolved
  refine resolved.trans ?_
  apply congrArg (fun p : motive.A.obj ⟨PUnit.unit, PUnit.unit⟩ =>
    (⟨PUnit.unit, p⟩ : (totalFunctor motive.A).obj PUnit.unit))
  dsimp only [branchProfile]
  erw [select_mapped_union quotient.f (B := motive.A) ⟨PUnit.unit, true⟩,
    select_mapped_pure quotient.f (B := motive.A) ⟨PUnit.unit, true⟩ ⟨false, true⟩ true rfl,
    select_mapped_pure quotient.f (B := motive.A) ⟨PUnit.unit, true⟩ ⟨true, false⟩ false rfl,
    AlgebraOrder.action_union, Algebra.action_pure, Algebra.action_pure]
  exact fibreLate.aggregate_join Bool true false

end MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.World

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.twoIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.twoIndex

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.oneIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.oneIndex

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.quotient

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.fibreLate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.fibreLate

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.motive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.motive

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.quotient_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.quotient_noninjective

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.motive_not_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.motive_not_transparent

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.no_full_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.no_full_comparison

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.branchProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.branchProfile

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.branchProfile_resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.branchProfile_resolved

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.merge_marker_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.merge_marker_bottom

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.source_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.source_action

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.target_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.ReindexExamples.target_action
