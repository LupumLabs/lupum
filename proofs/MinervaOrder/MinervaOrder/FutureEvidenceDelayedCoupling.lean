import MinervaOrder.FutureEvidenceCouplingReindex
import MinervaOrder.RestrictedEvidenceExamples

/-!
# A nonzero coupling across a delayed merge

The two source indices merge only at the terminal world. The Boolean motive
resolves its obligation there, so the noninjective quotient admits the full
canonical comparison.
-/

namespace MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

abbrev World := Fin 2

def sourceOrder : OrderedDiagram World where
  P := Examples.merging
  le {c} := Fin.cases (fun x y => @LE.le Bool _ x y) (fun _ _ _ => True) c
  refl := by intro c x; fin_cases c; exact le_refl _; trivial
  trans := by intro c x y z; fin_cases c; exact le_trans; exact fun _ _ => trivial
  antisymm := by
    intro c x y
    fin_cases c
    · exact le_antisymm
    · exact fun _ _ => Unit.ext _ _
  map_mono := by
    intro c d f x y below
    fin_cases c <;> fin_cases d
    · exact below
    · trivial
    · exact False.elim (by have := leOfHom f; contradiction)
    · trivial

noncomputable def sourceSup {c : World} : Behavior sourceOrder.P c → sourceOrder.P.obj c :=
  Fin.cases (motive := fun c => Behavior sourceOrder.P c → sourceOrder.P.obj c)
    (fun R => Finset.sup (α := Bool) (R.app (𝟙 0)) id)
    (fun j => Fin.cases (motive := fun j => Behavior sourceOrder.P j.succ → sourceOrder.P.obj j.succ)
      (fun _ => ()) (fun k => Fin.elim0 k) j) c

noncomputable def sourceSuprema : sourceOrder.StableSuprema where
  sup := sourceSup
  upper := by
    intro c R d f p member
    fin_cases c <;> fin_cases d
    · change @LE.le Bool _ p (Finset.sup (α := Bool) (R.app (𝟙 0)) id)
      have same : f = 𝟙 (0 : World) := Subsingleton.elim _ _
      exact Finset.le_sup (α := Bool) (f := id) (same ▸ member)
    · trivial
    · exact False.elim (by have := leOfHom f; contradiction)
    · trivial
  least := by
    intro c R y bound
    fin_cases c
    · change @LE.le Bool _ (Finset.sup (α := Bool) (R.app (𝟙 0)) id) y
      exact Finset.sup_le (α := Bool) (fun p member => bound 0 (𝟙 0) p member)
    · trivial
  stable := by
    intro c d f R
    fin_cases c <;> fin_cases d
    · have same : f = 𝟙 (0 : World) := Subsingleton.elim _ _
      subst f
      change sourceSup R = sourceSup (R.restrict (𝟙 0))
      congr 1
    · exact Unit.ext _ _
    · exact False.elim (by have := leOfHom f; contradiction)
    · exact Unit.ext _ _

noncomputable abbrev source := sourceSuprema.algebra
noncomputable abbrev target := (LateWorld.ofOrderTop World).aggregate PUnit

noncomputable def quotient : source ⟶ target where
  f := { app _ := ↾fun _ => PUnit.unit, naturality _ _ _ := rfl }
  h := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro R
    exact Subsingleton.elim (α := PUnit) _ _

noncomputable def fibreLate : LateWorld (C := target.A.Elements) ⟨1, PUnit.unit⟩ where
  terminal := CategoryTheory.Limits.IsTerminal.ofUniqueHom
    (fun x => CategoryOfElements.homMk _ _ (homOfLE le_top) (Subsingleton.elim (α := PUnit) _ _))
    (fun _ _ => by apply CategoryOfElements.ext; exact Subsingleton.elim _ _)
  thin := fun _ _ _ => by apply CategoryOfElements.ext; exact Subsingleton.elim _ _

noncomputable abbrev motive := fibreLate.aggregate Bool

theorem quotient_noninjective : ¬ Function.Injective (quotient.f.app 0) := by
  intro injective
  have same : (false : Bool) = true := injective (a₁ := false) (a₂ := true) rfl
  cases same

theorem transparent : Transparent motive (fiberFunctor (Over.mk quotient.f)) := by
  letI : Subsingleton ((fiberFunctor (Over.mk quotient.f)).obj ⟨1, PUnit.unit⟩) :=
    ⟨fun x y => Subtype.ext (Unit.ext _ _)⟩
  exact fibreLate.aggregate_transparent Bool _

noncomputable def comparison :
    coupling source ((Algebra.reindex quotient.f).obj motive) ⟶ coupling target motive :=
  reindexMap quotient motive transparent

theorem comparison_carrier : comparison.f = extensionMap quotient.f motive.A := rfl

theorem marker_nonzero :
    (true : motive.A.obj ⟨0, PUnit.unit⟩) ≠ Algebra.bottom motive ⟨0, PUnit.unit⟩ := by
  rw [LateWorld.aggregate_bottom]
  decide

theorem merge_not_current :
    ¬ (merge (fiberFunctor (Over.mk quotient.f))
      (c := ⟨0, PUnit.unit⟩) ⟨false, rfl⟩ ⟨true, rfl⟩).arrows (𝟙 _) := by
  rw [Merge.id_iff]
  intro same
  have impossible : (false : Bool) = true := congrArg Subtype.val same
  cases impossible

theorem merge_marker :
    mergeCut motive (fiberFunctor (Over.mk quotient.f))
      (c := ⟨0, PUnit.unit⟩) ⟨false, rfl⟩ ⟨true, rfl⟩ true = true :=
  transparent _ _ _ _

noncomputable def later : @Quiver.Hom target.A.Elements inferInstance ⟨0, PUnit.unit⟩ ⟨1, PUnit.unit⟩ :=
  CategoryOfElements.homMk _ _ Examples.step rfl

theorem merge_later :
    (merge (fiberFunctor (Over.mk quotient.f))
      (c := ⟨0, PUnit.unit⟩) ⟨false, rfl⟩ ⟨true, rfl⟩).arrows later :=
  Subtype.ext (Unit.ext _ _)

theorem masked_marker_current_empty :
    ((Behavior.pure (B := motive.A) (c := ⟨0, PUnit.unit⟩) true).mask
      (merge (fiberFunctor (Over.mk quotient.f)) ⟨false, rfl⟩ ⟨true, rfl⟩)).app (𝟙 _) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p member
  exact merge_not_current ((Behavior.mem_mask _ _ _ p).mp member).1

end MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.World' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.World

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.sourceOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.sourceOrder

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.sourceSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.sourceSup

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.sourceSuprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.sourceSuprema

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.source

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.target' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.target

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.quotient

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.fibreLate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.fibreLate

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.motive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.motive

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.quotient_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.quotient_noninjective

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.transparent

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.comparison

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.comparison_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.comparison_carrier

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.marker_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.marker_nonzero

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.merge_not_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.merge_not_current

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.merge_marker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.merge_marker

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.later

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.merge_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.merge_later

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.masked_marker_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.DelayedCoupling.masked_marker_current_empty
