import Minerva.Affect.HistoryInsertion.Order
import MinervaOrder.RestrictedEvidenceExamples

/-! Proper merger and late evidence use the actual actions on canonical aggregates. -/

namespace Minerva.Affect.HistoryInsertion.Examples

open CategoryTheory MinervaOrder.FutureEvidence MinervaOrder.RestrictedEvidence.Examples

private abbrev singleton : World ⥤ Type := (Functor.const World).obj Unit
private noncomputable abbrev freeSingleton : Algebra World := monad.free.obj singleton

theorem proper_merger_current :
    (mergeCut freeSingleton merging (c := 0) false true (Behavior.pure (c := 0) ())).app (𝟙 0) = ∅ := by
  rw [mergeCut, Cut.free]
  apply Finset.ext
  intro y
  rw [Behavior.mem_mask]
  constructor
  · intro member
    have impossible : false = true := (Merge.id_iff merging (c := 0) false true).mp member.1
    cases impossible
  · intro member
    exact (Finset.notMem_empty y member).elim

theorem proper_merger_future :
    (mergeCut freeSingleton merging (c := 0) false true (Behavior.pure (c := 0) ())).app step = {()} := by
  classical
  rw [mergeCut, Cut.free]
  change (if (merge merging (c := 0) false true).arrows step then {()} else ∅) = {()}
  rw [if_pos (show (merge merging (c := 0) false true).arrows step from rfl)]

theorem proper_merger_nontrivial :
    mergeCut freeSingleton merging (c := 0) false true (Behavior.pure (c := 0) ()) ≠ Algebra.bottom freeSingleton 0 ∧
      mergeCut freeSingleton merging (c := 0) false true (Behavior.pure (c := 0) ()) ≠ Behavior.pure (c := 0) () := by
  constructor
  · intro same
    have component := congrArg (fun R : Behavior singleton 0 => R.app step) same
    rw [proper_merger_future] at component
    change ({()} : Finset Unit) = ∅ at component
    exact Finset.notMem_empty () (component ▸ Finset.mem_singleton_self ())
  · intro same
    have component := congrArg (fun R : Behavior singleton 0 => R.app (𝟙 0)) same
    rw [proper_merger_current, Behavior.pure_current] at component
    exact Finset.notMem_empty () (component.symm ▸ Finset.mem_singleton_self ())

private noncomputable abbrev mergerAggregate := Aggregate.canonical (pulled merging freeSingleton)

/-- The adjunction retains the proper future merge cut between the two insertions. -/
theorem proper_merger_order (x : freeSingleton.A.obj 0) :
    AlgebraOrder.Le mergerAggregate.algebra (insert merging freeSingleton mergerAggregate (c := 0) false x)
        (insert merging freeSingleton mergerAggregate (c := 0) true (Behavior.pure (c := 0) ())) ↔
      AlgebraOrder.Le freeSingleton x
        (mergeCut freeSingleton merging (c := 0) false true (Behavior.pure (c := 0) ())) := by
  simpa only [insert, filter_unit] using
    (insert_le_iff merging freeSingleton mergerAggregate (c := 0) false x
      (insert merging freeSingleton mergerAggregate (c := 0) true (Behavior.pure (c := 0) ())))

private def histories : World ⥤ Type := ComposableArrows.mk₁ (↾fun _ : Unit => false)
private abbrev lateWorld : LateWorld (1 : World) := LateWorld.ofOrderTop World
private noncomputable abbrev evidence : Algebra World := lateWorld.aggregate Bool
private noncomputable abbrev aggregate := Aggregate.canonical (pulled histories evidence)

private noncomputable def lateValue : aggregate.algebra.A.obj 0 :=
  aggregate.algebra.a.app 0
    (lateWorld.late aggregate.algebra.A 0 (insert histories evidence aggregate (c := 1) true true))

private theorem future_separated : Separated histories (c := 1) false true := by
  intro d f
  have top : d = 1 := le_antisymm (Fin.le_last d) (leOfHom f)
  subst d
  have same : f = 𝟙 (1 : World) := Subsingleton.elim _ _
  subst f
  rw [histories.map_id_apply, histories.map_id_apply]
  exact Bool.false_ne_true

theorem late_value_fold : (fold histories evidence aggregate).f.app 0 lateValue = true := by
  change (fold histories evidence aggregate).f.app 0 (aggregate.algebra.a.app 0 _) = true
  rw [Algebra.hom_action, lateWorld.late_map, fold_insert]
  exact lateWorld.aggregate_late Bool 0 true

set_option backward.isDefEq.respectTransparency false in
theorem late_value_filter : filter histories evidence aggregate (c := 0) () lateValue = false := by
  classical
  change filter histories evidence aggregate (c := 0) () (aggregate.algebra.a.app 0 _) = _
  rw [filter_action]
  change _ = Algebra.bottom evidence 0
  apply AlgebraOrder.Le.antisymm _ (AlgebraOrder.bottom_le evidence _)
  apply AlgebraOrder.action_least
  intro d f y member
  rw [AlgebraOrder.map_bottom]
  change y ∈ ((lateWorld.late aggregate.algebra.A 0
    (insert histories evidence aggregate (c := 1) true true)).app f).image
      (filter histories evidence aggregate (histories.map f ())) at member
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨g, rfl⟩ := (lateWorld.mem_late aggregate.algebra.A 0 _ f v).mp hv
  have final : d = 1 := le_antisymm (Fin.le_last d) (leOfHom g)
  subst d
  have gid : g = 𝟙 (1 : World) := Subsingleton.elim _ _
  have fid : f = step := Subsingleton.elim _ _
  subst g
  subst f
  rw [aggregate.algebra.A.map_id_apply]
  change AlgebraOrder.Le evidence
    (filter histories evidence aggregate (c := 1) false
      (insert histories evidence aggregate (c := 1) true true)) (Algebra.bottom evidence 1)
  have overlap : filter histories evidence aggregate (c := 1) false
      (insert histories evidence aggregate (c := 1) true true) =
        mergeCut evidence histories (c := 1) false true true :=
    filter_unit histories evidence aggregate (c := 1) false true true
  rw [overlap, MergeCut.of_separated evidence histories future_separated]
  exact AlgebraOrder.Le.refl _ _

theorem late_value_nonzero : lateValue ≠ Algebra.bottom aggregate.algebra 0 := by
  intro same
  have mapped := congrArg ((fold histories evidence aggregate).f.app 0) same
  rw [late_value_fold, Algebra.hom_bottom] at mapped
  change true = false at mapped
  cases mapped

set_option backward.isDefEq.respectTransparency false in
theorem late_value_outside_current_insertions (x : evidence.A.obj 0) :
    lateValue ≠ insert histories evidence aggregate (c := 0) () x := by
  classical
  intro same
  have selected := congrArg (filter histories evidence aggregate (c := 0) ()) same
  have overlap : filter histories evidence aggregate (c := 0) ()
      (insert histories evidence aggregate (c := 0) () x) = x :=
    (filter_unit histories evidence aggregate (c := 0) () () x).trans
      (MergeCut.self evidence histories (c := 0) () x)
  rw [late_value_filter, overlap] at selected
  have isBottom : insert histories evidence aggregate (c := 0) () x = Algebra.bottom aggregate.algebra 0 := by
    subst x
    have emptyAction := insert_action histories evidence aggregate (c := 0) () (Behavior.empty : Behavior evidence.A 0)
    change insert histories evidence aggregate (c := 0) () (Algebra.bottom evidence 0) = _ at emptyAction
    have emptyProfile : insertProfile (insert histories evidence aggregate)
        (insert_map histories evidence aggregate) (c := 0) () (Behavior.empty : Behavior evidence.A 0) =
          Behavior.empty := by
      apply Behavior.ext_mem
      intro d f y
      change y ∈ (∅ : Finset _).image _ ↔ y ∈ (∅ : Finset _)
      simp
    rw [emptyProfile] at emptyAction
    exact (congrArg (insert histories evidence aggregate (c := 0) ())
      (lateWorld.aggregate_bottom Bool 0).symm).trans emptyAction
  exact late_value_nonzero (same.trans isBottom)

/-- The order law applies to the actual future-only value, not just current generators. -/
theorem late_value_order (x : evidence.A.obj 0) :
    AlgebraOrder.Le aggregate.algebra (insert histories evidence aggregate (c := 0) () x) lateValue ↔
      AlgebraOrder.Le evidence x false := by
  simpa only [late_value_filter] using
    (insert_le_iff histories evidence aggregate (c := 0) () x lateValue)

/-- Its history projection is strictly smaller, while satisfying the all-value counit. -/
theorem late_value_projection_strict :
    insert histories evidence aggregate (c := 0) ()
        (filter histories evidence aggregate (c := 0) () lateValue) ≠ lateValue ∧
      AlgebraOrder.Le aggregate.algebra
        (insert histories evidence aggregate (c := 0) ()
          (filter histories evidence aggregate (c := 0) () lateValue)) lateValue := by
  refine ⟨?_, insert_filter_le histories evidence aggregate (c := 0) () lateValue⟩
  intro same
  exact late_value_outside_current_insertions
    (filter histories evidence aggregate (c := 0) () lateValue) same.symm

private noncomputable def otherFilter {c : World} (h : histories.obj c)
    (v : aggregate.algebra.A.obj c) : evidence.A.obj c :=
  if hc : c = 0 then by
    subst c
    exact (fold histories evidence aggregate).f.app 0 v
  else filter histories evidence aggregate h v

private theorem otherFilter_mono {c : World} (h : histories.obj c)
    {v w : aggregate.algebra.A.obj c} (below : AlgebraOrder.Le aggregate.algebra v w) :
    AlgebraOrder.Le evidence (otherFilter h v) (otherFilter h w) := by
  by_cases hc : c = 0
  · subst c
    simpa [otherFilter] using
      AlgebraOrder.hom_monotone (fold histories evidence aggregate) below
  · simpa only [otherFilter, dif_neg hc] using filter_mono histories evidence aggregate h below

private theorem otherFilter_overlap {c : World} (h k : histories.obj c) (x : evidence.A.obj c) :
    otherFilter h (insert histories evidence aggregate k x) = mergeCut evidence histories h k x := by
  by_cases hc : c = 0
  · subst c
    have same : k = h := Unit.ext k h
    subst k
    rw [otherFilter, dif_pos rfl]
    change (fold histories evidence aggregate).f.app 0 (insert histories evidence aggregate h x) = _
    rw [fold_insert, MergeCut.self]
  · rw [otherFilter, dif_neg hc]
    exact filter_unit histories evidence aggregate h k x

/-- The weaker monotone overlap interface permits a distinct family on this canonical aggregate. -/
noncomputable def alternative :
    MinervaOrder.FutureEvidence.HistoryInsertion evidence histories aggregate.algebra :=
  { ofAggregate histories evidence aggregate with
    filt := otherFilter
    filt_mono := otherFilter_mono
    filt_ins := otherFilter_overlap }

theorem monotone_filters_not_unique :
    alternative.filt (c := 0) () lateValue ≠ (ofAggregate histories evidence aggregate).filt (c := 0) () lateValue := by
  change (fold histories evidence aggregate).f.app 0 lateValue ≠ filter histories evidence aggregate (c := 0) () lateValue
  rw [late_value_fold, late_value_filter]
  intro impossible
  cases impossible

theorem alternative_not_natural :
    evidence.A.map step (alternative.filt (c := 0) () lateValue) ≠
      alternative.filt (c := 1) (histories.map step ()) (aggregate.algebra.A.map step lateValue) := by
  change evidence.A.map step ((fold histories evidence aggregate).f.app 0 lateValue) ≠
    filter histories evidence aggregate (c := 1) (histories.map step ()) (aggregate.algebra.A.map step lateValue)
  rw [← filter_map, late_value_fold, late_value_filter]
  intro impossible
  cases impossible

/-- The weaker interface's alternative filters fail the order adjunction on this value. -/
theorem alternative_not_order_adjoint :
    ¬ (AlgebraOrder.Le aggregate.algebra (insert histories evidence aggregate (c := 0) () true) lateValue ↔
      AlgebraOrder.Le evidence true (alternative.filt (c := 0) () lateValue)) := by
  intro law
  have allowed : AlgebraOrder.Le evidence true (alternative.filt (c := 0) () lateValue) := by
    change AlgebraOrder.Le evidence true ((fold histories evidence aggregate).f.app 0 lateValue)
    rw [late_value_fold]
    exact AlgebraOrder.Le.refl evidence true
  have selected := (late_value_order true).mp (law.mpr allowed)
  have impossible : (true : Bool) ≤ false := (lateWorld.aggregate_le_iff Bool _ _).mp selected
  exact (by decide : ¬ ((true : Bool) ≤ false)) impossible

universe u
variable {C : Type u} [Category.{u} C]

/-- Empty history fibres do not obstruct the canonical construction. -/
theorem empty_histories (X : Algebra C) :
    ∃ G : Algebra C, Nonempty (MinervaOrder.FutureEvidence.HistoryInsertion X
      ((Functor.const C).obj PEmpty.{u + 1}) G) :=
  exists_insertion _ X

/-- Without any histories, order reflection still controls every aggregate value. -/
theorem empty_histories_all_values (X : Algebra C)
    (G : Aggregate (pulled ((Functor.const C).obj PEmpty.{u + 1}) X))
    {c : C} (v w : G.algebra.A.obj c) : AlgebraOrder.Le G.algebra v w := by
  have below : FullMap.Le (𝟙 G.algebra) (FullMap.bottom G.algebra G.algebra) := by
    apply (OrderedAggregate.restrict_le_iff G _ _).mp
    intro d value
    exact PEmpty.elim value.1
  exact AlgebraOrder.Le.trans (below c v) (AlgebraOrder.bottom_le G.algebra w)

end Minerva.Affect.HistoryInsertion.Examples

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.proper_merger_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.proper_merger_current

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.proper_merger_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.proper_merger_future

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.proper_merger_nontrivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.proper_merger_nontrivial

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.proper_merger_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.proper_merger_order

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.late_value_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.late_value_fold

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.late_value_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.late_value_filter

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.late_value_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.late_value_nonzero

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.late_value_outside_current_insertions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.late_value_outside_current_insertions

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.late_value_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.late_value_order

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.late_value_projection_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.late_value_projection_strict

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.alternative

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.monotone_filters_not_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.monotone_filters_not_unique

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.alternative_not_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.alternative_not_natural

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.alternative_not_order_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.alternative_not_order_adjoint

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.empty_histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.empty_histories

/-- info: 'Minerva.Affect.HistoryInsertion.Examples.empty_histories_all_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.Examples.empty_histories_all_values
