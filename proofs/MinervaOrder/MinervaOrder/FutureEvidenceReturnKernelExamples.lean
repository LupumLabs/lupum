import MinervaOrder.FutureEvidenceReturnKernel
import MinervaOrder.RestrictedEvidenceExamples

/-! Finite branching is not graph annotation; future fibers may acquire witnesses. -/

namespace MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

set_option backward.isDefEq.respectTransparency false

section Branching

variable {C : Type} [Category.{0} C]

abbrev Values : C ⥤ Type := (Functor.const C).obj Bool
abbrev Choices : C ⥤ Type := (Functor.const C).obj (Fin 3)

def projection : Choices (C := C) ⟶ Values where
  app _ := ↾fun n => n.val != 0
  naturality _ _ _ := rfl

theorem finite_fibers (c : C) (a : Values.obj c) :
    Set.Finite {y : Choices.obj c | projection.app c y = a} := by
  change Set.Finite (α := Fin 3) _
  exact Set.toFinite _

noncomputable def choose : Kernel (𝟙 (Values (C := C))) projection :=
  enumerate _ _ finite_fibers

theorem choose_false (c : C) : (choose.map.app c false).app (𝟙 c) = ({0} : Finset (Fin 3)) := by
  apply Finset.ext
  intro n
  rw [choose, mem_enumerate]
  change (n.val != 0) = false ↔ n ∈ ({0} : Finset (Fin 3))
  change Fin 3 at n
  fin_cases n <;> simp [Choices]
  · change (1 : Fin 3) ≠ 0
    decide
  · change (2 : Fin 3) ≠ 0
    decide

theorem choose_true (c : C) : (choose.map.app c true).app (𝟙 c) = ({1, 2} : Finset (Fin 3)) := by
  apply Finset.ext
  intro n
  rw [choose, mem_enumerate]
  change (n.val != 0) = true ↔ n ∈ ({1, 2} : Finset (Fin 3))
  change Fin 3 at n
  fin_cases n <;> simp [Choices]
  change (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2
  decide

theorem choose_not_pure (c : C) (n : Fin 3) : choose.map.app c true ≠ Behavior.pure n := by
  intro same
  have current := congrArg (fun R : Behavior Choices c => R.app (𝟙 c)) same
  rw [choose_true, Behavior.pure_current] at current
  have one : (1 : Fin 3) = n := Finset.mem_singleton.mp (current ▸ (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))))
  have two : (2 : Fin 3) = n := Finset.mem_singleton.mp (current ▸ (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))))
  exact (by decide : (1 : Fin 3) ≠ 2) (one.trans two.symm)

theorem choose_not_ofMap (c : C) (h : Over.mk (𝟙 (Values (C := C))) ⟶ Over.mk projection) :
    choose ≠ ofMap h := by
  intro same
  exact choose_not_pure c (h.left.app c true) (congrArg (fun k : Kernel (𝟙 Values) projection => k.map.app c true) same)

def forgetChoice : Over.mk (projection (C := C)) ⟶ Over.mk (𝟙 Values) := Over.homMk projection

theorem forget_choose_not_id (c : C) :
    (ofMap forgetChoice).comp choose ≠ id (projection (C := C)) := by
  intro same
  have atOne := congrArg (fun k : Kernel projection projection => k.map.app c (1 : Fin 3)) same
  have first : (ofMap forgetChoice).map.app c (1 : Fin 3) = Behavior.pure true := rfl
  change (Safety.kleisli choose.map).app c ((ofMap forgetChoice).map.app c (1 : Fin 3)) = Behavior.pure (1 : Fin 3) at atOne
  rw [first] at atOne
  have pure := congrArg (fun k => k.app c true) (KleisliRefinement.unit_kleisli choose.map)
  change (Safety.kleisli choose.map).app c (Behavior.pure true) = choose.map.app c true at pure
  rw [pure] at atOne
  exact choose_not_pure c 1 atOne

theorem choose_signed_not_ofMap (c : C)
    (h : Over.mk (𝟙 (Values (C := C))) ⟶ Over.mk projection) :
    choose.positiveMap ≠ ReturnDisplay.positiveMap (𝟙 Values) h := by
  intro same
  apply choose_not_ofMap c h
  apply positiveMap_injective
  exact same.trans (positiveMap_ofMap h).symm

theorem forget_choose_signed_not_id (c : C) :
    (ofMap forgetChoice).positiveMap.comp choose.positiveMap ≠
      PositiveMap.id (positiveFamily (projection (C := C))) := by
  rw [← positiveMap_comp, ← positiveMap_id]
  exact fun same => forget_choose_not_id c (positiveMap_injective same)

theorem choose_projection (c : C) (a : Bool) :
    (choose.map.app c a).map projection = Behavior.pure a := by
  apply (projection_eq_pure_iff choose c a).mpr
  intro d f
  cases a with
  | false => exact ⟨(0 : Fin 3), (mem_enumerate (π := 𝟙 Values) finite_fibers false f (0 : Fin 3)).mpr rfl⟩
  | true => exact ⟨(1 : Fin 3), (mem_enumerate (π := 𝟙 Values) finite_fibers true f (1 : Fin 3)).mpr rfl⟩

end Branching

open RestrictedEvidence.Examples (World growing stable step)

def growingProjection : growing ⟶ stable where
  app _ := ↾fun _ => ()

theorem growing_fibers (c : World) (a : stable.obj c) :
    Set.Finite {y : growing.obj c | growingProjection.app c y = a} := by
  fin_cases c
  · change Set.Finite (α := Empty) _
    exact Set.toFinite _
  · change Set.Finite (α := Unit) _
    exact Set.toFinite _

noncomputable def acquire : Kernel (𝟙 stable) growingProjection :=
  enumerate _ _ growing_fibers

def point : (totalFunctor (tail stable)).Elements := ⟨0, ⟨Behavior.pure (), PUnit.unit⟩⟩
def future : (totalFunctor (tail stable)).Elements := ⟨1, (totalFunctor (tail stable)).map step point.2⟩
def later : point ⟶ future := CategoryOfElements.homMk _ _ step rfl

def seed : (totalFamily (𝟙 stable)).obj point := ⟨(), rfl⟩

theorem acquire_current_empty : (acquire.liftProfile point seed).app (𝟙 point) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b _
  exact b.val.elim

theorem acquire_future_nonempty : ((acquire.liftProfile point seed).app later).Nonempty := by
  have member : () ∈ (acquire.map.app 0 ()).app step := (mem_enumerate (π := 𝟙 stable) growing_fibers () step ()).mpr rfl
  exact ⟨acquire.witness seed later () member, (mem_liftProfile acquire seed later _).mpr member⟩

theorem acquire_signed_nonbottom :
    acquire.positiveMap.map.f.app point (Behavior.pure seed) ≠ Behavior.empty := by
  rw [positiveMap_pure]
  intro same
  have present := acquire_future_nonempty
  rw [same] at present
  exact Finset.not_nonempty_empty present

theorem acquire_projection_strict :
    ((acquire.map.app 0 ()).map growingProjection).Included (Behavior.pure ()) ∧
      (acquire.map.app 0 ()).map growingProjection ≠ Behavior.pure () := by
  refine ⟨acquire.projection_included 0 (), ?_⟩
  intro same
  obtain ⟨b, _⟩ := (projection_eq_pure_iff acquire 0 ()).mp same 0 (𝟙 0)
  exact b.elim

end MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Values

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Choices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Choices

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.finite_fibers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.finite_fibers

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_false

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_true

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_not_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_not_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_not_ofMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_not_ofMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.forgetChoice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.forgetChoice

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.forget_choose_not_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.forget_choose_not_id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_signed_not_ofMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_signed_not_ofMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.forget_choose_signed_not_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.forget_choose_signed_not_id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.growingProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.growingProjection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.growing_fibers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.growing_fibers

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.point

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.future

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.later

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.seed

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_current_empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_future_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_future_nonempty

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_signed_nonbottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_signed_nonbottom

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choose_projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_projection_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.acquire_projection_strict
