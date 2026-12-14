import DependentPayload.ContinuationFormation
import Minerva.Affect.Formation
import Minerva.Affect.StableAppend.Substitution

/-!
Stable value formation over an actual generated continuation return.
The constant parent is a retained logical snapshot, not a live native state.
Raw records acquire admission evidence from the generated return equation.
The exact generated run is outer-normal; refusals have no formed child.
-/

namespace Minerva.Verification.DependentPayload.StableFormation

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation

open Minerva.Affect

universe u

/-- Keep the complete generated selection and its numeric lookup occurrence. -/
structure Parent where
  selection : dependent_payload.continuation.Selection
  index : Usize

def parentOf (index : Usize) (result : Completion) : Parent :=
  ⟨⟨result.collected, result.selected⟩, index⟩

def ParentChecked (input : Input) (parent : Parent) : Prop :=
  _root_.DependentPayload.Collection.Checked input parent.selection.collected ∧
    parent.selection.collected.values.val[parent.index.val]? = some parent.selection.selected

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

def parentDiagram (C : Type u) [Category.{u} C] : C ⥤ Type u :=
  (Functor.const C).obj (ULift.{u} Parent)

def payloadDiagram (C : Type u) [Category.{u} C] : C ⥤ Type u :=
  (Functor.const C).obj (ULift.{u} Payload)

def parentTail : Formation.Tail A := .constant (parentDiagram C)

def selectedMap : parentDiagram C ⟶ payloadDiagram C :=
  (Functor.const C).map (↾fun parent => ⟨parent.down.selection.selected⟩)

def selectedDescriptor :
    Formation.Substitution (parentTail (A := A)) (.constant (payloadDiagram C)) :=
  .constant selectedMap

def Child (payload : ULift.{u} Payload) : Type u :=
  ULift.{u} (Fin ((_root_.DependentPayload.Collection.decode payload.down).1.val + 2))

def valueCode : Formation.Value (parentTail (A := A)) :=
  .stable selectedDescriptor Child

def jointFamily := StableAppend.negativeFamily (selectedDescriptor (A := A)).interpret Child

def point (world : C) (profile : Behavior A world) (parent : Parent) :
    (totalFunctor (parentTail (A := A)).context).Elements :=
  ⟨world, ⟨profile, ⟨parent⟩⟩⟩

theorem descriptor_read (world : C) (profile : Behavior A world) (parent : Parent) :
    StableAppend.read (selectedDescriptor (A := A)).interpret ⟨world, profile⟩ ⟨parent⟩ =
      (⟨parent.selection.selected⟩ : ULift.{u} Payload) := rfl

theorem value_fibre (world : C) (profile : Behavior A world) (parent : Parent) :
    (valueCode (A := A)).interpret.obj (point world profile parent) =
      ULift.{u} (Fin ((_root_.DependentPayload.Collection.decode parent.selection.selected).1.val + 2)) := rfl

/-- The child is transported from the returned advanced value by the existing check. -/
def jointOf {input : Input} {index : Usize} {result : Completion}
    (checked : _root_.DependentPayload.Continuation.Checked input index result)
    (world : C) (profile : Behavior A world) :
    (negativeComprehension (valueCode (A := A)).interpret).obj ⟨world, profile⟩ :=
  ⟨⟨parentOf index result⟩, ⟨checked.value⟩⟩

def formedJoint {input : Input} {capacity index remaining after : Usize} {result : Completion}
    (returned : run input capacity index remaining = ok (.Ok result, after))
    (world : C) (profile : Behavior A world) :
    (negativeComprehension (valueCode (A := A)).interpret).obj ⟨world, profile⟩ :=
  jointOf (_root_.DependentPayload.Continuation.formed returned) world profile

theorem formedJoint_retained {input : Input} {capacity index remaining after : Usize}
    {result : Completion}
    (returned : run input capacity index remaining = ok (.Ok result, after))
    (world : C) (profile : Behavior A world) :
    (jointFamily (A := A)).projection.map.app ⟨world, profile⟩
        (formedJoint returned world profile) = (⟨parentOf index result⟩ : ULift.{u} Parent) ∧
      StableAppend.read (StableAppend.jointPacketDescriptor
        (selectedDescriptor (A := A)).interpret Child) ⟨world, profile⟩
        (formedJoint returned world profile) =
          ⟨⟨result.selected⟩, ⟨(_root_.DependentPayload.Continuation.formed returned).value⟩⟩ :=
  ⟨rfl, rfl⟩

private theorem transported_val {first second : Fin 3} (same : first = second)
    (value : Fin (first.val + 2)) : (same ▸ value).val = value.val := by
  cases same
  rfl

private theorem checked_value_actual {input : Input} {index : Usize} {result : Completion}
    (checked : _root_.DependentPayload.Continuation.Checked input index result) :
    checked.value.val = (_root_.DependentPayload.Continuation.decode result.advanced).2.val := by
  unfold _root_.DependentPayload.Continuation.Checked.value
  exact transported_val _ _

theorem run_formed {input : Input} {capacity index remaining after : Usize} {result : Completion}
    (returned : run input capacity index remaining = ok (.Ok result, after))
    (world : C) (profile : Behavior A world) :
    ParentChecked input (formedJoint returned world profile).1.down ∧
      (formedJoint returned world profile).1.down.selection =
        ⟨result.collected, result.selected⟩ ∧
      (formedJoint returned world profile).1.down.index = index ∧
      (formedJoint returned world profile).2.down.val =
        (_root_.DependentPayload.Continuation.decode result.advanced).2.val ∧
      (formedJoint returned world profile).2.down.val =
        (_root_.DependentPayload.Collection.decode result.selected).2.val + 1 ∧
      (_root_.DependentPayload.Collection.required input).val < remaining.val ∧
      after.val = remaining.val - (_root_.DependentPayload.Collection.required input).val - 1 := by
  have checked := _root_.DependentPayload.Continuation.formed returned
  have actual := checked_value_actual checked
  have next := congrArg (fun payload => payload.2.val) checked.2.2
  have work := _root_.DependentPayload.Continuation.success_work returned
  exact ⟨⟨checked.1, checked.2.1⟩, rfl, rfl, actual, actual.trans next, work⟩

/-- Logical formation observes only a generated normal success. -/
def formedOutcome {input : Input} {capacity index remaining after : Usize}
    {result : core.result.Result Completion dependent_payload.continuation.Error}
    (returned : run input capacity index remaining = ok (result, after))
    (world : C) (profile : Behavior A world) :
    Option ((negativeComprehension (valueCode (A := A)).interpret).obj ⟨world, profile⟩) := by
  cases result with
  | Err _ => exact none
  | Ok _ => exact some (formedJoint returned world profile)

theorem formedOutcome_success {input : Input} {capacity index remaining after : Usize}
    {result : Completion}
    (returned : run input capacity index remaining = ok (.Ok result, after))
    (world : C) (profile : Behavior A world) :
    formedOutcome returned world profile = some (formedJoint returned world profile) := rfl

theorem formedOutcome_refusal {input : Input} {capacity index remaining after : Usize}
    {error : dependent_payload.continuation.Error}
    (returned : run input capacity index remaining = ok (.Err error, after))
    (world : C) (profile : Behavior A world) :
    formedOutcome returned world profile = none := rfl

/-- Refusals retain the actual completed stages and their allowance. -/
def RefusalPrefix (input : Input) (capacity index remaining after : Usize) :
    dependent_payload.continuation.Error → Prop
  | .Collection reason =>
    dependent_payload.collection.collect input capacity remaining = ok (.Err reason, after) ∧
      after = remaining
  | .Selection collected actual =>
    dependent_payload.collection.collect input capacity remaining = ok (.Ok collected, after) ∧
      _root_.DependentPayload.Collection.Checked input collected ∧ actual = index ∧
      collected.values.val[index.val]? = none ∧
      after.val = remaining.val - (_root_.DependentPayload.Collection.required input).val
  | .Tail collected selected =>
    ∃ middle, dependent_payload.collection.collect input capacity remaining = ok (.Ok collected, middle) ∧
      ParentChecked input ⟨⟨collected, selected⟩, index⟩ ∧
      advance selected middle = ok (.Err (), after) ∧ middle = 0#usize ∧ after = middle ∧
      middle.val = remaining.val - (_root_.DependentPayload.Collection.required input).val

theorem run_refusal {input : Input} {capacity index remaining after : Usize}
    {error : dependent_payload.continuation.Error}
    (returned : run input capacity index remaining = ok (.Err error, after)) :
    RefusalPrefix input capacity index remaining after error := by
  rw [_root_.DependentPayload.Continuation.run_exact] at returned
  cases first : _root_.DependentPayload.Collection.model input capacity remaining with
  | mk collected middle =>
    simp only [_root_.DependentPayload.Continuation.model, first] at returned
    cases collected with
    | Err reason =>
      have stage := (_root_.DependentPayload.Collection.collect_exact input capacity remaining).trans (congrArg ok first)
      have evidence : RefusalPrefix input capacity index remaining middle (.Collection reason) :=
        ⟨stage, ((_root_.DependentPayload.Collection.collect_refusal input capacity remaining middle reason).mp stage).1⟩
      cases returned
      exact evidence
    | Ok collected =>
      have stage := (_root_.DependentPayload.Collection.collect_exact input capacity remaining).trans (congrArg ok first)
      have checked := _root_.DependentPayload.Collection.formed stage
      have cost := ((_root_.DependentPayload.Collection.collect_success input capacity remaining middle collected).mp stage).2.2.2
      cases selected : collected.values.val[index.val]? with
      | none =>
        simp only [selected] at returned
        cases returned
        exact ⟨stage, checked, rfl, selected, cost⟩
      | some payload =>
        simp only [selected] at returned
        by_cases zero : middle.val = 0
        · simp only [_root_.DependentPayload.Continuation.advanceModel, zero, ↓reduceIte] at returned
          have last : advance payload middle = ok (.Err (), middle) := by
            rw [_root_.DependentPayload.Continuation.advance_exact]
            simp [_root_.DependentPayload.Continuation.advanceModel, zero]
          have evidence : RefusalPrefix input capacity index remaining middle (.Tail collected payload) :=
            ⟨middle, stage, ⟨checked, selected⟩, last, UScalar.eq_of_val_eq zero, rfl, cost⟩
          cases returned
          exact evidence
        · simp only [_root_.DependentPayload.Continuation.advanceModel, zero, ↓reduceIte] at returned
          cases returned

variable {source : Formation.Tail A}

def pulledValueCode (h : Formation.Substitution source (parentTail (A := A))) :
    Formation.Value source :=
  .stable (h.comp selectedDescriptor) Child

theorem value_substitution (h : Formation.Substitution source (parentTail (A := A))) :
    (pulledValueCode h).interpret =
      reindex (totalNatTrans h.interpret.map) (valueCode (A := A)).interpret := rfl

/-- Logical substitution uses the exact reindexed algebra, without assuming ParentChecked preservation. -/
noncomputable def codeFreeComparison
    (h : Formation.Substitution source (parentTail (A := A))) :
    monad.free.obj (pulledValueCode h).interpret ≅
      (Algebra.reindex (totalNatTrans h.interpret.map)).obj
        (monad.free.obj (valueCode (A := A)).interpret) :=
  StableAppend.freeComparison h.interpret selectedDescriptor.interpret Child

theorem code_free_forward (h : Formation.Substitution source (parentTail (A := A)))
    (x : (totalFunctor source.context).Elements)
    (behavior : Behavior (pulledValueCode h).interpret x) :
    (codeFreeComparison h).hom.f.app x behavior =
      (behavior.map (eqToHom (value_substitution h))).extendContext (totalNatTrans h.interpret.map) :=
  StableAppend.freeComparison_forward h.interpret selectedDescriptor.interpret Child x behavior

theorem code_free_backward (h : Formation.Substitution source (parentTail (A := A)))
    (x : (totalFunctor source.context).Elements)
    (behavior : Behavior (valueCode (A := A)).interpret
      ((CategoryOfElements.map (totalNatTrans h.interpret.map)).obj x)) :
    (codeFreeComparison h).inv.f.app x behavior =
      (behavior.precompose (CategoryOfElements.map (totalNatTrans h.interpret.map))).map
        (eqToHom (value_substitution h).symm) :=
  StableAppend.freeComparison_backward h.interpret selectedDescriptor.interpret Child x behavior

theorem code_free_pure (h : Formation.Substitution source (parentTail (A := A)))
    (x : (totalFunctor source.context).Elements)
    (child : (pulledValueCode h).interpret.obj x) :
    (codeFreeComparison h).hom.f.app x (Behavior.pure child) =
      Behavior.pure (B := (valueCode (A := A)).interpret)
        ((eqToHom (value_substitution h)).app x child) :=
  StableAppend.freeComparison_pure h.interpret selectedDescriptor.interpret Child x child

theorem code_free_action (h : Formation.Substitution source (parentTail (A := A)))
    (x : (totalFunctor source.context).Elements)
    (behavior : Behavior (monad.free.obj (pulledValueCode h).interpret).A x) :
    (codeFreeComparison h).hom.f.app x behavior.join =
      ((Algebra.reindex (totalNatTrans h.interpret.map)).obj
        (monad.free.obj (valueCode (A := A)).interpret)).a.app x
          (behavior.map (codeFreeComparison h).hom.f) :=
  StableAppend.freeComparison_action h.interpret selectedDescriptor.interpret Child x behavior

theorem code_free_inverse_action (h : Formation.Substitution source (parentTail (A := A)))
    (x : (totalFunctor source.context).Elements)
    (behavior : Behavior ((Algebra.reindex (totalNatTrans h.interpret.map)).obj
      (monad.free.obj (valueCode (A := A)).interpret)).A x) :
    (codeFreeComparison h).inv.f.app x
        (((Algebra.reindex (totalNatTrans h.interpret.map)).obj
          (monad.free.obj (valueCode (A := A)).interpret)).a.app x behavior) =
      (behavior.map (codeFreeComparison h).inv.f).join :=
  StableAppend.freeComparison_inverse_action h.interpret selectedDescriptor.interpret Child x behavior

noncomputable def codeFreePositive
    (h : Formation.Substitution source (parentTail (A := A))) :
    PositiveMap (StableAppend.freeFamily (h.comp selectedDescriptor).interpret Child)
      (h.interpret.positiveFamily (StableAppend.freeFamily selectedDescriptor.interpret Child)) :=
  StableAppend.freeComparisonPositive h.interpret selectedDescriptor.interpret Child

noncomputable def codeFreeInversePositive
    (h : Formation.Substitution source (parentTail (A := A))) :
    PositiveMap (h.interpret.positiveFamily (StableAppend.freeFamily selectedDescriptor.interpret Child))
      (StableAppend.freeFamily (h.comp selectedDescriptor).interpret Child) :=
  StableAppend.freeComparisonInversePositive h.interpret selectedDescriptor.interpret Child

end Minerva.Verification.DependentPayload.StableFormation

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.descriptor_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.descriptor_read

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.value_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.value_fibre

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.formedJoint_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.formedJoint_retained

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.run_formed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.run_formed

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.formedOutcome_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.formedOutcome_success

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.formedOutcome_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.formedOutcome_refusal

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.run_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.run_refusal

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.value_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.value_substitution

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.code_free_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.code_free_forward

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.code_free_backward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.code_free_backward

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.code_free_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.code_free_pure

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.code_free_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.code_free_action

/-- info: 'Minerva.Verification.DependentPayload.StableFormation.code_free_inverse_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.StableFormation.code_free_inverse_action
