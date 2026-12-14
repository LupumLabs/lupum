import MinervaOrder.FutureEvidenceReturnBaseChangeCoherence
import MinervaOrder.FutureEvidenceReturnKernelExamples
import Mathlib.Data.Fintype.Sigma

/-!
# Substitution retains the selected witness

The second stage permits a different payload type for each selected witness,
including distinct witnesses over the same Boolean. The result keeps both.
-/

namespace MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

set_option backward.isDefEq.respectTransparency false

section Branching

variable {C : Type} [Category.{0} C]

abbrev Payload := Σ y : Fin 3, Fin (y.val + 1)
abbrev Payloads : C ⥤ Type := (Functor.const C).obj Payload

def payloadProjection : Payloads (C := C) ⟶ Choices where
  app _ := ↾fun p => p.1
  naturality _ _ _ := rfl

theorem finite_payloads (c : C) (y : Choices.obj c) :
    Set.Finite {p : Payloads.obj c | payloadProjection.app c p = y} := by
  change Set.Finite (α := Payload) _
  exact Set.toFinite _

noncomputable def choosePayload : Kernel (𝟙 (Choices (C := C))) payloadProjection :=
  enumerate _ _ finite_payloads

noncomputable def branchPayload : Kernel (𝟙 (Values (C := C))) (payloadProjection ≫ projection) :=
  choose.comp (choosePayload.postcomposeBase projection)

theorem mem_branchPayload {c d : C} (a : Bool) (f : c ⟶ d) (p : Payload) :
    p ∈ (branchPayload.map.app c a).app f ↔ (p.1.val != 0) = a := by
  rw [branchPayload, mem_comp]
  change (∃ y ∈ (choose.map.app c a).app f,
    p ∈ (choosePayload.map.app d y).app (𝟙 d)) ↔ _
  have first (y : Choices.obj d) : y ∈ (choose.map.app c a).app f ↔ (y.val != 0) = a :=
    mem_enumerate (π := 𝟙 Values) finite_fibers a f y
  have second (y : Choices.obj d) : p ∈ (choosePayload.map.app d y).app (𝟙 d) ↔ p.1 = y :=
    mem_enumerate (π := 𝟙 Choices) finite_payloads y (𝟙 d) p
  simp only [first, second]
  constructor
  · rintro ⟨y, ha, rfl⟩
    exact ha
  · intro ha
    exact ⟨p.1, ha, rfl⟩

theorem branchPayload_false {c d : C} (f : c ⟶ d) :
    (branchPayload.map.app c false).app f = {⟨0, 0⟩} := by
  apply Finset.ext
  intro p
  rw [mem_branchPayload]
  exact (by decide : ∀ p : Payload, (p.1.val != 0) = false ↔ p ∈ ({⟨0, 0⟩} : Finset Payload)) p

theorem branchPayload_true {c d : C} (f : c ⟶ d) :
    (branchPayload.map.app c true).app f =
      ({⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩} : Finset Payload) := by
  apply Finset.ext
  intro p
  rw [mem_branchPayload]
  exact (by decide : ∀ p : Payload, (p.1.val != 0) = true ↔
    p ∈ ({⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩} : Finset Payload)) p

theorem payload_depends_on_witness (c : C) :
    projection.app c (1 : Fin 3) = projection.app c (2 : Fin 3) ∧
      Fintype.card (Fin ((1 : Fin 3).val + 1)) ≠ Fintype.card (Fin ((2 : Fin 3).val + 1)) := by
  exact ⟨rfl, by decide⟩

def substitutedInput (c : C) (n : Fin 3) :
    (BaseChange.obj (projection (C := C)) (𝟙 Values)).obj c :=
  ⟨(n, projection.app c n), rfl⟩

noncomputable def substitutedBranch :
    Kernel (BaseChange.projection (projection (C := C)) (𝟙 Values))
      (BaseChange.projection projection (payloadProjection ≫ projection)) :=
  branchPayload.baseChange projection

/-- The original substituted input and the actual selected witness remain distinct fields. -/
theorem mem_substitutedBranch {c d : C} (n : Fin 3) (f : c ⟶ d)
    (p : (BaseChange.obj (projection (C := C)) (payloadProjection ≫ projection)).obj d) :
    p ∈ (substitutedBranch.map.app c (substitutedInput c n)).app f ↔
      p.val.1 = n ∧ (p.val.2.1.val != 0) = (n.val != 0) := by
  rw [substitutedBranch, mem_baseChange, mem_branchPayload]
  rfl

theorem substitutedBranch_comp :
    substitutedBranch (C := C) =
      (choose.baseChange projection).comp
        ((choosePayload.postcomposeBase projection).baseChange projection) :=
  baseChange_comp projection choose (choosePayload.postcomposeBase projection)

theorem substituted_input_not_selected (c : C) :
    (⟨((1 : Fin 3), (⟨2, 2⟩ : Payload)), rfl⟩ :
      (BaseChange.obj (projection (C := C)) (payloadProjection ≫ projection)).obj c) ∈
      (substitutedBranch.map.app c (substitutedInput c 1)).app (𝟙 c) :=
  (mem_substitutedBranch 1 (𝟙 c) _).mpr ⟨rfl, rfl⟩

end Branching

section Collapse

variable {C : Type} [Category.{0} C]

abbrev One : C ⥤ Type := (Functor.const C).obj Unit

def collapse : Values (C := C) ⟶ One where
  app _ := ↾fun _ => ()

noncomputable def two (c : C) : Behavior Values c :=
  (Behavior.pure false).union (Behavior.pure true)

theorem collapse_two (c : C) : (two c).map collapse = Behavior.pure () := by
  rw [two, Behavior.map_union, Behavior.map_pure, Behavior.map_pure]
  exact Behavior.union_self _

theorem two_not_pure (c : C) (a : Bool) : two c ≠ Behavior.pure a := by
  classical
  intro same
  have current := congrArg (fun R : Behavior Values c => R.app (𝟙 c)) same
  change (Behavior.pure (B := Values) false).app (𝟙 c) ∪
    (Behavior.pure (B := Values) true).app (𝟙 c) = (Behavior.pure (B := Values) a).app (𝟙 c) at current
  rw [Behavior.pure_current, Behavior.pure_current, Behavior.pure_current] at current
  have cards := congrArg Finset.card current
  simp at cards

/-- Direct image can erase branching, so pure-profile fibres need not pull back isomorphically. -/
theorem pure_profile_comparison_obstruction (c : C) :
    IsEmpty ((family (𝟙 (Values (C := C)))).obj ⟨c, two c⟩) ∧
      Nonempty ((family (𝟙 (One (C := C)))).obj ⟨c, (two c).map collapse⟩) :=
  ⟨⟨fun x => two_not_pure c x.val x.property⟩, ⟨⟨(), collapse_two c⟩⟩⟩

end Collapse

open RestrictedEvidence.Examples (World growing stable step)

def delayedInput : (BaseChange.obj (𝟙 stable) (𝟙 stable)).obj 0 := ⟨((), ()), rfl⟩

theorem substituted_acquire_current_empty :
    ((acquire.baseChange (𝟙 stable)).map.app 0 delayedInput).app (𝟙 0) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y _
  exact y.val.2.elim

theorem substituted_acquire_future :
    (⟨((), ()), rfl⟩ : (BaseChange.obj (𝟙 stable) growingProjection).obj 1) ∈
      ((acquire.baseChange (𝟙 stable)).map.app 0 delayedInput).app step := by
  apply (mem_baseChange (𝟙 stable) acquire delayedInput step _).mpr
  exact ⟨rfl, (mem_enumerate (π := 𝟙 stable) growing_fibers () step ()).mpr rfl⟩

end MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Payload' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Payload

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Payloads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.Payloads

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.payloadProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.payloadProjection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.finite_payloads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.finite_payloads

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choosePayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.choosePayload

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.branchPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.branchPayload

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.mem_branchPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.mem_branchPayload

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.branchPayload_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.branchPayload_false

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.branchPayload_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.branchPayload_true

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.payload_depends_on_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.payload_depends_on_witness

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substitutedInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substitutedInput

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substitutedBranch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substitutedBranch

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.mem_substitutedBranch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.mem_substitutedBranch

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substitutedBranch_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substitutedBranch_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substituted_input_not_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substituted_input_not_selected

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.One' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.One

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.collapse

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.two

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.collapse_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.collapse_two

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.two_not_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.two_not_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.pure_profile_comparison_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.pure_profile_comparison_obstruction

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.delayedInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.delayedInput

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substituted_acquire_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substituted_acquire_current_empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substituted_acquire_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.substituted_acquire_future
