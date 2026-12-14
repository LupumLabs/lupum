import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSeparation

/-!
# Finite controls for future separation

The late gate in the two-world display allows two off-image branches to merge.
The displayed branch stays distinct from both at the late world, so the
larger chart is safe for this display. The same gate misses unsafe ambiguity
when a displayed branch merges with its competitor. At a single world, an
ordinary bind of a safe profile with a safe-valued kernel can be unsafe.
-/

namespace Minerva.Experiments.FutureEvidence.GateSeparation.Examples

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.RestrictedEvidence.Examples (World stable step selectFalse)
open DiscardChart

inductive Early where
  | shown
  | left
  | right

private def collapse : Early → Bool
  | .shown => true
  | .left | .right => false

def values : World ⥤ Type := ComposableArrows.mk₁ (↾collapse)

def display : stable ⟶ values :=
  ComposableArrows.homMk₁ (↾fun _ : Unit ↦ Early.shown) (↾fun _ : Unit ↦ true) rfl

def lateGate : Set World := { w | w = 1 }

theorem lateGate_upward {c d : World} (f : c ⟶ d) (hc : c ∈ lateGate) : d ∈ lateGate := by
  change c = 1 at hc
  subst c
  exact le_antisymm (Fin.le_last d) (leOfHom f)

private theorem world_cases (w : World) : w = 0 ∨ w = 1 := by
  fin_cases w <;> decide

theorem lateGate_separates : Separates lateGate display := by
  intro c x d f a different
  rcases world_cases d with rfl | rfl
  · have hc : c = 0 := le_antisymm (leOfHom f) (Fin.zero_le c)
    subst c
    have hf : f = 𝟙 0 := Subsingleton.elim _ _
    rw [hf, Functor.map_id_apply] at different
    refine ⟨1, step, rfl, ?_⟩
    rw [hf, Category.id_comp]
    change collapse a ≠ true
    cases a with
    | shown => exact (different rfl).elim
    | left => decide
    | right => decide
  · refine ⟨1, 𝟙 1, rfl, ?_⟩
    simpa only [Functor.map_id_apply, Category.comp_id] using different

theorem lateGate_safe {c : World} {R : Behavior values c} (hR : GateThin lateGate R) :
    Safe display R :=
  safe_of_separates lateGate_separates hR

/-- The early off-image branches collapse to the same late value. -/
noncomputable def offImageMerge : Behavior values 0 :=
  (Behavior.pure Early.left).union (Behavior.pure Early.right)

theorem offImageMerge_step :
    offImageMerge.restrict step = Behavior.pure (B := values) (c := 1) false := by
  rw [offImageMerge, Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure]
  change (Behavior.pure (B := values) (c := 1) false).union (Behavior.pure false) = _
  exact Behavior.union_self _

private theorem lateGate_thin_of_step {A : World ⥤ Type} (R : Behavior A 0)
    (h : Thin (R.restrict step)) : GateThin lateGate R := by
  intro d f hd
  change d = 1 at hd
  subst d
  rw [show f = step from Subsingleton.elim _ _, ← restrict_current]
  exact h 1 (𝟙 1)

theorem offImageMerge_lateGate : GateThin lateGate offImageMerge := by
  apply lateGate_thin_of_step
  rw [offImageMerge_step]
  exact thin_pure _

theorem offImageMerge_not_visibleThin : ¬ GateThin (visibility stable) offImageMerge := by
  intro thin
  have left : Early.left ∈ offImageMerge.app (𝟙 0) :=
    (CurrentGenerated.mem_union_iff _ _ _ _).mpr
      (Or.inl ((Behavior.pure_app_mem _ _ _).mpr (values.map_id_apply 0 _).symm))
  have right : Early.right ∈ offImageMerge.app (𝟙 0) :=
    (CurrentGenerated.mem_union_iff _ _ _ _).mpr
      (Or.inr ((Behavior.pure_app_mem _ _ _).mpr (values.map_id_apply 0 _).symm))
  have impossible := Finset.card_le_one.mp (thin 0 (𝟙 0) ⟨()⟩) _ left _ right
  cases impossible

/-- All visible-thin profiles are late-gate-thin, and the merge admits a strict enlargement. -/
theorem lateGate_strictly_enlarges_visibility :
    (∀ (c : World) (R : Behavior values c), GateThin (visibility stable) R → GateThin lateGate R) ∧
    (∃ R : Behavior values 0, GateThin lateGate R ∧ ¬ GateThin (visibility stable) R) :=
  ⟨fun _ _ hR => hR.mono (fun _ _ => ⟨()⟩),
    ⟨offImageMerge, offImageMerge_lateGate, offImageMerge_not_visibleThin⟩⟩

/-- A gate after the merge misses ambiguity at an already displayed value. -/
theorem lateGate_misses_displayed_merge :
    GateThin lateGate merge ∧ ¬ Safe selectFalse merge ∧ ¬ Separates lateGate selectFalse := by
  have hThin : GateThin lateGate merge := by
    apply lateGate_thin_of_step
    rw [merge_step]
    exact thin_pure _
  have notSafe : ¬ Safe selectFalse merge := by
    intro hSafe
    have displayed : selectFalse.app 0 () ∈ merge.app (𝟙 0) :=
      (CurrentGenerated.mem_union_iff _ _ _ _).mpr
        (Or.inl ((Behavior.pure_app_mem _ _ _).mpr (by rfl)))
    apply merge_not_thin
    rw [hSafe.eq_pure () displayed]
    exact thin_pure _
  exact ⟨hThin, notSafe, fun hsep => notSafe (safe_of_separates hsep hThin)⟩

abbrev OneWorld := Discrete PUnit.{1}

def terminal : OneWorld := ⟨PUnit.unit⟩

def terminalValues : OneWorld ⥤ Type := (Functor.const OneWorld).obj Early

def terminalDisplay : (Functor.const OneWorld).obj Unit ⟶ terminalValues :=
  (Functor.const OneWorld).map (↾fun _ : Unit ↦ Early.shown)

noncomputable def terminalProducer : Behavior terminalValues terminal :=
  (Behavior.pure Early.left).union (Behavior.pure Early.right)

private def choose : Early → Early
  | .shown | .left => .shown
  | .right => .left

def terminalKernel : terminalValues ⟶ diagram terminalValues :=
  (Functor.const OneWorld).map (↾choose) ≫ MinervaOrder.FutureEvidence.unit terminalValues

/-- The safe off-image pair binds to a displayed value and a distinct competitor,
even though each kernel value is itself a safe return. -/
theorem safety_not_bind_closed :
    Safe terminalDisplay terminalProducer ∧
    (∀ (c : OneWorld) (a : terminalValues.obj c), Safe terminalDisplay (terminalKernel.app c a)) ∧
    ¬ Safe terminalDisplay ((Safety.kleisli terminalKernel).app terminal terminalProducer) := by
  refine ⟨?_, fun c a => safe_pure terminalDisplay (choose a), ?_⟩
  · intro d f x hx
    obtain member | member :=
      (CurrentGenerated.mem_union_iff _ _ f (terminalDisplay.app d x)).mp hx
    · have bad : Early.shown = Early.left := (Behavior.pure_app_mem _ f _).mp member
      cases bad
    · have bad : Early.shown = Early.right := (Behavior.pure_app_mem _ f _).mp member
      cases bad
  · classical
    intro safe
    have left : Early.left ∈ terminalProducer.app (𝟙 terminal) :=
      (CurrentGenerated.mem_union_iff _ _ _ _).mpr
        (Or.inl ((Behavior.pure_app_mem _ _ _).mpr rfl))
    have right : Early.right ∈ terminalProducer.app (𝟙 terminal) :=
      (CurrentGenerated.mem_union_iff _ _ _ _).mpr
        (Or.inr ((Behavior.pure_app_mem _ _ _).mpr rfl))
    have mem (a b : terminalValues.obj terminal)
        (ha : a ∈ terminalProducer.app (𝟙 terminal))
        (hb : b ∈ (terminalKernel.app terminal a).app (𝟙 terminal)) :
        b ∈ ((Safety.kleisli terminalKernel).app terminal terminalProducer).app (𝟙 terminal) := by
      rw [Safety.kleisli_component]
      exact Finset.mem_biUnion.mpr ⟨a, ha, hb⟩
    have shown := mem Early.left Early.shown left ((Behavior.pure_app_mem _ _ _).mpr rfl)
    have hidden := mem Early.right Early.left right ((Behavior.pure_app_mem _ _ _).mpr rfl)
    rw [safe.eq_pure () shown, Behavior.pure_current] at hidden
    have bad : Early.left = Early.shown := Finset.mem_singleton.mp hidden
    cases bad

end Minerva.Experiments.FutureEvidence.GateSeparation.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.Examples.lateGate_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.Examples.lateGate_separates

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.Examples.lateGate_strictly_enlarges_visibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.Examples.lateGate_strictly_enlarges_visibility

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.Examples.lateGate_misses_displayed_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.Examples.lateGate_misses_displayed_merge

/-- info: 'Minerva.Experiments.FutureEvidence.GateSeparation.Examples.safety_not_bind_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSeparation.Examples.safety_not_bind_closed
