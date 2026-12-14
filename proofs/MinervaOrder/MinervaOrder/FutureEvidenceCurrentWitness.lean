import MinervaOrder.FutureEvidenceFreeTransport

/-!
# Current witness existence is not a source term

A decision of current witness existence is not a natural source term with
constant Boolean codomain. A witness that is born at the last world breaks the
naturality square over the two-world chain.
-/

namespace MinervaOrder.FutureEvidence.CurrentWitness

open CategoryTheory FreeTransport

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- A natural map into a constant codomain keeps its value under every restriction. -/
theorem const_app_restrict {T : Type u} (H : diagram A ⟶ (Functor.const C).obj T) {c d : C}
    (f : c ⟶ d) (R : Behavior A c) : H.app d (R.restrict f) = H.app c R :=
  H.naturality_apply f R

/-- The decision that the current endpoint holds a witness. -/
def current (c : Fin 2) (R : Behavior chainValues c) : Bool :=
  decide (R.app (𝟙 c)).Nonempty

/-- The late witness restricted to the last world has the true singleton current. -/
theorem late_restrict_current :
    ((diagram chainValues).map (toLast 0) late).app (𝟙 1) = {true} := by
  change (if (1 : Fin 2) = 1 then ({true} : Finset Bool) else ∅) = {true}
  rw [if_pos rfl]

theorem current_late : current 0 late = false := by
  refine decide_eq_false ?_
  rw [late_current]
  exact Finset.not_nonempty_empty

theorem current_late_restrict :
    current 1 ((diagram chainValues).map (toLast 0) late) = true := by
  refine decide_eq_true ?_
  rw [late_restrict_current]
  exact Finset.singleton_nonempty _

/-- No natural constant-Boolean map over the chain decides current existence. -/
theorem current_not_natural :
    ¬ ∃ H : diagram chainValues ⟶ (Functor.const (Fin 2)).obj Bool,
        ∀ (c : Fin 2) (R : Behavior chainValues c), H.app c R = current c R := by
  rintro ⟨H, agrees⟩
  have moved : H.app 1 ((diagram chainValues).map (toLast 0) late) = H.app 0 late :=
    const_app_restrict H (toLast 0) late
  rw [agrees, agrees, current_late_restrict, current_late] at moved
  exact Bool.noConfusion moved

/-- A constant Boolean natural map reports the root value at the last world. -/
theorem natural_bool_step (H : diagram chainValues ⟶ (Functor.const (Fin 2)).obj Bool)
    (R : Behavior chainValues 0) : H.app 1 (R.restrict (toLast 0)) = H.app 0 R :=
  const_app_restrict H (toLast 0) R

end MinervaOrder.FutureEvidence.CurrentWitness

/-- info: 'MinervaOrder.FutureEvidence.CurrentWitness.const_app_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentWitness.const_app_restrict

/-- info: 'MinervaOrder.FutureEvidence.CurrentWitness.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentWitness.current

/-- info: 'MinervaOrder.FutureEvidence.CurrentWitness.late_restrict_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentWitness.late_restrict_current

/-- info: 'MinervaOrder.FutureEvidence.CurrentWitness.current_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentWitness.current_late

/-- info: 'MinervaOrder.FutureEvidence.CurrentWitness.current_late_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentWitness.current_late_restrict

/-- info: 'MinervaOrder.FutureEvidence.CurrentWitness.current_not_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentWitness.current_not_natural

/-- info: 'MinervaOrder.FutureEvidence.CurrentWitness.natural_bool_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentWitness.natural_bool_step
