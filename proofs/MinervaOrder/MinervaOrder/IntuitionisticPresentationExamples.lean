import MinervaOrder.IntuitionisticPresentation

/-! Finite regressions for cone scope, disabled slots, duplicates, and cycles. -/

namespace MinervaOrder.Intuitionistic.Finite.PresentationExamples

private def denseRows {n : ℕ} (F : Frame n) (closed : Fin n → Bool) (w : Fin n) : Row n :=
  let targets := ((List.finRange n).filter (F.access w)).map some
  ⟨none :: targets ++ targets, closed w⟩

private theorem dense_step {n : ℕ} (F : Frame n) (closed : Fin n → Bool) (w v : Fin n) :
    (rowSystem (denseRows F closed)).step w () v ↔ F.access w v = true := by
  simp [rowSystem, denseRows]

private def dense {n : ℕ} (F : Frame n) (closed : Fin n → Bool) : Presentation F where
  rows := denseRows F closed
  access_iff_reach w v := by
    constructor
    · intro access
      exact Relation.ReflTransGen.single ⟨(), (dense_step F closed w v).mpr access⟩
    · intro reachable
      induction reachable with
      | refl => exact F.refl w
      | tail _ move ih =>
        obtain ⟨label, step⟩ := move
        cases label
        exact F.trans ih ((dense_step F closed _ _).mp step)

private def chain : Frame 2 where
  access w v := decide (w ≤ v)
  refl _ := by simp
  trans h₁ h₂ := by simpa using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)

private def delayed : Model chain Unit where
  value _ w := decide (w = 1)
  persistent _ {w v} accessible value := by
    have hw := of_decide_eq_true value
    have hv : w ≤ v := of_decide_eq_true accessible
    have : v = 1 := by omega
    simp [this]

private def pending : Presentation chain := dense chain (fun w => decide (w = 0))

theorem closed_root_pending_future :
    (pending.rows 0).closed = true ∧ pending.closedCone 0 = false := by decide

theorem disabled_and_duplicate_slots :
    (pending.rows 0).slots = [none, some 0, some 1, some 0, some 1] := by decide

theorem positive_nonforcing_in_every_completion (C : Completion (pending.exploration delayed)) :
    ¬C.Forces 0 (.atom ()) := by
  rw [← pending.positive_evaluate_iff delayed C 0 (.atom ())]
  decide

theorem delayed_truth_classification :
    delayed.evaluate (.atom ()) 0 = false ∧ delayed.evaluate (Formula.atom ()).neg 0 = false ∧
      delayed.evaluate (.atom ()) 1 = true := by decide

theorem closed_chain_preserves_nested_implication
    (C : Completion ((dense chain (fun _ => true)).exploration delayed)) (φ ψ : Formula Unit) :
    delayed.evaluate (.imp φ (.imp ψ φ)) 0 = true ↔ C.Forces 0 (.imp φ (.imp ψ φ)) :=
  (dense chain (fun _ => true)).completion_evaluate_iff delayed C (by decide) _

private def discrete : Frame 2 where
  access w v := decide (w = v)
  refl _ := by simp
  trans h₁ h₂ := by simpa using (of_decide_eq_true h₁).trans (of_decide_eq_true h₂)

theorem unrelated_pending_row_does_not_block :
    (dense discrete (fun w => decide (w = 0))).closedCone 0 = true ∧
      (dense discrete (fun w => decide (w = 0))).closedCone 1 = false := by decide

private def cycle : Frame 2 where
  access _ _ := true
  refl _ := rfl
  trans _ _ := rfl

theorem closed_cycle_keeps_worlds_distinct :
    (0 : Fin 2) ≠ 1 ∧ (dense cycle (fun _ => true)).closedCone 0 = true ∧
      (dense cycle (fun _ => true)).closedCone 1 = true := by decide

theorem unrelated_accessibility_is_rejected :
    ¬∃ P : Presentation discrete, P.rows = pending.rows := by
  rintro ⟨P, rows⟩
  have edge : P.system.step 0 () 1 := by
    change some (1 : Fin 2) ∈ (P.rows 0).slots
    rw [rows]
    decide
  have access := (P.access_iff_reach 0 1).mpr (Relation.ReflTransGen.single ⟨(), edge⟩)
  contradiction

private def sparseFrame : Frame 3 where
  access w v := decide (w ≤ v)
  refl _ := by simp
  trans h₁ h₂ := by simpa using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)

private def sparseRows (w : Fin 3) : Row 3 :=
  ⟨if w = 0 then [some 1] else if w = 1 then [some 2] else [], true⟩

private def sparse : Presentation sparseFrame where
  rows := sparseRows
  access_iff_reach w v := by
    constructor
    · intro access
      fin_cases w <;> fin_cases v <;> simp [sparseFrame] at access
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨(), by simp [rowSystem, sparseRows]⟩
      · exact (show (rowSystem sparseRows).Reach 0 1 from
          Relation.ReflTransGen.single ⟨(), by simp [rowSystem, sparseRows]⟩).trans
            (Relation.ReflTransGen.single ⟨(), by simp [rowSystem, sparseRows]⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨(), by simp [rowSystem, sparseRows]⟩
      · exact Relation.ReflTransGen.refl
    · intro reachable
      have ordered : ∀ x y, (rowSystem sparseRows).step x () y → sparseFrame.access x y = true := by
        intro x y
        fin_cases x <;> fin_cases y <;> simp [rowSystem, sparseRows, sparseFrame]
      induction reachable with
      | refl => exact sparseFrame.refl w
      | tail _ move ih =>
        obtain ⟨label, step⟩ := move
        cases label
        exact sparseFrame.trans ih (ordered _ _ step)

theorem transitive_access_is_not_a_recorded_step :
    sparseFrame.access 0 2 = true ∧ ¬sparse.system.step 0 () 2 ∧
      sparse.closedCone 0 = true := by
  exact ⟨rfl, by simp [Presentation.system, rowSystem, sparse, sparseRows], rfl⟩

end MinervaOrder.Intuitionistic.Finite.PresentationExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.closed_root_pending_future' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.closed_root_pending_future
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.disabled_and_duplicate_slots' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.disabled_and_duplicate_slots
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.positive_nonforcing_in_every_completion' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.positive_nonforcing_in_every_completion
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.delayed_truth_classification' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.delayed_truth_classification
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.closed_chain_preserves_nested_implication' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.closed_chain_preserves_nested_implication
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.unrelated_pending_row_does_not_block' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.unrelated_pending_row_does_not_block
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.closed_cycle_keeps_worlds_distinct' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.closed_cycle_keeps_worlds_distinct
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.unrelated_accessibility_is_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.unrelated_accessibility_is_rejected
/-- info: 'MinervaOrder.Intuitionistic.Finite.PresentationExamples.transitive_access_is_not_a_recorded_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.PresentationExamples.transitive_access_is_not_a_recorded_step
