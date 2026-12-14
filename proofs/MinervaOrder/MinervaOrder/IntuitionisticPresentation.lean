import MinervaOrder.IntuitionisticCompletion
import MinervaOrder.IntuitionisticFinite

/-!
# Finite presentations of partial exploration

Slots retain disabled choices and duplicate targets. The accessibility table
must describe exactly the recorded reachability, not merely contain its edges.
Closed flags constrain admissible completions; they do not certify an external
enumerator without a binding to its actual rows.
-/

namespace MinervaOrder.Intuitionistic.Finite

universe u

structure Row (n : ℕ) where
  slots : List (Option (Fin n))
  closed : Bool

def rowSystem {n : ℕ} (rows : Fin n → Row n) : Spine.LTS (Fin n) Unit where
  step w _ v := some v ∈ (rows w).slots

structure Presentation {n : ℕ} (F : Frame n) where
  rows : Fin n → Row n
  access_iff_reach : ∀ w v, F.access w v = true ↔ (rowSystem rows).Reach w v

namespace Presentation

variable {n : ℕ} {F : Frame n} {Atom : Type u}

abbrev system (P : Presentation F) := rowSystem P.rows

def exploration (P : Presentation F) (M : Model F Atom) : Exploration (Fin n) Atom where
  system := P.system
  model := SpineFrame.model P.system (fun a w => M.value a w = true)
    (fun a _ _ reachable => M.persistent a ((P.access_iff_reach _ _).mpr reachable))
  closed w := (P.rows w).closed = true

def closedCone (P : Presentation F) (w : Fin n) : Bool :=
  (List.finRange n).all fun v => !F.access w v || (P.rows v).closed

theorem closedCone_iff (P : Presentation F) (M : Model F Atom) (w : Fin n) :
    P.closedCone w = true ↔ (P.exploration M).ClosedCone w := by
  simp only [closedCone, List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro h v reachable
    have access := (P.access_iff_reach w v).mpr reachable
    simpa [access, exploration] using h v
  · intro h v
    cases access : F.access w v
    · simp
    · have closed := h v ((P.access_iff_reach w v).mp access)
      simpa [exploration] using closed

theorem closedCone_self (P : Presentation F) {w : Fin n} (closed : P.closedCone w = true) :
    (P.rows w).closed = true := by
  have scan := List.all_eq_true.mp closed w (List.mem_finRange w)
  simpa [F.refl w] using scan

theorem closedCone_future (P : Presentation F) {w v : Fin n}
    (closed : P.closedCone w = true) (reachable : F.access w v = true) :
    P.closedCone v = true := by
  apply List.all_eq_true.mpr
  intro z _
  cases access : F.access v z
  · simp
  · have wz := F.trans reachable access
    have scan := List.all_eq_true.mp closed z (List.mem_finRange z)
    simpa [wz] using scan

theorem forces_iff (P : Presentation F) (M : Model F Atom) (w : Fin n) (φ : Formula Atom) :
    (P.exploration M).model.Forces ⟨w⟩ φ ↔ M.semantic.Forces ⟨w⟩ φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ =>
    constructor
    · intro h ⟨v⟩ accessible antecedent
      exact (ihψ v).mp (h ⟨v⟩ ((P.access_iff_reach w v).mp accessible)
        ((ihφ v).mpr antecedent))
    · intro h ⟨v⟩ reachable antecedent
      exact (ihψ v).mpr (h ⟨v⟩ ((P.access_iff_reach w v).mpr reachable)
        ((ihφ v).mp antecedent))

theorem evaluate_iff (P : Presentation F) (M : Model F Atom) (w : Fin n) (φ : Formula Atom) :
    M.evaluate φ w = true ↔ (P.exploration M).model.Forces ⟨w⟩ φ :=
  (M.evaluate_iff_forces φ w).trans (P.forces_iff M w φ).symm

theorem completion_forces_iff (P : Presentation F) (M : Model F Atom)
    (C : Completion (P.exploration M)) {w : Fin n} (closed : P.closedCone w = true)
    (φ : Formula Atom) : C.Forces w φ ↔ M.semantic.Forces ⟨w⟩ φ :=
  (C.forces_iff_of_closed_cone ((P.closedCone_iff M w).mp closed) φ).trans
    (P.forces_iff M w φ)

theorem completion_evaluate_iff (P : Presentation F) (M : Model F Atom)
    (C : Completion (P.exploration M)) {w : Fin n} (closed : P.closedCone w = true)
    (φ : Formula Atom) : M.evaluate φ w = true ↔ C.Forces w φ :=
  (M.evaluate_iff_forces φ w).trans (P.completion_forces_iff M C closed φ).symm

theorem positive_evaluate_iff (P : Presentation F) (M : Model F Atom)
    (C : Completion (P.exploration M)) (w : Fin n) {φ : Formula Atom}
    (positive : φ.Positive) : M.evaluate φ w = true ↔ C.Forces w φ :=
  (P.evaluate_iff M w φ).trans (C.forces_positive_iff positive w).symm

end Presentation

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.closedCone_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.closedCone_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.closedCone_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.closedCone_self
/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.closedCone_future' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.closedCone_future
/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.forces_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.forces_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.evaluate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.evaluate_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.completion_forces_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.completion_forces_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.completion_evaluate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.completion_evaluate_iff
/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.positive_evaluate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.positive_evaluate_iff
