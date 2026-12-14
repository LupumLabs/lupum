import MinervaOrder.IntuitionisticFinite
import Mathlib.Order.Preorder.Finite

/-! Terminal components retain their worlds while forcing becomes classical. -/

namespace MinervaOrder.Intuitionistic

universe u v

namespace Formula

def classicalValue {Atom : Type v} (values : Atom → Bool) : Formula Atom → Bool
  | .atom a => values a
  | .bot => false
  | .and φ ψ => classicalValue values φ && classicalValue values ψ
  | .or φ ψ => classicalValue values φ || classicalValue values ψ
  | .imp φ ψ => !classicalValue values φ || classicalValue values ψ

theorem classicalValue_neg {Atom : Type v} (values : Atom → Bool) (φ : Formula Atom) :
    classicalValue values φ.neg = !classicalValue values φ := by
  simp [neg, classicalValue]

theorem classicalValue_top {Atom : Type v} (values : Atom → Bool) :
    classicalValue values (top : Formula Atom) = true := rfl

end Formula

variable {W : Type u} [Preorder W]

def Terminal (world : W) : Prop := ∀ future, world ≤ future → future ≤ world

theorem Terminal.future {world future : W} (terminal : Terminal world) (forward : world ≤ future) :
    Terminal future :=
  fun next reachable => (terminal next (forward.trans reachable)).trans forward

theorem exists_terminal_future [Finite W] (world : W) :
    ∃ terminal, world ≤ terminal ∧ Terminal terminal := by
  obtain ⟨future, reachable, maximal⟩ :=
    _root_.Finite.exists_le_maximal (p := fun _ : W => True) (a := world) trivial
  exact ⟨future, reachable, fun next extension => maximal.2 trivial extension⟩

namespace Model

variable {Atom : Type v}

theorem forces_iff_classical (M : Model W Atom) (world : W) (terminal : Terminal world)
    (values : Atom → Bool) (atoms : ∀ atom, M.Forces world (.atom atom) ↔ values atom = true)
    (φ : Formula Atom) : M.Forces world φ ↔ φ.classicalValue values = true := by
  induction φ with
  | atom a => exact atoms a
  | bot => simp [Forces, Formula.classicalValue]
  | and φ ψ ihφ ihψ =>
    simpa only [Forces, Formula.classicalValue, Bool.and_eq_true] using and_congr ihφ ihψ
  | or φ ψ ihφ ihψ =>
    simpa only [Forces, Formula.classicalValue, Bool.or_eq_true] using or_congr ihφ ihψ
  | imp φ ψ ihφ ihψ =>
    simp only [Forces, Formula.classicalValue, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro implication
      by_cases antecedent : φ.classicalValue values = true
      · exact Or.inr (ihψ.mp (implication world le_rfl (ihφ.mpr antecedent)))
      · exact Or.inl (Bool.eq_false_iff.mpr antecedent)
    · rintro (absent | consequent) future reachable antecedent
      · have present := ihφ.mp (M.forces_mono φ (terminal future reachable) antecedent)
        exact False.elim (Bool.noConfusion (absent.symm.trans present))
      · exact M.forces_mono ψ reachable (ihψ.mpr consequent)

theorem forces_neg_iff_terminal [Finite W] (M : Model W Atom) (world : W) (φ : Formula Atom) :
    M.Forces world φ.neg ↔ ∀ future, world ≤ future → Terminal future → ¬M.Forces future φ := by
  constructor
  · intro negation future reachable _
    exact negation future reachable
  · intro absent future reachable present
    obtain ⟨terminal, extension, terminalAt⟩ := exists_terminal_future future
    exact absent terminal (reachable.trans extension) terminalAt (M.forces_mono φ extension present)

theorem not_forces_neg_iff_terminal [Finite W] (M : Model W Atom) (world : W) (φ : Formula Atom) :
    ¬M.Forces world φ.neg ↔ ∃ future, world ≤ future ∧ Terminal future ∧ M.Forces future φ := by
  classical
  rw [forces_neg_iff_terminal]
  simp only [not_forall, not_not, exists_prop]

theorem forces_iff_exists_classical (M : Model W Atom) (world : W) (terminal : Terminal world)
    (φ : Formula Atom) : M.Forces world φ ↔ ∃ values : Atom → Bool,
      (∀ atom, M.Forces world (.atom atom) ↔ values atom = true) ∧ φ.classicalValue values = true := by
  classical
  constructor
  · intro forced
    let values : Atom → Bool := fun atom => decide (M.Forces world (.atom atom))
    have atoms : ∀ atom, M.Forces world (.atom atom) ↔ values atom = true := by simp [values]
    exact ⟨values, atoms, (M.forces_iff_classical world terminal values atoms φ).mp forced⟩
  · rintro ⟨values, atoms, forced⟩
    exact (M.forces_iff_classical world terminal values atoms φ).mpr forced

end Model

namespace Finite.Model

variable {n : ℕ} {F : Frame n} {Atom : Type v}

theorem evaluate_terminal (M : Model F Atom) (world : Fin n) (terminal : Terminal (⟨world⟩ : World F))
    (φ : Formula Atom) : M.evaluate φ world = φ.classicalValue (fun atom => M.value atom world) := by
  apply Bool.eq_iff_iff.mpr
  exact (M.evaluate_iff_forces φ world).trans
    (M.semantic.forces_iff_classical ⟨world⟩ terminal (fun atom => M.value atom world) (fun _ => Iff.rfl) φ)

theorem evaluate_neg_iff_terminal (M : Model F Atom) (world : Fin n) (φ : Formula Atom) :
    M.evaluate φ.neg world = true ↔ ∀ future, F.access world future = true →
      Terminal (⟨future⟩ : World F) → φ.classicalValue (fun atom => M.value atom future) = false := by
  letI : _root_.Finite (World F) := _root_.Finite.of_injective World.index
    (fun ⟨_⟩ ⟨_⟩ same => by cases same; rfl)
  rw [M.evaluate_iff_forces, M.semantic.forces_neg_iff_terminal]
  constructor
  · intro absent future reachable terminal
    rw [← M.evaluate_terminal future terminal φ, M.evaluate_false_iff]
    exact absent ⟨future⟩ reachable terminal
  · intro absent ⟨future⟩ reachable terminal
    rw [← M.evaluate_false_iff, M.evaluate_terminal future terminal φ]
    exact absent future reachable terminal

end Finite.Model

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Formula.classicalValue' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.classicalValue

/-- info: 'MinervaOrder.Intuitionistic.Formula.classicalValue_neg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.classicalValue_neg

/-- info: 'MinervaOrder.Intuitionistic.Formula.classicalValue_top' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.classicalValue_top

/-- info: 'MinervaOrder.Intuitionistic.Terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Terminal

/-- info: 'MinervaOrder.Intuitionistic.Terminal.future' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Terminal.future

/-- info: 'MinervaOrder.Intuitionistic.exists_terminal_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.exists_terminal_future

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_iff_classical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_iff_classical

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_neg_iff_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_neg_iff_terminal

/-- info: 'MinervaOrder.Intuitionistic.Model.not_forces_neg_iff_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.not_forces_neg_iff_terminal

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_iff_exists_classical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_iff_exists_classical

/-- info: 'MinervaOrder.Intuitionistic.Finite.Model.evaluate_terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Model.evaluate_terminal

/-- info: 'MinervaOrder.Intuitionistic.Finite.Model.evaluate_neg_iff_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Model.evaluate_neg_iff_terminal
