import Minerva.Experiments.WeightedFrames.CheapAtom
import Minerva.Intuit.WeightedObserver.GlobalMenuExamples
import Minerva.Intuit.TheoryReduction

/-! # One-atom classification of finitely many theories

The question. For one atom, is the Q497 conjecture true in both directions:
finitely many full theories exactly when the menu is principal or its least
demand is at most the weight?

What the module owns. `finite_of_criterion`, the "if" half for every nonempty
finite atom type, assembled from the landed exactness theorems
(`Principal.Execution.forces_exact`, `Execution.forces_exact_of_menu_gap`) and
`finite_theory_range_of_exact`; `minimumGap_unit`; the one-atom classification
`one_atom_classification`; its instance on the pure menu execution of
`GlobalMenuExamples`; and the `NeutralSpending` parameters on that execution.

Non-claims. The "only if" half for several atoms is proved only through a cheap
single atom (`infinite_of_cheap_atom`); the remaining case is open. -/

namespace Minerva.Experiments.WeightedFrames

open Minerva.Intuit
open Minerva.Intuit.WeightedObserver

universe u v r

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}

/-- Q497, "if": either landed criterion gives a finite exact observer. -/
theorem finite_of_criterion [Nonempty Atom] (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (nonempty : menu.demands.Nonempty)
    (criterion : menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap) :
    (Set.range (theory (e.model w policy.covered))).Finite := by
  rcases criterion with principal | gap
  · exact finite_theory_range_of_exact (e.model w policy.covered)
      (Principal.model w (menu.minimum nonempty))
      (Principal.Execution.classifier e w menu nonempty policy principal)
      (Principal.Execution.forces_exact e w menu nonempty policy principal uniform)
  · exact finite_theory_range_of_exact (e.model w policy.covered) (WeightedObserver.model w)
      (e.classifier w policy.covered)
      (e.forces_exact_of_menu_gap w menu policy uniform nonempty gap)

/-- One atom: the subset sums are 0 and the weight, so the least gap is the weight. -/
theorem minimumGap_unit (w : Cost Unit) : w.minimumGap = w.weight () := by
  obtain ⟨t, member, positive, value⟩ := w.mem_gaps_iff.mp w.minimumGap_mem
  obtain ⟨A, _, sum⟩ := w.mem_critical_iff.mp member
  have top : t = w.weight () := by
    rcases Finset.eq_empty_or_nonempty A with empty | nonempty
    · subst empty
      simp [Cost.sum] at sum
      omega
    · have full : A = {()} := by
        ext x
        cases x
        simp only [Finset.mem_singleton, iff_true]
        obtain ⟨y, hy⟩ := nonempty
        cases y
        exact hy
      subst full
      simpa [Cost.sum] using sum.symm
  have floor : w.floor ∅ (t - 1) = 0 := by
    obtain ⟨B, _, floorSum⟩ := w.mem_critical_iff.mp (w.floor_mem ∅ (t - 1))
    have below := w.floor_le ∅ (t - 1)
    rcases Finset.eq_empty_or_nonempty B with empty | nonempty
    · subst empty
      simpa [Cost.sum] using floorSum.symm
    · have full : B = {()} := by
        ext x
        cases x
        simp only [Finset.mem_singleton, iff_true]
        obtain ⟨y, hy⟩ := nonempty
        cases y
        exact hy
      subst full
      simp only [Cost.sum, Finset.sum_singleton] at floorSum
      omega
  rw [floor] at value
  omega

/-- Q497 for one atom, both directions. -/
theorem one_atom_classification (e : Execution Unit State Return) (w : Cost Unit) (menu : Menu)
    (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (readback : e.ReadbackComplete)
    (nonempty : menu.demands.Nonempty) :
    (Set.range (theory (e.model w policy.covered))).Finite ↔
      menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.weight () := by
  constructor
  · intro finite
    by_contra neither
    have mixed : ¬ menu.Principal nonempty := fun principal => neither (Or.inl principal)
    have cheap : w.weight () < menu.minimum nonempty := by
      by_contra above
      exact neither (Or.inr (by omega))
    exact one_atom_infinite e w menu policy uniform readback nonempty cheap mixed finite
  · intro criterion
    apply finite_of_criterion e w menu policy uniform nonempty
    rw [minimumGap_unit]
    exact criterion

/-- The same for the pure complete-return menu execution. -/
theorem menu_execution_classification (w : Cost Unit) (menu : Menu)
    (nonempty : menu.demands.Nonempty) :
    (Set.range (theory ((GlobalMenuExamples.execution w menu).model w
      (GlobalMenuExamples.covered w menu)))).Finite ↔
      menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.weight () :=
  one_atom_classification (GlobalMenuExamples.execution w menu) w menu
    (GlobalMenuExamples.policy w menu) (GlobalMenuExamples.uniform w menu)
    (GlobalMenuExamples.readback w menu) nonempty

/-- The `NeutralSpending` parameters: weight one, demands two and three. -/
theorem weight_one_two_three_infinite :
    (Set.range (theory ((GlobalMenuExamples.execution GlobalMenuExamples.one
      GlobalMenuExamples.spendTwoThree).model GlobalMenuExamples.one
      (GlobalMenuExamples.covered _ _)))).Infinite := by
  have nonempty : GlobalMenuExamples.spendTwoThree.demands.Nonempty := by decide
  have minimum : GlobalMenuExamples.spendTwoThree.minimum nonempty = 2 := by decide +revert
  intro finite
  rcases (menu_execution_classification GlobalMenuExamples.one
      GlobalMenuExamples.spendTwoThree nonempty).mp finite with principal | cheap
  · have three := principal 3 (by decide)
    rw [minimum] at three
    omega
  · rw [minimum] at cheap
    change 2 ≤ 1 at cheap
    omega

end Minerva.Experiments.WeightedFrames

/-- info: 'Minerva.Experiments.WeightedFrames.finite_of_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.finite_of_criterion

/-- info: 'Minerva.Experiments.WeightedFrames.minimumGap_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.minimumGap_unit

/-- info: 'Minerva.Experiments.WeightedFrames.one_atom_classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.one_atom_classification

/-- info: 'Minerva.Experiments.WeightedFrames.menu_execution_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.menu_execution_classification

/-- info: 'Minerva.Experiments.WeightedFrames.weight_one_two_three_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.weight_one_two_three_infinite
