import Minerva.Intuit.Semantics
import MinervaOrder.IntuitionisticTransport
import Mathlib.Data.Set.Finite.Basic

/-! Full theories and finite-future logical realization. Finiteness applies to
the source cone only. Distinguishing formulas are combined by finite conjunction
and disjunction, with top and bottom as their empty values. -/

namespace Minerva.Intuit

open MinervaOrder.Intuitionistic
open MinervaOrder.ResidualReindexing

universe u v a

variable {W : Type u} {V : Type v} {Atom : Type a}
variable [Preorder W] [Preorder V]

/-- The full propositional theory is a mathematical specification, not an oracle. -/
def theory (M : Model W Atom) (w : W) : Set (Formula Atom) :=
  {φ | M.Forces w φ}

def SameTheory (M : Model W Atom) (N : Model V Atom) (w : W) (v : V) : Prop :=
  ∀ φ, M.Forces w φ ↔ N.Forces v φ

def LogicallyReduced (M : Model W Atom) : Prop :=
  ∀ ⦃w v⦄, SameTheory M M w v → w = v

def ForcingExact (M : Model W Atom) (N : Model V Atom) (f : W → V) : Prop :=
  ∀ w φ, M.Forces w φ ↔ N.Forces (f w) φ

def AtomicAgreement (M : Model W Atom) (N : Model V Atom) (f : W → V) : Prop :=
  ∀ w a, M.Forces w (.atom a) ↔ N.Forces (f w) (.atom a)

theorem theory_mono (M : Model W Atom) : Monotone (theory M) := by
  intro w v extension φ forced
  exact M.forces_mono φ extension forced

theorem sameTheory_iff_theory_eq (M : Model W Atom) (N : Model V Atom)
    (w : W) (v : V) : SameTheory M N w v ↔ theory M w = theory N v := by
  exact Set.ext_iff.symm

/-- Each source point either fails one target conjunct or satisfies one
target-false disjunct. The orientations may differ between source points. -/
private theorem separator_on_finset (M : Model W Atom) (N : Model V Atom)
    (v : V) (sources : Finset W)
    (different : ∀ z ∈ sources, ¬SameTheory M N z v) :
    ∃ antecedent consequent : Formula Atom,
      N.Forces v antecedent ∧ ¬N.Forces v consequent ∧
      ∀ z ∈ sources, M.Forces z antecedent → M.Forces z consequent := by
  classical
  induction sources using Finset.induction_on with
  | empty =>
      exact ⟨Formula.top, .bot, N.forces_top v, id, by simp⟩
  | @insert z sources absent ih =>
      obtain ⟨antecedent, consequent, targetAntecedent, targetConsequent, cover⟩ :=
        ih (fun x member => different x (Finset.mem_insert_of_mem member))
      obtain ⟨φ, distinguishes⟩ :=
        Classical.not_forall.mp (different z (Finset.mem_insert_self _ _))
      by_cases target : N.Forces v φ
      · have source : ¬M.Forces z φ := fun forced =>
          distinguishes (iff_of_true forced target)
        refine ⟨.and φ antecedent, consequent,
          ⟨target, targetAntecedent⟩, targetConsequent, ?_⟩
        intro x member forced
        rcases Finset.mem_insert.mp member with rfl | member
        · exact False.elim (source forced.1)
        · exact cover x member forced.2
      · have source : M.Forces z φ := by
          by_contra missing
          exact distinguishes (iff_of_false missing target)
        refine ⟨antecedent, .or φ consequent, targetAntecedent,
          (fun forced => forced.elim target targetConsequent), ?_⟩
        intro x member forced
        rcases Finset.mem_insert.mp member with rfl | member
        · exact Or.inl source
        · exact Or.inr (cover x member forced)

theorem finite_future_separator (M : Model W Atom) (N : Model V Atom)
    (w : W) (v : V) (finite : (Set.Ici w).Finite)
    (different : ∀ z, w ≤ z → ¬SameTheory M N z v) :
    ∃ φ, M.Forces w φ ∧ ¬N.Forces v φ := by
  obtain ⟨antecedent, consequent, targetAntecedent, targetConsequent, cover⟩ :=
    separator_on_finset M N v finite.toFinset
      (fun z member => different z (finite.mem_toFinset.mp member))
  refine ⟨.imp antecedent consequent, ?_, ?_⟩
  · exact fun z extension => cover z (finite.mem_toFinset.mpr extension)
  · exact fun forced => targetConsequent (forced v le_rfl targetAntecedent)

theorem theory_subset_iff_future_sameTheory (M : Model W Atom) (N : Model V Atom)
    (w : W) (v : V) (finite : (Set.Ici w).Finite) :
    theory M w ⊆ theory N v ↔ ∃ w', w ≤ w' ∧ SameTheory M N w' v := by
  constructor
  · intro included
    by_contra missing
    obtain ⟨φ, source, target⟩ := finite_future_separator M N w v finite
      (fun z extension same => missing ⟨z, extension, same⟩)
    exact target (included source)
  · rintro ⟨w', extension, same⟩ φ forced
    exact (same φ).mp (M.forces_mono φ extension forced)

private theorem eq_pullback_of_atoms (M : Model W Atom) (N : Model V Atom)
    (f : W →o V) (atoms : AtomicAgreement M N f) : M = N.pullback f := by
  cases M with
  | mk valuation =>
      unfold Model.pullback
      apply congrArg Model.mk
      funext atom
      apply SetLike.ext
      intro world
      exact atoms (OrderDual.ofDual world) atom

/-- Atomic agreement and exact future lifting suffice at arbitrary preorders. -/
theorem forcingExact_of_atoms_uplift (M : Model W Atom) (N : Model V Atom)
    (f : W →o V) (atoms : AtomicAgreement M N f) (lifts : UpLift f) :
    ForcingExact M N f := by
  rw [eq_pullback_of_atoms M N f atoms]
  exact fun w φ => N.forces_pullback_iff f lifts φ w

/-- Necessity uses finite source futures and target reduction. Monotonicity
is supplied by the OrderHom and is not inferred from logical exactness. -/
theorem forcingExact_iff_atoms_uplift (M : Model W Atom) (N : Model V Atom)
    (f : W →o V) (finite : ∀ w : W, (Set.Ici w).Finite)
    (reduced : LogicallyReduced N) :
    ForcingExact M N f ↔ AtomicAgreement M N f ∧ UpLift f := by
  constructor
  · intro exact
    refine ⟨fun w atom => exact w (.atom atom), ?_⟩
    intro w v future
    have included : theory M w ⊆ theory N v := by
      intro φ forced
      exact N.forces_mono φ future ((exact w φ).mp forced)
    obtain ⟨w', extension, same⟩ :=
      (theory_subset_iff_future_sameTheory M N w v (finite w)).mp included
    refine ⟨w', extension, reduced ?_⟩
    exact fun φ => (exact w' φ).symm.trans (same φ)
  · rintro ⟨atoms, lifts⟩
    exact forcingExact_of_atoms_uplift M N f atoms lifts

end Minerva.Intuit

/-- info: 'Minerva.Intuit.theory_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theory_mono
/-- info: 'Minerva.Intuit.sameTheory_iff_theory_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.sameTheory_iff_theory_eq
/-- info: 'Minerva.Intuit.finite_future_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.finite_future_separator
/-- info: 'Minerva.Intuit.theory_subset_iff_future_sameTheory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.theory_subset_iff_future_sameTheory
/-- info: 'Minerva.Intuit.forcingExact_of_atoms_uplift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.forcingExact_of_atoms_uplift
/-- info: 'Minerva.Intuit.forcingExact_iff_atoms_uplift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.forcingExact_iff_atoms_uplift
