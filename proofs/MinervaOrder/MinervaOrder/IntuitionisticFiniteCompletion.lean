import MinervaOrder.IntuitionisticFiltration
import Mathlib.Data.Fintype.EquivFin

/-!
# Formula-specific finite completion bounds

The vocabulary contains every observation atom and every subformula of the
query. The bound covers failure of forced negation without adding negation
to that vocabulary. The construction is semantic, not an executable search.
-/

namespace MinervaOrder.Intuitionistic

universe u v

namespace Formula

variable {Atom : Type v} [DecidableEq Atom]

def subformulas : Formula Atom → Finset (Formula Atom)
  | .atom a => {.atom a}
  | .bot => {.bot}
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .or φ ψ => insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .imp φ ψ => insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)

theorem mem_subformulas (φ : Formula Atom) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

theorem subformulas_closed (φ : Formula Atom) {ψ : Formula Atom} (member : ψ ∈ φ.subformulas) :
    match ψ with
    | .atom _ | .bot => True
    | .and left right | .or left right | .imp left right =>
      left ∈ φ.subformulas ∧ right ∈ φ.subformulas := by
  induction φ with
  | atom a =>
    have same : ψ = .atom a := Finset.mem_singleton.mp member
    subst ψ; trivial
  | bot =>
    have same : ψ = .bot := Finset.mem_singleton.mp member
    subst ψ; trivial
  | and φ χ ihφ ihχ | or φ χ ihφ ihχ | imp φ χ ihφ ihχ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at member
    rcases member with rfl | member | member
    · simp [subformulas, mem_subformulas]
    · have children := ihφ member
      cases ψ <;> simp_all [subformulas]
    · have children := ihχ member
      cases ψ <;> simp_all [subformulas]

end Formula

namespace Completion.Filtration

variable {Known : Type u} {Atom : Type v} [Fintype Atom] [DecidableEq Atom]
  {P : Exploration Known Atom}

def vocabulary (φ : Formula Atom) : Finset (Formula Atom) :=
  Finset.univ.image Formula.atom ∪ φ.subformulas

noncomputable def enumerate (φ : Formula Atom) : Fin (vocabulary φ).card → Formula Atom :=
  fun i => ((vocabulary φ).equivFin.symm i).val

theorem enumerate_range (φ : Formula Atom) : Set.range (enumerate φ) = vocabulary φ := by
  ext ψ
  constructor
  · rintro ⟨i, rfl⟩
    exact ((vocabulary φ).equivFin.symm i).property
  · intro member
    exact ⟨(vocabulary φ).equivFin ⟨ψ, member⟩,
      congrArg Subtype.val ((vocabulary φ).equivFin.symm_apply_apply ⟨ψ, member⟩)⟩

theorem vocabulary_adequate (φ : Formula Atom) : Adequate (enumerate φ) := by
  have operands : ∀ {ψ : Formula Atom}, ψ ∈ vocabulary φ →
      match ψ with
      | .atom _ | .bot => True
      | .and left right | .or left right | .imp left right =>
        left ∈ vocabulary φ ∧ right ∈ vocabulary φ := by
    intro ψ member
    rcases Finset.mem_union.mp member with atom | subformula
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp atom
      trivial
    · have children := φ.subformulas_closed subformula
      cases ψ <;> simp_all [vocabulary]
  constructor
  · intro a
    rw [enumerate_range]
    simp [vocabulary]
  all_goals
    intro left right member
    rw [enumerate_range] at member ⊢
    exact operands member

theorem query_selected (φ : Formula Atom) : φ ∈ Set.range (enumerate φ) := by
  rw [enumerate_range]
  exact Finset.mem_union_right _ φ.mem_subformulas

def bound [Fintype Known] (φ : Formula Atom) : ℕ :=
  Fintype.card Known + 2 ^ (vocabulary φ).card

theorem forced_finite [Fintype Known] (known : Known) (φ : Formula Atom) :
    P.Forces known φ ↔ ∀ (D : Completion P) [Fintype D.World],
      Fintype.card D.World ≤ bound (Known := Known) φ → D.Forces known φ :=
  forces_iff_finite (enumerate φ) (vocabulary_adequate φ) (query_selected φ) known

theorem not_forced_finite [Fintype Known] (known : Known) (φ : Formula Atom) :
    P.NotForces known φ ↔ ∀ (D : Completion P) [Fintype D.World],
      Fintype.card D.World ≤ bound (Known := Known) φ → ¬D.Forces known φ :=
  not_forces_iff_finite (enumerate φ) (vocabulary_adequate φ) (query_selected φ) known

theorem negation_forced_finite [Fintype Known] (known : Known) (φ : Formula Atom) :
    P.Forces known φ.neg ↔ ∀ (D : Completion P) [Fintype D.World],
      Fintype.card D.World ≤ bound (Known := Known) φ → D.Forces known φ.neg :=
  forces_negation_iff_finite (enumerate φ) (vocabulary_adequate φ) (query_selected φ) known

end Completion.Filtration

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Formula.mem_subformulas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.mem_subformulas

/-- info: 'MinervaOrder.Intuitionistic.Formula.subformulas_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.subformulas_closed

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.enumerate_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.enumerate_range

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.vocabulary_adequate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.vocabulary_adequate

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.query_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.query_selected

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.forced_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.forced_finite

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.not_forced_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.not_forced_finite

/-- info: 'MinervaOrder.Intuitionistic.Completion.Filtration.negation_forced_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Filtration.negation_forced_finite
