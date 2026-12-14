import MinervaOrder.Intuitionistic

/-!
# Natural deduction and Kripke soundness

Derivations use ordinary reusable assumptions. Implication introduction
discharges one formula; persistence carries every remaining assumption to
the future world where the antecedent is tested.
-/

namespace MinervaOrder.Intuitionistic

universe u v

variable {Atom : Type v}

inductive Derives : Set (Formula Atom) → Formula Atom → Prop
  | assumption {Γ φ} : φ ∈ Γ → Derives Γ φ
  | bot_elim {Γ φ} : Derives Γ .bot → Derives Γ φ
  | and_intro {Γ φ ψ} : Derives Γ φ → Derives Γ ψ → Derives Γ (.and φ ψ)
  | and_left {Γ φ ψ} : Derives Γ (.and φ ψ) → Derives Γ φ
  | and_right {Γ φ ψ} : Derives Γ (.and φ ψ) → Derives Γ ψ
  | or_left {Γ φ ψ} : Derives Γ φ → Derives Γ (.or φ ψ)
  | or_right {Γ φ ψ} : Derives Γ ψ → Derives Γ (.or φ ψ)
  | or_elim {Γ φ ψ χ} : Derives Γ (.or φ ψ) →
      Derives (insert φ Γ) χ → Derives (insert ψ Γ) χ → Derives Γ χ
  | imp_intro {Γ φ ψ} : Derives (insert φ Γ) ψ → Derives Γ (.imp φ ψ)
  | imp_elim {Γ φ ψ} : Derives Γ (.imp φ ψ) → Derives Γ φ → Derives Γ ψ

namespace Derives

theorem weakening {Γ Δ : Set (Formula Atom)} {φ : Formula Atom}
    (derivation : Derives Γ φ) (included : Γ ⊆ Δ) : Derives Δ φ := by
  induction derivation generalizing Δ with
  | assumption h => exact .assumption (included h)
  | bot_elim _ ih => exact .bot_elim (ih included)
  | and_intro _ _ ihφ ihψ => exact .and_intro (ihφ included) (ihψ included)
  | and_left _ ih => exact .and_left (ih included)
  | and_right _ ih => exact .and_right (ih included)
  | or_left _ ih => exact .or_left (ih included)
  | or_right _ ih => exact .or_right (ih included)
  | or_elim _ _ _ ih ihφ ihψ =>
    exact .or_elim (ih included) (ihφ (Set.insert_subset_insert included))
      (ihψ (Set.insert_subset_insert included))
  | imp_intro _ ih => exact .imp_intro (ih (Set.insert_subset_insert included))
  | imp_elim _ _ ihφ ih => exact .imp_elim (ihφ included) (ih included)

theorem sound {Γ : Set (Formula Atom)} {φ : Formula Atom} (derivation : Derives Γ φ)
    {W : Type u} [Preorder W] (M : Model W Atom) (w : W)
    (assumptions : ∀ ψ ∈ Γ, M.Forces w ψ) : M.Forces w φ := by
  induction derivation generalizing w with
  | assumption h => exact assumptions _ h
  | bot_elim _ ih => exact False.elim (ih w assumptions)
  | and_intro _ _ ihφ ihψ => exact ⟨ihφ w assumptions, ihψ w assumptions⟩
  | and_left _ ih => exact (ih w assumptions).1
  | and_right _ ih => exact (ih w assumptions).2
  | or_left _ ih => exact Or.inl (ih w assumptions)
  | or_right _ ih => exact Or.inr (ih w assumptions)
  | or_elim _ _ _ ih ihφ ihψ =>
    rcases ih w assumptions with hφ | hψ
    · apply ihφ w
      intro χ hχ
      rcases hχ with rfl | hχ
      · exact hφ
      · exact assumptions χ hχ
    · apply ihψ w
      intro χ hχ
      rcases hχ with rfl | hχ
      · exact hψ
      · exact assumptions χ hχ
  | imp_intro _ ih =>
    intro v extension antecedent
    apply ih v
    intro χ hχ
    rcases hχ with rfl | hχ
    · exact antecedent
    · exact M.forces_mono χ extension (assumptions χ hχ)
  | imp_elim _ _ ihφ ih => exact M.modus_ponens (ihφ w assumptions) (ih w assumptions)

theorem identity (Γ : Set (Formula Atom)) (φ : Formula Atom) : Derives Γ (.imp φ φ) :=
  .imp_intro (.assumption (Set.mem_insert φ Γ))

theorem conjunction_left (Γ : Set (Formula Atom)) (φ ψ : Formula Atom) :
    Derives Γ (.imp (.and φ ψ) φ) :=
  .imp_intro (.and_left (.assumption (Set.mem_insert (.and φ ψ) Γ)))

end Derives

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Derives.weakening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Derives.weakening

/-- info: 'MinervaOrder.Intuitionistic.Derives.sound' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Derives.sound

/-- info: 'MinervaOrder.Intuitionistic.Derives.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Derives.identity

/-- info: 'MinervaOrder.Intuitionistic.Derives.conjunction_left' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Derives.conjunction_left
