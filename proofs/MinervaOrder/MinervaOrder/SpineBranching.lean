import MinervaOrder.SpineProgress

/-!
# Branching transfer with explicit divergence

These are the relational transfer and divergence conditions of van Glabbeek,
Luttik, and Trčka (2009), Definitions 2.1 and 3.1. No transitivity, parallel
congruence, fairness, or finite decision procedure is inferred from a witness.
-/

namespace MinervaOrder.Spine

variable {S Z A : Type*}

def BranchingSimulation (T : LTS S A) (U : LTS Z A) (τ : A)
    (R : S → Z → Prop) : Prop :=
  ∀ ⦃p q⦄, R p q → ∀ ⦃a p'⦄, T.step p a p' →
    ∃ q₀ q', U.TauStar τ q q₀ ∧ R p q₀ ∧
      ((a = τ ∧ q₀ = q') ∨ U.step q₀ a q') ∧ R p' q'

def BranchingBisimulation (T : LTS S A) (U : LTS Z A) (τ : A)
    (R : S → Z → Prop) : Prop :=
  BranchingSimulation T U τ R ∧ BranchingSimulation U T τ (flip R)

def LTS.silent (T : LTS S A) (τ : A) : LTS S Unit :=
  ⟨fun p _ q => T.step p τ q⟩

def ExplicitDivergence (T : LTS S A) (U : LTS Z A) (τ : A)
    (R : S → Z → Prop) : Prop :=
  ∀ ⦃p q⦄, R p q → ∀ r : (T.silent τ).InfiniteRun p,
    (∀ n, R (r.state n) q) →
    ∃ r' : (U.silent τ).InfiniteRun q, ∀ n m, R (r.state n) (r'.state m)

structure DivergencePreservingBisimulation (T : LTS S A) (U : LTS Z A) (τ : A)
    (R : S → Z → Prop) : Prop where
  branching : BranchingBisimulation T U τ R
  forward : ExplicitDivergence T U τ R
  backward : ExplicitDivergence U T τ (flip R)

theorem Bisimulation.branching {T : LTS S A} {U : LTS Z A} {R : S → Z → Prop}
    (h : Bisimulation T U R) (τ : A) : BranchingBisimulation T U τ R := by
  constructor
  · intro p q related a p' step
    obtain ⟨q', hs, hr⟩ := h.1 related step
    exact ⟨q, q', .refl, related, Or.inr hs, hr⟩
  · intro q p related a q' step
    obtain ⟨p', hs, hr⟩ := h.2 related step
    exact ⟨p, p', .refl, related, Or.inr hs, hr⟩

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.Bisimulation.branching' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Bisimulation.branching
