import MinervaOrder.Intuitionistic

/-!
# Forcing under changes of world representation

Pulling back atomic truth needs only monotonicity. Preserving implication
also needs every future of an image world to have an exact future lift.
-/

namespace MinervaOrder.Intuitionistic.Model

open ResidualReindexing

variable {W V Atom : Type*} [Preorder W] [Preorder V]

def pullback (M : Model V Atom) (f : W →o V) : Model W Atom where
  valuation a := lowerComap f.dual (M.valuation a)

/-- Positive truth at a world depends only on its atomic facts. -/
theorem forces_positive_iff (M : Model W Atom) (N : Model V Atom)
    {φ : Formula Atom} (positive : φ.Positive) (w : W) (v : V)
    (atoms : ∀ a, M.Forces w (.atom a) ↔ N.Forces v (.atom a)) :
    M.Forces w φ ↔ N.Forces v φ := by
  induction positive with
  | atom a => exact atoms a
  | bot => exact Iff.rfl
  | top => exact iff_of_true (M.forces_top w) (N.forces_top v)
  | and _ _ ihφ ihψ => exact and_congr ihφ ihψ
  | or _ _ ihφ ihψ => exact or_congr ihφ ihψ

theorem forces_pullback_iff (M : Model V Atom) (f : W →o V) (lifts : UpLift f)
    (φ : Formula Atom) (w : W) : (M.pullback f).Forces w φ ↔ M.Forces (f w) φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ =>
    constructor
    · intro h v hv ha
      obtain ⟨z, hz, rfl⟩ := lifts hv
      exact (ihψ z).mp (h z hz ((ihφ z).mpr ha))
    · intro h z hz ha
      exact (ihψ z).mpr (h (f z) (f.monotone hz) ((ihφ z).mp ha))

end MinervaOrder.Intuitionistic.Model

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_positive_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_positive_iff

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_pullback_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_pullback_iff
