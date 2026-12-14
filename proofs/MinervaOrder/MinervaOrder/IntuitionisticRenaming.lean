import MinervaOrder.IntuitionisticTransport

/-!
# Formula vocabulary transport

Renaming changes atoms while preserving formula structure. Current atomic
agreement suffices for positive formulas, including the derived truth constant.
Substitution replaces each atom by a formula, keeping the original bottom and
connectives. A substituted formula is forced exactly where the original formula
is forced in the model whose atoms denote the substituted truth sets.
-/

namespace MinervaOrder.Intuitionistic

namespace Formula

variable {A B C : Type*}

def map (f : A → B) : Formula A → Formula B
  | .atom a => .atom (f a)
  | .bot => .bot
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .or φ ψ => .or (φ.map f) (ψ.map f)
  | .imp φ ψ => .imp (φ.map f) (ψ.map f)

theorem map_id (φ : Formula A) : φ.map id = φ := by
  induction φ <;> simp_all [map]

theorem map_comp (φ : Formula A) (f : A → B) (g : B → C) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  induction φ <;> simp_all [map]

theorem Positive.map {φ : Formula A} (h : φ.Positive) (f : A → B) :
    (φ.map f).Positive := by
  induction h with
  | atom a => exact .atom (f a)
  | bot => exact .bot
  | top => exact .top
  | and _ _ ihφ ihψ => exact .and ihφ ihψ
  | or _ _ ihφ ihψ => exact .or ihφ ihψ

end Formula

section Substitution

variable {A B : Type*}

/-- Replace every atom `p` by the formula `values p`, keeping the original bottom
and connectives. -/
def substitute (values : A → Formula B) : Formula A → Formula B
  | .atom p => values p
  | .bot => .bot
  | .and φ ψ => .and (substitute values φ) (substitute values ψ)
  | .or φ ψ => .or (substitute values φ) (substitute values ψ)
  | .imp φ ψ => .imp (substitute values φ) (substitute values ψ)

end Substitution

namespace Model

variable {W V A B : Type*} [Preorder W] [Preorder V]

def reindexAtoms (M : Model W B) (f : A → B) : Model W A where
  valuation a := M.valuation (f a)

theorem forces_map (M : Model W B) (f : A → B) (φ : Formula A) (w : W) :
    M.Forces w (φ.map f) ↔ (M.reindexAtoms f).Forces w φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ =>
    change (∀ v, w ≤ v → M.Forces v (φ.map f) → M.Forces v (ψ.map f)) ↔ _
    simp_rw [ihφ, ihψ]
    rfl

/-- The model whose atom `p` denotes the truth set of `values p` in `M`. -/
def substituteAtoms (M : Model W B) (values : A → Formula B) : Model W A where
  valuation p := M.denote (values p)

theorem forces_substitute (M : Model W B) (values : A → Formula B) (φ : Formula A)
    (w : W) : M.Forces w (substitute values φ) ↔ (M.substituteAtoms values).Forces w φ := by
  induction φ generalizing w with
  | atom p => exact M.forces_iff_mem (values p) w
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ =>
    exact forall_congr' fun v => imp_congr_right fun _ => imp_congr (ihφ v) (ihψ v)

theorem forces_map_positive_iff (M : Model W B) (N : Model V A) (f : A → B)
    {φ : Formula A} (positive : φ.Positive) (w : W) (v : V)
    (atoms : ∀ a, M.Forces w (.atom (f a)) ↔ N.Forces v (.atom a)) :
    M.Forces w (φ.map f) ↔ N.Forces v φ :=
  (M.forces_map f φ w).trans ((M.reindexAtoms f).forces_positive_iff N positive w v atoms)

end Model

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Formula.map_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.map_id

/-- info: 'MinervaOrder.Intuitionistic.Formula.map_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.map_comp

/-- info: 'MinervaOrder.Intuitionistic.Formula.Positive.map' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Formula.Positive.map

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_map

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_substitute

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_map_positive_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_map_positive_iff
