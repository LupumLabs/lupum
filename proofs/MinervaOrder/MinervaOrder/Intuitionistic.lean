import MinervaOrder.ResidualReindexing

/-!
# Intuitionistic forcing

The world preorder points toward increasing information. Atomic truth is a
lower set in the dual order, so every valuation carries persistence evidence.
Implication quantifies over the current world and all of its extensions.
-/

namespace MinervaOrder.Intuitionistic

universe u v

inductive Formula (Atom : Type v)
  | atom (name : Atom)
  | bot
  | and (left right : Formula Atom)
  | or (left right : Formula Atom)
  | imp (left right : Formula Atom)
  deriving DecidableEq, Repr

namespace Formula

variable {Atom : Type v}

def neg (φ : Formula Atom) : Formula Atom := .imp φ .bot

def top : Formula Atom := .imp .bot .bot

inductive Positive : Formula Atom → Prop
  | atom (a : Atom) : Positive (.atom a)
  | bot : Positive .bot
  | top : Positive top
  | and {φ ψ} : Positive φ → Positive ψ → Positive (.and φ ψ)
  | or {φ ψ} : Positive φ → Positive ψ → Positive (.or φ ψ)

end Formula

structure Model (W : Type u) [Preorder W] (Atom : Type v) where
  valuation : Atom → LowerSet (OrderDual W)

structure PointedModel (W : Type u) [Preorder W] (Atom : Type v) where
  model : Model W Atom
  world : W

namespace Model

variable {W : Type u} [Preorder W] {Atom : Type v}

def Forces (M : Model W Atom) : W → Formula Atom → Prop
  | w, .atom a => OrderDual.toDual w ∈ M.valuation a
  | _, .bot => False
  | w, .and φ ψ => M.Forces w φ ∧ M.Forces w ψ
  | w, .or φ ψ => M.Forces w φ ∨ M.Forces w ψ
  | w, .imp φ ψ => ∀ v, w ≤ v → M.Forces v φ → M.Forces v ψ
termination_by structural _ φ => φ

theorem forces_mono (M : Model W Atom) (φ : Formula Atom) {w v : W} (extension : w ≤ v) :
    M.Forces w φ → M.Forces v φ := by
  induction φ generalizing w v with
  | atom a => exact (M.valuation a).lower extension
  | bot => exact id
  | and φ ψ ihφ ihψ => exact fun h => ⟨ihφ extension h.1, ihψ extension h.2⟩
  | or φ ψ ihφ ihψ => exact Or.imp (ihφ extension) (ihψ extension)
  | imp φ ψ => exact fun h z hz => h z (extension.trans hz)

def denote (M : Model W Atom) : Formula Atom → LowerSet (OrderDual W)
  | .atom a => M.valuation a
  | .bot => ⊥
  | .and φ ψ => M.denote φ ⊓ M.denote ψ
  | .or φ ψ => M.denote φ ⊔ M.denote ψ
  | .imp φ ψ => M.denote φ ⇨ M.denote ψ

theorem forces_iff_mem (M : Model W Atom) (φ : Formula Atom) (w : W) :
    M.Forces w φ ↔ OrderDual.toDual w ∈ M.denote φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ =>
    rw [denote, ResidualReindexing.mem_himp]
    change (∀ v, w ≤ v → M.Forces v φ → M.Forces v ψ) ↔ _
    simp_rw [ihφ, ihψ]
    rfl

theorem forces_neg_iff (M : Model W Atom) (w : W) (φ : Formula Atom) :
    M.Forces w φ.neg ↔ ∀ v, w ≤ v → ¬M.Forces v φ := Iff.rfl

theorem forces_top (M : Model W Atom) (w : W) : M.Forces w Formula.top :=
  fun _ _ h => h

theorem modus_ponens (M : Model W Atom) {w : W} {φ ψ : Formula Atom}
    (implication : M.Forces w (.imp φ ψ)) (antecedent : M.Forces w φ) : M.Forces w ψ :=
  implication w le_rfl antecedent

theorem forces_iff_of_mutual (M : Model W Atom) (φ : Formula Atom) {w v : W}
    (forward : w ≤ v) (backward : v ≤ w) : M.Forces w φ ↔ M.Forces v φ :=
  ⟨M.forces_mono φ forward, M.forces_mono φ backward⟩

end Model

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_mono' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_mono

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_iff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_iff_mem

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_neg_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_neg_iff

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_top' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_top

/-- info: 'MinervaOrder.Intuitionistic.Model.modus_ponens' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.modus_ponens

/-- info: 'MinervaOrder.Intuitionistic.Model.forces_iff_of_mutual' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Model.forces_iff_of_mutual
