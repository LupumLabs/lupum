import MinervaOrder.IntuitionisticRenaming
import MinervaOrder.NameConstraintExtension

/-!
# Intuitionistic name knowledge

The wrapper owns the information preorder. Guard translation preserves empty
conjunctions and disjunctions; restriction preserves every formula because
each retained refinement has an exact full-world lift.
-/

namespace MinervaOrder.Intuitionistic.NameFrame

open NameConstraints

universe u v

structure World (N : Type u) where
  knowledge : NameConstraints.World N

instance (N : Type u) : Preorder (World N) where
  le W V := W.knowledge.Refines V.knowledge
  le_refl W := W.knowledge.refines_refl
  le_trans _ _ _ := NameConstraints.World.Refines.trans

variable {N : Type u} {M : Type v}

theorem le_iff_refines (W V : World N) :
    W ≤ V ↔ W.knowledge.Refines V.knowledge := Iff.rfl

def model (N : Type u) : Model (World N) (Atom N) where
  valuation a := ⟨{W | Atom.Forces (OrderDual.ofDual W).knowledge a},
    fun _ _ extension ha => Atom.forces_mono extension ha⟩

theorem atom_iff (W : NameConstraints.World N) (a : Atom N) :
    (model N).Forces ⟨W⟩ (.atom a) ↔ Atom.Forces W a := Iff.rfl

def clauseFormula : Clause N → Formula (Atom N)
  | [] => .top
  | a :: c => .and (.atom a) (clauseFormula c)

def guardFormula : Guard N → Formula (Atom N)
  | [] => .bot
  | c :: g => .or (clauseFormula c) (guardFormula g)

theorem clauseFormula_positive (c : Clause N) : (clauseFormula c).Positive := by
  induction c with
  | nil => exact .top
  | cons a c ih => exact .and (.atom a) ih

theorem guardFormula_positive (g : Guard N) : (guardFormula g).Positive := by
  induction g with
  | nil => exact .bot
  | cons c g ih => exact .or (clauseFormula_positive c) ih

theorem forces_clauseFormula (W : NameConstraints.World N) (c : Clause N) :
    (model N).Forces ⟨W⟩ (clauseFormula c) ↔ Clause.Forces W c := by
  induction c with
  | nil => exact iff_of_true ((model N).forces_top ⟨W⟩) (by simp [Clause.Forces])
  | cons a c ih =>
    change (Atom.Forces W a ∧ (model N).Forces ⟨W⟩ (clauseFormula c)) ↔ _
    rw [ih]
    simp only [Clause.Forces, List.mem_cons, forall_eq_or_imp]

theorem forces_guardFormula (W : NameConstraints.World N) (g : Guard N) :
    (model N).Forces ⟨W⟩ (guardFormula g) ↔ Guard.Forces W g := by
  induction g with
  | nil => simp [guardFormula, Model.Forces, Guard.Forces]
  | cons c g ih =>
    change ((model N).Forces ⟨W⟩ (clauseFormula c) ∨
      (model N).Forces ⟨W⟩ (guardFormula g)) ↔ _
    rw [forces_clauseFormula, ih]
    simp only [Guard.Forces, List.mem_cons, exists_eq_or_imp]

theorem clauseFormula_map (c : Clause N) (f : N → M) :
    clauseFormula (c.map (Atom.map f)) = (clauseFormula c).map (Atom.map f) := by
  induction c <;> simp_all [clauseFormula, Formula.map, Formula.top]

theorem guardFormula_map (g : Guard N) (f : N → M) :
    guardFormula (Guard.map f g) = (guardFormula g).map (Atom.map f) := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    simpa only [Guard.map, List.map_cons, guardFormula, Formula.map,
      clauseFormula_map] using congrArg (Formula.or ((clauseFormula c).map (Atom.map f))) ih

def restrict (f : N → M) : World M →o World N where
  toFun W := ⟨W.knowledge.pullback f⟩
  monotone' _ _ h := h.pullback f

theorem forces_map_positive_iff (W : World M) (f : N → M)
    {φ : Formula (Atom N)} (positive : φ.Positive) :
    (model M).Forces W (φ.map (Atom.map f)) ↔ (model N).Forces (restrict f W) φ :=
  (model M).forces_map_positive_iff (model N) (Atom.map f) positive W (restrict f W)
    (Atom.forces_map W.knowledge f)

theorem restrict_upLift (f : N → M) : ResidualReindexing.UpLift (restrict f) := by
  intro W V h
  obtain ⟨U, hWU, hUV⟩ := W.knowledge.exists_refinement_pullback V.knowledge f h
  exact ⟨⟨U⟩, hWU, by cases V; exact congrArg World.mk hUV⟩

theorem forces_map_iff (W : World M) (f : N → M) (φ : Formula (Atom N)) :
    (model M).Forces W (φ.map (Atom.map f)) ↔ (model N).Forces (restrict f W) φ := by
  rw [(model M).forces_map]
  have models : (model M).reindexAtoms (Atom.map f) = (model N).pullback (restrict f) := by
    unfold Model.reindexAtoms Model.pullback
    congr 1
    funext a
    cases a <;> rfl
  rw [models]
  exact (model N).forces_pullback_iff (restrict f) (restrict_upLift f) φ W

end MinervaOrder.Intuitionistic.NameFrame

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.le_iff_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.le_iff_refines

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.atom_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.atom_iff

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.clauseFormula_positive' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.clauseFormula_positive

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.guardFormula_positive' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.guardFormula_positive

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.forces_clauseFormula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.forces_clauseFormula

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.forces_guardFormula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.forces_guardFormula

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.clauseFormula_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.clauseFormula_map

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.guardFormula_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.guardFormula_map

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.forces_map_positive_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.forces_map_positive_iff

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.restrict_upLift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.restrict_upLift

/-- info: 'MinervaOrder.Intuitionistic.NameFrame.forces_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameFrame.forces_map_iff
