import MinervaOrder.IntuitionisticTransport
import MinervaOrder.IntuitionisticDeduction
import MinervaOrder.IntuitionisticSpine
import Mathlib.Data.Bool.Basic

/-!
# Worlds that distinguish forcing from current truth

The root may force neither an atom nor its negation. A longer chain exposes
the missing future in an immediate-successor check. A singleton recovers the
pointwise interpretation for the whole formula language.
-/

namespace MinervaOrder.Intuitionistic.Examples

abbrev p : Formula Unit := .atom ()

def delayed : Model Bool Unit where
  valuation _ := LowerSet.Iic (OrderDual.toDual true)

def root : PointedModel Bool Unit := ⟨delayed, false⟩

theorem root_not_atom : ¬root.model.Forces root.world p := by
  change ¬true ≤ false
  decide

theorem future_atom : delayed.Forces true p := by
  change true ≤ true
  exact le_rfl

theorem no_negation (w : Bool) : ¬delayed.Forces w p.neg := by
  intro h
  exact h true (by cases w <;> decide) future_atom

theorem root_undecided : ¬delayed.Forces false p ∧ ¬delayed.Forces false p.neg :=
  ⟨root_not_atom, no_negation false⟩

theorem excluded_middle_fails : ¬delayed.Forces false (.or p p.neg) := by
  intro h
  exact h.elim root_not_atom (no_negation false)

theorem double_negation_holds (w : Bool) : delayed.Forces w p.neg.neg :=
  fun v _ => no_negation v

theorem double_negation_elimination_fails :
    ¬delayed.Forces false (.imp p.neg.neg p) := by
  intro h
  exact root_not_atom (delayed.modus_ponens h (double_negation_holds false))

def later : Model (Fin 3) Unit where
  valuation _ := LowerSet.Iic (OrderDual.toDual 2)

def next (w v : Fin 3) : Prop := v.val = w.val + 1

theorem immediate_checks_miss_negation :
    (¬later.Forces 0 p) ∧ (∀ v, next 0 v → ¬later.Forces v p) ∧
      ¬later.Forces 0 p.neg := by
  constructor
  · change ¬(2 : Fin 3) ≤ 0
    decide
  constructor
  · intro v hv
    change v.val = 1 at hv
    change ¬(2 : Fin 3) ≤ v
    omega
  · intro h
    exact h 2 (by decide) (show (2 : Fin 3) ≤ 2 from le_rfl)

def singleton {Atom : Type*} (truth : Atom → Prop) : Model Unit Atom where
  valuation a := ⟨{_w | truth a}, fun _ _ _ h => h⟩

def pointwise {Atom : Type*} (truth : Atom → Prop) : Formula Atom → Prop
  | .atom a => truth a
  | .bot => False
  | .and φ ψ => pointwise truth φ ∧ pointwise truth ψ
  | .or φ ψ => pointwise truth φ ∨ pointwise truth ψ
  | .imp φ ψ => pointwise truth φ → pointwise truth ψ

theorem singleton_iff_pointwise {Atom : Type*} (truth : Atom → Prop) (φ : Formula Atom) :
    (singleton truth).Forces () φ ↔ pointwise truth φ := by
  induction φ with
  | atom a => exact Iff.rfl
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr ihφ ihψ
  | or φ ψ ihφ ihψ => exact or_congr ihφ ihψ
  | imp φ ψ ihφ ihψ =>
    constructor
    · intro h ha
      exact ihψ.mp (h () le_rfl (ihφ.mpr ha))
    · intro h v _ ha
      cases v
      exact ihψ.mpr (h (ihφ.mp ha))

def omitFuture : Unit →o Bool where
  toFun _ := false
  monotone' _ _ _ := le_rfl

theorem omitted_future_reflects_order : ResidualReindexing.OrderReflecting omitFuture := by
  intro w v _
  cases w
  cases v
  exact le_rfl

theorem omitted_future_has_no_lift : ¬ResidualReindexing.UpLift omitFuture := by
  intro lifts
  obtain ⟨w, _, impossible⟩ := lifts (show omitFuture () ≤ true by decide)
  change false = true at impossible
  cases impossible

theorem omitted_future_changes_negation :
    (delayed.pullback omitFuture).Forces () p.neg ∧ ¬delayed.Forces false p.neg := by
  refine ⟨?_, no_negation false⟩
  intro v _ ha
  exact root_not_atom ha

def finalWorld : Unit →o Bool where
  toFun _ := true
  monotone' _ _ _ := le_rfl

theorem final_world_lifts : ResidualReindexing.UpLift finalWorld := by
  intro w v hv
  cases v with
  | false => exact False.elim ((show ¬true ≤ false by decide) hv)
  | true => exact ⟨w, le_rfl, rfl⟩

theorem final_world_preserves (φ : Formula Unit) :
    (delayed.pullback finalWorld).Forces () φ ↔ delayed.Forces true φ :=
  delayed.forces_pullback_iff finalWorld final_world_lifts φ ()

theorem excluded_middle_underivable : ¬Derives (∅ : Set (Formula Unit)) (.or p p.neg) := by
  intro derivation
  exact excluded_middle_fails (derivation.sound delayed false (by intro _ h; cases h))

theorem double_negation_elimination_underivable :
    ¬Derives (∅ : Set (Formula Unit)) (.imp p.neg.neg p) := by
  intro derivation
  exact double_negation_elimination_fails
    (derivation.sound delayed false (by intro _ h; cases h))

def cycle : Spine.LTS Bool Unit where
  step s _ t := t = !s

theorem cyclic_worlds_distinct :
    (⟨false⟩ : SpineFrame.World cycle) ≠ ⟨true⟩ := by
  intro equal
  have impossible := congrArg SpineFrame.World.state equal
  cases impossible

theorem cyclic_worlds_force_same {Atom : Type*} (M : Model (SpineFrame.World cycle) Atom)
    (φ : Formula Atom) : M.Forces ⟨false⟩ φ ↔ M.Forces ⟨true⟩ φ :=
  M.forces_iff_of_mutual φ
    (Relation.ReflTransGen.single ⟨(), rfl⟩) (Relation.ReflTransGen.single ⟨(), rfl⟩)

end MinervaOrder.Intuitionistic.Examples

/-- info: 'MinervaOrder.Intuitionistic.Examples.root_not_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.root_not_atom

/-- info: 'MinervaOrder.Intuitionistic.Examples.future_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.future_atom

/-- info: 'MinervaOrder.Intuitionistic.Examples.no_negation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.no_negation

/-- info: 'MinervaOrder.Intuitionistic.Examples.root_undecided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.root_undecided

/-- info: 'MinervaOrder.Intuitionistic.Examples.excluded_middle_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.excluded_middle_fails

/-- info: 'MinervaOrder.Intuitionistic.Examples.double_negation_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.double_negation_holds

/-- info: 'MinervaOrder.Intuitionistic.Examples.double_negation_elimination_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.double_negation_elimination_fails

/-- info: 'MinervaOrder.Intuitionistic.Examples.immediate_checks_miss_negation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.immediate_checks_miss_negation

/-- info: 'MinervaOrder.Intuitionistic.Examples.singleton_iff_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.singleton_iff_pointwise

/-- info: 'MinervaOrder.Intuitionistic.Examples.omitted_future_reflects_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.omitted_future_reflects_order

/-- info: 'MinervaOrder.Intuitionistic.Examples.omitted_future_has_no_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.omitted_future_has_no_lift

/-- info: 'MinervaOrder.Intuitionistic.Examples.omitted_future_changes_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.omitted_future_changes_negation

/-- info: 'MinervaOrder.Intuitionistic.Examples.final_world_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.final_world_lifts

/-- info: 'MinervaOrder.Intuitionistic.Examples.final_world_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.final_world_preserves

/-- info: 'MinervaOrder.Intuitionistic.Examples.excluded_middle_underivable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.excluded_middle_underivable

/-- info: 'MinervaOrder.Intuitionistic.Examples.double_negation_elimination_underivable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.double_negation_elimination_underivable

/-- info: 'MinervaOrder.Intuitionistic.Examples.cyclic_worlds_distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.cyclic_worlds_distinct

/-- info: 'MinervaOrder.Intuitionistic.Examples.cyclic_worlds_force_same' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Examples.cyclic_worlds_force_same
