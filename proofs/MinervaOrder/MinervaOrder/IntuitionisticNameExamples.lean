import MinervaOrder.IntuitionisticNames
import MinervaOrder.NameConstraintExamples

/-!
# Name forgetting and its realization boundary

Hidden aliases and distinctions survive new retained equalities. Unrestricted
world lifting does not imply lifting among worlds realizable in two values.
-/

namespace MinervaOrder.Intuitionistic.NameExamples

open NameConstraints NameConstraints.Examples Name

private def select (b : Bool) : Name := if b then z else x

private def expand : Option Name → Name
  | none => x
  | some a => a

private def aliasedWorld : NameConstraints.World (Option Name) := xyWorld.pullback expand

private def merged : NameConstraints.World Bool := NameConstraints.World.realized (fun _ => ())

private theorem merge_refines :
    (aliasedWorld.pullback (some ∘ select)).Refines merged := by
  constructor
  · intro a b _
    rfl
  · intro a b h
    cases a <;> cases b <;>
      simp [aliasedWorld, NameConstraints.World.pullback, expand, select, xyWorld] at h

private def mergedFull : NameConstraints.World (Option Name) :=
  aliasedWorld.extend merged (some ∘ select) merge_refines

theorem hidden_alias_and_distinction :
    aliasedWorld.Refines mergedFull ∧
    mergedFull.pullback (some ∘ select) = merged ∧
    mergedFull.same none (some z) ∧ mergedFull.apart (some y) (some z) := by
  have old := aliasedWorld.refines_extend merged (some ∘ select) merge_refines
  have retained := aliasedWorld.pullback_extend merged (some ∘ select) merge_refines
  have hxz : mergedFull.same (some x) (some z) := by
    have h : (mergedFull.pullback (some ∘ select)).same false true := by
      rw [show mergedFull.pullback (some ∘ select) = merged from retained]
      rfl
    exact h
  have halias : mergedFull.same none (some z) :=
    mergedFull.equivalence.trans (old.1 (show aliasedWorld.same none (some x) from rfl)) hxz
  refine ⟨old, retained, halias, ?_⟩
  exact mergedFull.apart_congr (mergedFull.equivalence.refl _) halias
    (old.2 (show aliasedWorld.apart (some y) none from Or.inr ⟨rfl, rfl⟩))

private def fiber (a : Name) : Bool := decide (a = z)

theorem noninjective_map_lifts :
    ¬Function.Injective fiber ∧
    ∃ U : NameConstraints.World Bool,
      (NameConstraints.World.discrete Bool).Refines U ∧
      U.pullback fiber = NameConstraints.World.realized fiber ∧ U.apart false true := by
  have h : ((NameConstraints.World.discrete Bool).pullback fiber).Refines
      (NameConstraints.World.realized fiber) := ⟨fun _ _ h => h, fun _ _ h => h.elim⟩
  obtain ⟨U, old, retained⟩ := (NameConstraints.World.discrete Bool).exists_refinement_pullback
    (NameConstraints.World.realized fiber) fiber h
  refine ⟨?_, U, old, retained, ?_⟩
  · intro injective
    have bad : x = y := injective rfl
    cases bad
  · have distinct : (U.pullback fiber).apart x z := by
      rw [retained]
      exact Bool.false_ne_true
    exact distinct

theorem incompatible_alias_rejected (W : NameConstraints.World Unit) :
    ¬(W.pullback (fun _ : Bool => ())).Refines (NameConstraints.World.discrete Bool) := by
  intro h
  have bad : (NameConstraints.World.discrete Bool).same false true := h.1 (W.equivalence.refl ())
  exact Bool.false_ne_true bad

theorem empty_vocabulary (W : NameFrame.World Name) (φ : Formula (Atom Empty)) :
    (NameFrame.model Name).Forces W (φ.map (Atom.map Empty.elim)) ↔
      (NameFrame.model Empty).Forces (NameFrame.restrict Empty.elim W) φ :=
  NameFrame.forces_map_iff W Empty.elim φ

theorem empty_guards (W : NameConstraints.World Empty) :
    (NameFrame.model Empty).Forces ⟨W⟩ (NameFrame.guardFormula [[]]) ∧
    ¬(NameFrame.model Empty).Forces ⟨W⟩ (NameFrame.guardFormula []) :=
  ⟨(NameFrame.forces_guardFormula W [[]]).mpr (Guard.forces_true W),
    fun h => Guard.not_forces_false W ((NameFrame.forces_guardFormula W []).mp h)⟩

theorem nested_implication (W : NameFrame.World Name) :
    (NameFrame.model Name).Forces W
      ((Formula.imp (.atom (.equal false true))
        (Formula.neg (.atom (.distinct false true)))).map (Atom.map select)) ↔
    (NameFrame.model Bool).Forces (NameFrame.restrict select W)
      (.imp (.atom (.equal false true)) (.neg (.atom (.distinct false true)))) :=
  NameFrame.forces_map_iff W select _

private def starWorld : NameConstraints.World Name where
  same := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  apart a b := (a = z ∧ b ≠ z) ∨ (a ≠ z ∧ b = z)
  apart_symm := by
    rintro a b (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact .inr ⟨hb, ha⟩
    · exact .inl ⟨hb, ha⟩
  apart_irrefl := by rintro a (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> contradiction
  apart_congr := by rintro a a' b b' rfl rfl h; exact h

private def endpoints (b : Bool) : Name := if b then y else x

private def separated : NameConstraints.World Bool := NameConstraints.World.realized id

private theorem separated_refines : (starWorld.pullback endpoints).Refines separated := by
  constructor
  · intro a b h
    cases a <;> cases b <;>
      simp_all [NameConstraints.World.pullback, starWorld, endpoints,
        separated, NameConstraints.World.realized]
  · intro a b h
    cases a <;> cases b <;>
      simp [NameConstraints.World.pullback, starWorld, endpoints] at h

theorem two_value_obstruction :
    Function.Injective endpoints ∧
    (∃ value : Name → Bool, starWorld.Refines (NameConstraints.World.realized value)) ∧
    (starWorld.pullback endpoints).Refines separated ∧
    (∃ value : Bool → Bool, separated.Refines (NameConstraints.World.realized value)) ∧
    ¬∃ U : NameConstraints.World Name,
      starWorld.Refines U ∧ U.pullback endpoints = separated ∧
      ∃ value : Name → Bool, U.Refines (NameConstraints.World.realized value) := by
  refine ⟨?_, ⟨fun n => decide (n = z), ?_⟩, separated_refines,
    ⟨id, separated.refines_refl⟩, ?_⟩
  · intro a b h
    cases a <;> cases b <;> simp_all [endpoints]
  · constructor
    · rintro a b rfl
      rfl
    · intro a b h
      cases a <;> cases b <;>
        simp_all [starWorld, NameConstraints.World.realized]
  · rintro ⟨U, old, retained, value, realized⟩
    have hxy : U.apart x y := by
      have h : (U.pullback endpoints).apart false true := by
        rw [retained]
        exact Bool.false_ne_true
      exact h
    have hxz : U.apart x z := old.2 (Or.inr ⟨by decide, rfl⟩)
    have hyz : U.apart y z := old.2 (Or.inr ⟨by decide, rfl⟩)
    have hxy' : value x ≠ value y := realized.2 hxy
    have hxz' : value x ≠ value z := realized.2 hxz
    have hyz' : value y ≠ value z := realized.2 hyz
    cases hx : value x <;> cases hy : value y <;> cases hz : value z <;> simp_all

end MinervaOrder.Intuitionistic.NameExamples

/-- info: 'MinervaOrder.Intuitionistic.NameExamples.hidden_alias_and_distinction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameExamples.hidden_alias_and_distinction

/-- info: 'MinervaOrder.Intuitionistic.NameExamples.noninjective_map_lifts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameExamples.noninjective_map_lifts

/-- info: 'MinervaOrder.Intuitionistic.NameExamples.incompatible_alias_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameExamples.incompatible_alias_rejected

/-- info: 'MinervaOrder.Intuitionistic.NameExamples.empty_vocabulary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameExamples.empty_vocabulary

/-- info: 'MinervaOrder.Intuitionistic.NameExamples.empty_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameExamples.empty_guards

/-- info: 'MinervaOrder.Intuitionistic.NameExamples.nested_implication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameExamples.nested_implication

/-- info: 'MinervaOrder.Intuitionistic.NameExamples.two_value_obstruction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.NameExamples.two_value_obstruction
