import MinervaOrder.NameConstraints

/-!
# Partial-world separators

Total realizations can cover a disjunction that a partial world cannot force.
Identifying a distinguished pair destroys the admitted domain, not a past fact.
-/

namespace MinervaOrder.NameConstraints.Examples

inductive Name | x | y | z
  deriving DecidableEq, Repr

open Name

def xyWorld : World Name where
  same := Eq
  equivalence := ⟨Eq.refl, Eq.symm, Eq.trans⟩
  apart a b := (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  apart_symm := by intro a b h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  apart_irrefl := by intro a h; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
  apart_congr := by rintro _ _ _ _ rfl rfl h; exact h

def assumption : Guard Name := [[.distinct x y]]
def disjunction : Guard Name := [[.distinct x z], [.distinct y z]]

theorem partial_forces_assumption : Guard.Forces xyWorld assumption := by
  simp [Guard.Forces, Clause.Forces, Atom.Forces, assumption, xyWorld]

theorem partial_rejects_disjunction : ¬Guard.Forces xyWorld disjunction := by
  simp [Guard.Forces, Clause.Forces, Atom.Forces, disjunction, xyWorld]

theorem total_covers_disjunction (W : World Name) (total : W.Total)
    (h : Guard.Forces W assumption) : Guard.Forces W disjunction := by
  have hxy : W.apart x y := by
    simpa [Guard.Forces, Clause.Forces, Atom.Forces, assumption] using h
  have hz : W.apart x z ∨ W.apart y z := by
    rcases total x z with hxz | hxz
    · exact Or.inr (W.apart_symm (W.apart_congr hxz (W.equivalence.refl y) hxy))
    · exact Or.inl hxz
  simpa [Guard.Forces, Clause.Forces, Atom.Forces, disjunction] using hz

theorem total_checks_insufficient : ¬Guard.Covers assumption disjunction := by
  intro h
  exact partial_rejects_disjunction (h xyWorld partial_forces_assumption)

theorem refinement_enables_branch :
    xyWorld.Refines (World.realized (fun n : Name => n)) ∧
      ¬Guard.Forces xyWorld [[.distinct x z]] ∧
      Guard.Forces (World.realized (fun n : Name => n)) [[.distinct x z]] := by
  refine ⟨⟨fun _ _ h => h, ?_⟩, ?_, ?_⟩
  · intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [World.realized]
  · simp [Guard.Forces, Clause.Forces, Atom.Forces, xyWorld]
  · simp [Guard.Forces, Clause.Forces, Atom.Forces, World.realized]

theorem identification_has_no_world :
    ¬∃ W, Guard.Forces W (Guard.map (fun _ : Name => ()) assumption) := by
  rintro ⟨W, h⟩
  have hself : W.apart () () := by
    simpa [Guard.Forces, Clause.Forces, Atom.Forces, Guard.map, Atom.map, assumption] using h
  exact W.apart_irrefl () hself

theorem inconsistent_clause_has_no_world :
    ¬∃ W : World Name, Clause.Forces W [.equal x y, .equal y z, .distinct x z] := by
  rintro ⟨W, h⟩
  have hxy : W.same x y := h (.equal x y) (by simp)
  have hyz : W.same y z := h (.equal y z) (by simp)
  have hxz : W.apart x z := h (.distinct x z) (by simp)
  exact W.apart_not_same hxz (W.equivalence.trans hxy hyz)

theorem chained_equalities_cover :
    Guard.Covers [[.equal x y, .equal y z]] [[.equal x z]] := by
  intro W h
  obtain ⟨hxy, hyz⟩ : W.same x y ∧ W.same y z := by
    simpa [Guard.Forces, Clause.Forces, Atom.Forces] using h
  simpa [Guard.Forces, Clause.Forces, Atom.Forces] using W.equivalence.trans hxy hyz

end MinervaOrder.NameConstraints.Examples

/-- info: 'MinervaOrder.NameConstraints.Examples.partial_forces_assumption' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.partial_forces_assumption

/-- info: 'MinervaOrder.NameConstraints.Examples.partial_rejects_disjunction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.partial_rejects_disjunction

/-- info: 'MinervaOrder.NameConstraints.Examples.total_covers_disjunction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.total_covers_disjunction

/-- info: 'MinervaOrder.NameConstraints.Examples.total_checks_insufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.total_checks_insufficient

/-- info: 'MinervaOrder.NameConstraints.Examples.refinement_enables_branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.refinement_enables_branch

/-- info: 'MinervaOrder.NameConstraints.Examples.identification_has_no_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.identification_has_no_world

/-- info: 'MinervaOrder.NameConstraints.Examples.inconsistent_clause_has_no_world' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.inconsistent_clause_has_no_world

/-- info: 'MinervaOrder.NameConstraints.Examples.chained_equalities_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Examples.chained_equalities_cover
