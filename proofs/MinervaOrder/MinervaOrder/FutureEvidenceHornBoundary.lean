import MinervaOrder.FutureEvidenceTope
import Mathlib.CategoryTheory.Category.Preorder

/-!
# A directed inner horn is not a world tope

Pairs are ordered as `(t, s)`. The three-point sample uses `s ≤ t` for the triangle and
`s = 0 ∨ t = 2` for its inner horn. Coordinate order models future world arrows.
This tests a proposed identification of shape constraints with causal topes;
it does not equip the world category with a simplicial structure.
-/

namespace MinervaOrder.FutureEvidence.HornBoundary

open CategoryTheory

/-- Endpoints alone cannot distinguish the horn from the triangle. -/
theorem two_point_vertices_in_horn :
    ∀ p : Fin 2 × Fin 2, p.2 ≤ p.1 → p.2 = 0 ∨ p.1 = 1 := by decide

abbrev Point := {p : Fin 3 × Fin 3 // p.2 ≤ p.1}

def origin : Point := ⟨(0, 0), by decide⟩

def diagonal : Point := ⟨(1, 1), by decide⟩

def horn (p : Point) : Prop := p.val.2 = 0 ∨ p.val.1 = 2

theorem origin_in_horn : horn origin := Or.inl rfl

theorem diagonal_not_in_horn : ¬ horn diagonal := by
  change ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2)
  decide

theorem origin_le (p : Point) : origin ≤ p :=
  ⟨Fin.zero_le _, Fin.zero_le _⟩

/-- Upward closure of this horn already contains the whole sampled triangle. -/
theorem containing_horn_is_top (T : Tope Point)
    (contains : ∀ p, horn p → T.holds p) : T = Tope.top Point := by
  apply Tope.ext
  intro p
  exact ⟨fun _ => trivial,
    fun _ => T.up (homOfLE (origin_le p)) (contains origin origin_in_horn)⟩

theorem no_world_tope : ¬ ∃ T : Tope Point, ∀ p, T.holds p ↔ horn p := by
  rintro ⟨T, represents⟩
  have at_origin := (represents origin).mpr origin_in_horn
  have at_diagonal := T.up (homOfLE (origin_le diagonal)) at_origin
  exact diagonal_not_in_horn ((represents diagonal).mp at_diagonal)

end MinervaOrder.FutureEvidence.HornBoundary

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.Point' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.Point

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.origin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.origin

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.diagonal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.diagonal

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.horn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.horn

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.origin_in_horn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.origin_in_horn

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.diagonal_not_in_horn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.diagonal_not_in_horn

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.origin_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.origin_le

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.containing_horn_is_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.containing_horn_is_top

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.no_world_tope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.no_world_tope

/-- info: 'MinervaOrder.FutureEvidence.HornBoundary.two_point_vertices_in_horn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HornBoundary.two_point_vertices_in_horn
