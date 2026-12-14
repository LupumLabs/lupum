import Mathlib.Data.Fin.VecNotation
import Minerva.Experiments.CutLogic.DirectionBudget
import Minerva.Experiments.CutLogic.LocalTiles

/-! the eight-point Y distinguishes a grid presentation from directions on its labels. -/

namespace Minerva.Experiments.CutLogic.Y

open MinervaOrder.FloorFamily

/-- The principal lower ideals of Y, in the order r, a, b, z, e, c, d, t. -/
def frame : Family (Fin 8) :=
  {{0}, {0, 1}, {0, 2}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}, {0, 1, 5}, {0, 2, 6}, Finset.univ}

abbrev World := Feasible frame

private def r : World := ⟨{0}, by decide⟩
private def a : World := ⟨{0, 1}, by decide⟩
private def b : World := ⟨{0, 2}, by decide⟩
private def z : World := ⟨{0, 1, 2, 3}, by decide⟩
private def e : World := ⟨{0, 1, 2, 3, 4}, by decide⟩
private def c : World := ⟨{0, 1, 5}, by decide⟩
private def d : World := ⟨{0, 2, 6}, by decide⟩
private def t : World := ⟨Finset.univ, by decide⟩

abbrev Grid := Fin 4 × Fin 4

private instance (x y : Grid) : Decidable (x ⋖ y) :=
  haveI : DecidableRel (α := Grid) (· < ·) := decidableLTOfDecidableLE
  decidable_of_iff (x < y ∧ ∀ w, x < w → ¬w < y) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Rows follow increasing second coordinates, columns increasing first coordinates. -/
def label (cell : Grid) : World :=
  (![![r, b, b, d], ![a, z, z, t], ![a, z, e, t], ![c, t, t, t]] : Fin 4 → Fin 4 → World)
    cell.2 cell.1

theorem image : IsImage Grid World := by
  have checked : LocalCoverCheck label := by decide
  exact checked.isImage ⟨(0, 0), by decide⟩

private theorem direction_hits_cover (D : Directions 2 World) {x y : World} (edge : x ⋖ y) :
    ∃ i, D.step x i = y := by
  obtain ⟨i, up, under⟩ := D.exit edge.lt
  exact ⟨i, (edge.eq_or_eq up.le under).resolve_left (fun same => up.ne same.symm)⟩

/-- The two maximal occurrences of z reach e along different axes. At z itself,
monotonicity would instead force both directions past e. -/
theorem no_directions : ¬Nonempty (Directions 2 World) := by
  rintro ⟨D⟩
  have two : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j := by decide
  have ra : r ⋖ a := by decide
  have rb : r ⋖ b := by decide
  have az : a ≤ z := by decide
  have bz : b ≤ z := by decide
  obtain ⟨i, reachesA⟩ := direction_hits_cover D ra
  obtain ⟨j, reachesB⟩ := direction_hits_cover D rb
  have distinct : i ≠ j := by
    intro same
    rw [same] at reachesA
    exact (show a ≠ b by decide) (reachesA.symm.trans reachesB)
  obtain ⟨k, reachesC⟩ := direction_hits_cover D (show a ⋖ c by decide)
  obtain ⟨l, reachesD⟩ := direction_hits_cover D (show b ⋖ d by decide)
  have stepC : D.step a i = c := by
    rcases two i j k distinct with same | same
    · simpa only [same] using reachesC
    · have above := D.mono ra.le j
      rw [reachesB, ← same, reachesC] at above
      exact ((show ¬b ≤ c by decide) above).elim
  have stepD : D.step b j = d := by
    rcases two i j l distinct with same | same
    · have above := D.mono rb.le i
      rw [reachesA, ← same, reachesD] at above
      exact ((show ¬a ≤ d by decide) above).elim
    · simpa only [same] using reachesD
  obtain ⟨m, reachesE⟩ := direction_hits_cover D (show z ⋖ e by decide)
  rcases two i j m distinct with same | same
  · have above := D.mono az i
    rw [stepC, ← same, reachesE] at above
    exact (show ¬c ≤ e by decide) above
  · have above := D.mono bz j
    rw [stepD, ← same, reachesE] at above
    exact (show ¬d ≤ e by decide) above

private def relabel (cell : Grid) : World :=
  if cell = (2, 1) then e else label cell

/-- A one-cell change preserves monotonicity and surjectivity, but loses z
from the future of the occurrence of b at (2, 0). -/
theorem monotone_surjection_without_local_cover :
    Monotone relabel ∧ Function.Surjective relabel ∧ ¬LocalCoverCheck relabel := by
  refine ⟨?_, ?_, ?_⟩
  · have order : ∀ x y : Grid, x ≤ y → relabel x ≤ relabel y := by decide
    exact fun _ _ => order _ _
  · change ∀ q : World, ∃ cell : Grid, relabel cell = q
    decide
  · have missing : ¬∃ cell : Grid, (2, 0) ⋖ cell ∧ relabel cell ≤ z := by decide
    exact fun checked => missing (checked.2 (2, 0) z (show relabel (2, 0) ⋖ z by decide))

end Minerva.Experiments.CutLogic.Y

/-- info: 'Minerva.Experiments.CutLogic.Y.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Y.image
/-- info: 'Minerva.Experiments.CutLogic.Y.no_directions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Y.no_directions
/-- info: 'Minerva.Experiments.CutLogic.Y.monotone_surjection_without_local_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Y.monotone_surjection_without_local_cover
