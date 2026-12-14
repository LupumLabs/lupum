import Minerva.Process.Cubes.Exhibits
import Mathlib.Tactic.FinCases

/-! # Vector systems: the forward cube axiom does not give cones

`collinear`: four one-step threads with `0100`, `0010`, `1010`, `0110` and `0101` illegal, the
feasible sets of the shelling antimatroid of four points on a line, in the order 0, 1, 2, 3.
`collinear_forward`: the forward cube axiom holds (`ForwardCube`; a finite check over the box,
`decide +kernel`). `collinear_not_cone`: the ending cubes of the class of `0123` have no apex
(`Cone` fails), so `I2Local_of_cone` does not reach the forward case.

At the full target `1111` the legal cubes are the four steps and the squares `{0, 1}`, `{1, 2}`,
`{2, 3}`: a path. The run `0123` ends with `{2, 3}` and, by five flips through `0132, 0312, 3012,
3021`, with `{0, 1}` (as `3201`). An apex `i` would make `insert i {2, 3}` or `insert i {0, 1}` a
legal cube at `1111`; none of `{0, 2, 3}`, `{1, 2, 3}`, `{0, 1, 2}`, `{0, 1, 3}` is. The Boolean
checkers are those of `Exhibits`. -/

namespace Minerva.Process.Cubes

open Relation

/-- Four one-step threads, four collinear points: the forward axiom holds, the ends of the full
class are a path, not a cone. -/
def collinear : VSys (Fin 4) :=
  box [![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]]

/-- The forward cube axiom on the box `1111`, at every vector of the box. -/
private theorem collinear_forward_check : ∀ s : Finset (Fin 4), ∀ a b c : Fin 4,
    a ≠ b → b ≠ c → a ≠ c →
    (∀ A ∈ ({a, b, c} : Finset (Fin 4)).powerset, A ≠ {a, c} →
      legalB [![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]]
        (up (up (fun _ => 0) s) A) = true) →
    legalB [![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]]
      (up (up (fun _ => 0) s) {a, c}) = true := by
  decide +kernel

theorem collinear_forward : ForwardCube collinear := by
  intro x _ a b c hab hbc hac hA
  have hx : ∀ i, x i ≤ 1 := by
    have := (hA ∅ (Finset.empty_subset _) (Finset.insert_ne_empty _ _).symm).1
    simpa [up] using this
  obtain ⟨s, rfl⟩ : ∃ s, x = up (fun _ => 0) s := by
    refine ⟨Finset.univ.filter fun i => x i = 1, funext fun i => ?_⟩
    have := hx i
    simp only [up, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  exact (legalB_iff _ _).mp (collinear_forward_check s a b c hab hbc hac fun A hA' hne =>
    (legalB_iff _ _).mpr (hA A (Finset.mem_powerset.mp hA') hne))

/-- The run `0123` ends with `{2, 3}` and with `{0, 1}`; no step joins both to a legal cube. -/
theorem collinear_not_cone : ¬ Cone collinear := by
  intro h
  have hr : IsRun collinear [0, 1, 2, 3] := (runB_iff _ _).mp (by decide +kernel)
  obtain ⟨i, hi⟩ := h _ hr (List.cons_ne_nil _ _)
  have e23 : EndsWith collinear [0, 1, 2, 3] {2, 3} :=
    ⟨(cube_box_iff _ _ _).mpr (by decide +kernel), [0, 1], [2, 3], by decide, by decide, .refl⟩
  have e01 : EndsWith collinear [0, 1, 2, 3] {0, 1} :=
    ⟨(cube_box_iff _ _ _).mpr (by decide +kernel), [3, 2], [0, 1], by decide, by decide,
      flips_of_reach _ _ _ 5 (by decide +kernel)⟩
  fin_cases i
  · exact absurd ((cube_box_iff _ _ _).mp (hi _ e23).1) (by decide +kernel)
  · exact absurd ((cube_box_iff _ _ _).mp (hi _ e23).1) (by decide +kernel)
  · exact absurd ((cube_box_iff _ _ _).mp (hi _ e01).1) (by decide +kernel)
  · exact absurd ((cube_box_iff _ _ _).mp (hi _ e01).1) (by decide +kernel)

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.collinear_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.collinear_forward

/-- info: 'Minerva.Process.Cubes.collinear_not_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.collinear_not_cone
