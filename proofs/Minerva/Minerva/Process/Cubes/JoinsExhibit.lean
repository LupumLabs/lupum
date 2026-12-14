import Minerva.Process.Cubes.Joins
import Minerva.Process.Cubes.Exhibits
import Mathlib.Tactic.FinCases

/-! # Vector systems: a diamond without least common extensions, kernel-checked

`diamondBox` (`1100` illegal in the box `1111`) satisfies the top-filling axiom
(`diamondBox_cubeAxiom`) and has every pair graph chordal (`diamondBox_chordal`), and two classes
with a common extension need not have a least one (`diamondBox_not_hasJoins`). Its pair graph at
the origin is a diamond: `0` and `1` are not adjacent, and both are adjacent to `2` and `3`, which
are adjacent. So `DiamondFree` cannot be dropped from `hasJoins_of_block`.

* Top-filling: the only illegal vector `1100` has a zero among any three threads
  (`box_cubeAxiom` of `Exhibits`).
* Chordal: an injective cycle on four threads has length four, with the two diagonals as its
  non-edges. Two available first steps `a ≠ b` that are not adjacent at a legal `x` have
  `x + e a + e b` with every entry at most one, so it is `1100`. If both diagonals were
  non-edges, `vec [c 0, c 2] = vec [c 1, c 3]`, against injectivity.
* No least common extension: `[2, 0, 1]` and `[3, 0, 1]` are runs extending `[0]` and `[1]` up to
  flips. A least common extension `l` has `vec l` at least `1000` and `0100` and at most `1110`
  and `1101` (flips keep vectors), so `vec l = 1100`; but `l` is a prefix of a run joined to
  `[2, 0, 1]`, so `vec l` is legal. -/

namespace Minerva.Process.Cubes

open Relation

/-- `1100` illegal: top-filling and chordal; the pair graph at the origin is a diamond. -/
def diamondBox : VSys (Fin 4) := box [![1, 1, 0, 0]]

private theorem diamondBox_legal_iff (x : Fin 4 → ℕ) :
    diamondBox.legal x ↔ (∀ i, x i ≤ 1) ∧ x ≠ ![1, 1, 0, 0] := by
  simp [diamondBox, box]

/-! ## Top-filling -/

theorem diamondBox_cubeAxiom : CubeAxiom diamondBox :=
  box_cubeAxiom _ (by decide)

/-! ## Chordal -/

/-- Two available first steps that are not adjacent reach `1100`. -/
private theorem diamondBox_nonadj {x : Fin 4 → ℕ} {a b : Fin 4} (hab : a ≠ b)
    (ha : (diamondBox.shift x).legal (vec [a])) (hb : (diamondBox.shift x).legal (vec [b]))
    (hn : ¬ PairAdj (diamondBox.shift x) a b) : x + vec [a, b] = ![1, 1, 0, 0] := by
  by_contra hne
  apply hn
  refine ⟨hab, ha, hb, ?_⟩
  show diamondBox.legal (x + vec [a, b])
  rw [diamondBox_legal_iff]
  refine ⟨fun i => ?_, hne⟩
  have h1 := ((diamondBox_legal_iff _).mp ha).1 i
  have h2 := ((diamondBox_legal_iff _).mp hb).1 i
  simp only [Pi.add_apply, vec, List.count_cons, List.count_nil, beq_iff_eq] at h1 h2 ⊢
  by_cases hia : a = i
  · have hbi : b ≠ i := fun e => hab (hia.trans e.symm)
    simp only [hia, hbi, if_true, if_false] at h1 h2 ⊢
    omega
  · by_cases hib : b = i
    · simp only [hia, hib, if_true, if_false] at h1 h2 ⊢
      omega
    · simp only [hia, hib, if_false] at h1 h2 ⊢
      omega

theorem diamondBox_chordal : Chordal diamondBox := by
  intro x _ n c hc hcyc
  obtain rfl : n = 0 := by
    have := Fintype.card_le_of_injective c hc
    simp only [Fintype.card_fin] at this
    omega
  by_cases h02 : PairAdj (diamondBox.shift x) (c 0) (c 2)
  · exact ⟨0, 2, by decide, by decide, by decide, h02⟩
  by_cases h13 : PairAdj (diamondBox.shift x) (c 1) (c 3)
  · exact ⟨1, 3, by decide, by decide, by decide, h13⟩
  exfalso
  have e02 := diamondBox_nonadj (hc.ne (by decide)) (hcyc 0).2.1 (hcyc 2).2.1 h02
  have e13 := diamondBox_nonadj (hc.ne (by decide)) (hcyc 1).2.1 (hcyc 3).2.1 h13
  have h10 : c 1 ≠ c 0 := hc.ne (by decide)
  have h30 : c 3 ≠ c 0 := hc.ne (by decide)
  have := congrFun (e02.trans e13.symm) (c 0)
  simp [vec, List.count_cons, h10, h30] at this

/-! ## No least common extension -/

/-- The first steps 0 and 1 have the common extensions `[2, 0, 1]` and `[3, 0, 1]` and no
least one: a least one would stop at `1100`. -/
theorem diamondBox_not_hasJoins : ¬ HasJoins diamondBox := by
  intro h
  have r021 : IsRun diamondBox [0, 2, 1] := (runB_iff _ _).mp (by decide +kernel)
  have r201 : IsRun diamondBox [2, 0, 1] := (runB_iff _ _).mp (by decide +kernel)
  have r120 : IsRun diamondBox [1, 2, 0] := (runB_iff _ _).mp (by decide +kernel)
  have r210 : IsRun diamondBox [2, 1, 0] := (runB_iff _ _).mp (by decide +kernel)
  have r031 : IsRun diamondBox [0, 3, 1] := (runB_iff _ _).mp (by decide +kernel)
  have r301 : IsRun diamondBox [3, 0, 1] := (runB_iff _ _).mp (by decide +kernel)
  have r130 : IsRun diamondBox [1, 3, 0] := (runB_iff _ _).mp (by decide +kernel)
  have r310 : IsRun diamondBox [3, 1, 0] := (runB_iff _ _).mp (by decide +kernel)
  have b0 : Below diamondBox [0] [2, 0, 1] :=
    ⟨[2, 1], ReflTransGen.single (Flip.mk [] [1] 0 2 (by decide) r021 r201)⟩
  have b1 : Below diamondBox [1] [2, 0, 1] :=
    ⟨[2, 0], (ReflTransGen.single (Flip.mk [] [0] 1 2 (by decide) r120 r210)).tail
      (Flip.mk [2] [] 1 0 (by decide) r210 r201)⟩
  have c0 : Below diamondBox [0] [3, 0, 1] :=
    ⟨[3, 1], ReflTransGen.single (Flip.mk [] [1] 0 3 (by decide) r031 r301)⟩
  have c1 : Below diamondBox [1] [3, 0, 1] :=
    ⟨[3, 0], (ReflTransGen.single (Flip.mk [] [0] 1 3 (by decide) r130 r310)).tail
      (Flip.mk [3] [] 1 0 (by decide) r310 r301)⟩
  obtain ⟨l, ⟨v0, h0⟩, ⟨v1, h1⟩, hl⟩ := h [2, 0, 1] [0] [1] r201 b0 b1
  obtain ⟨v2, h2⟩ := hl [2, 0, 1] r201 b0 b1
  obtain ⟨v3, h3⟩ := hl [3, 0, 1] r301 c0 c1
  have hvl : vec l = ![1, 1, 0, 0] := by
    have e0 := flips_vec h0
    have e1 := flips_vec h1
    have e2 := flips_vec h2
    have e3 := flips_vec h3
    rw [vec_append] at e0 e1 e2 e3
    funext i
    have a0 := congrFun e0 i
    have a1 := congrFun e1 i
    have a2 := congrFun e2 i
    have a3 := congrFun e3 i
    simp only [Pi.add_apply] at a0 a1 a2 a3
    fin_cases i <;> simp [vec] at a0 a1 a2 a3 ⊢ <;> omega
  have hr : IsRun diamondBox l :=
    isRun_of_prefix (flips_isRun r201 (flips_symm h2)) (List.prefix_append l v2)
  have := (diamondBox_legal_iff _).mp (isRun_legal hr)
  exact this.2 hvl

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.diamondBox_cubeAxiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.diamondBox_cubeAxiom

/-- info: 'Minerva.Process.Cubes.diamondBox_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.diamondBox_chordal

/-- info: 'Minerva.Process.Cubes.diamondBox_not_hasJoins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.diamondBox_not_hasJoins
