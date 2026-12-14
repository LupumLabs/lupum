import Mathlib.Data.Fintype.Card
import Mathlib.Order.Bounds.Defs

/-!
# Three child palettes for additive caps

, “An exact composition theorem for three proper child tables” and “The exact
two-cap boundary inside the recursive class,” associates a set of active global cap
colors to each child. A color can serve two of the children. A trade in the parent
table rules out serving all three. This module starts with that combinatorial premise
and computes the least palette that can meet the three demands.

The upper bound uses the report's consecutive blocks. Write the colors in order twice
and divide the first `a + b + c` positions into three blocks. Each block has distinct
colors because its length is at most the palette size. Every color has at most two
positions in the whole list. The lower bound counts the colors in the union and
intersection of the first two palettes.
-/

namespace Minerva.Experiments.AdditiveCapPalette

/-- The children receive exactly `a`, `b`, and `c` colors from `Fin k`, with no color
belonging to all three palettes. -/
def PaletteFits (a b c k : ℕ) : Prop :=
  ∃ A B C : Finset (Fin k),
    A.card = a ∧ B.card = b ∧ C.card = c ∧ Disjoint (A ∩ B) C

/-- The color at a position in two consecutive copies of the palette. -/
private def colorAt (k pos : ℕ) : ℕ :=
  if pos < k then pos else pos - k

private theorem position_cases (k pos : ℕ) :
    pos = colorAt k pos ∨ pos = colorAt k pos + k := by
  unfold colorAt
  split <;> omega

private def blockEmbedding (k start len : ℕ) (hLen : len ≤ k) (hEnd : start + len ≤ 2 * k) :
    Fin len ↪ Fin k where
  toFun i := ⟨colorAt k (start + i.val), by
    unfold colorAt
    split <;> omega⟩
  inj' i j hij := by
    apply Fin.ext
    have heq : colorAt k (start + i.val) = colorAt k (start + j.val) := congrArg Fin.val hij
    have hi := position_cases k (start + i.val)
    have hj := position_cases k (start + j.val)
    omega

/-- The `len` consecutive colors starting at position `start` in the doubled palette. -/
def cyclicBlock (k start len : ℕ) (hLen : len ≤ k) (hEnd : start + len ≤ 2 * k) :
    Finset (Fin k) :=
  Finset.univ.map (blockEmbedding k start len hLen hEnd)

theorem card_cyclicBlock (k start len : ℕ) (hLen : len ≤ k) (hEnd : start + len ≤ 2 * k) :
    (cyclicBlock k start len hLen hEnd).card = len := by
  simp [cyclicBlock]

private theorem position_of_mem {k start len : ℕ} {hLen : len ≤ k} {hEnd : start + len ≤ 2 * k}
    {i : Fin k} (hi : i ∈ cyclicBlock k start len hLen hEnd) :
    ∃ pos, start ≤ pos ∧ pos < start + len ∧ (pos = i.val ∨ pos = i.val + k) := by
  obtain ⟨j, _, hColor⟩ := Finset.mem_map.mp hi
  have hVal : colorAt k (start + j.val) = i.val := congrArg Fin.val hColor
  refine ⟨start + j.val, by omega, by omega, ?_⟩
  simpa only [hVal] using position_cases k (start + j.val)

/-- A palette exists exactly when each child fits individually and the three children
use at most twice the total number of colors. -/
theorem paletteFits_iff (a b c k : ℕ) :
    PaletteFits a b c k ↔ a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ a + b + c ≤ 2 * k := by
  constructor
  · rintro ⟨A, B, C, rfl, rfl, rfl, hDisjoint⟩
    refine ⟨card_finset_fin_le A, card_finset_fin_le B, card_finset_fin_le C, ?_⟩
    have hUnion := card_finset_fin_le (A ∪ B)
    have hCount := Finset.card_union_add_card_inter A B
    have hRest := card_finset_fin_le ((A ∩ B) ∪ C)
    rw [Finset.card_union_of_disjoint hDisjoint] at hRest
    omega
  · rintro ⟨ha, hb, hc, hTotal⟩
    let A := cyclicBlock k 0 a ha (by omega)
    let B := cyclicBlock k a b hb (by omega)
    let C := cyclicBlock k (a + b) c hc hTotal
    refine ⟨A, B, C, card_cyclicBlock .., card_cyclicBlock .., card_cyclicBlock .., ?_⟩
    apply Finset.disjoint_left.mpr
    intro i hAB hC
    obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hAB
    obtain ⟨p, _, hp, hpColor⟩ := position_of_mem hA
    obtain ⟨q, hq, hq', hqColor⟩ := position_of_mem hB
    obtain ⟨r, hr, _, hrColor⟩ := position_of_mem hC
    omega

/-- Round half the total demand up and take the maximum with the largest child demand. -/
def minimumColors (a b c : ℕ) : ℕ :=
  max (max (max a b) c) ((a + b + c + 1) / 2)

theorem paletteFits_iff_minimumColors_le (a b c k : ℕ) :
    PaletteFits a b c k ↔ minimumColors a b c ≤ k := by
  rw [paletteFits_iff]
  simp only [minimumColors, max_le_iff]
  omega

theorem isLeast_minimumColors (a b c : ℕ) :
    IsLeast {k | PaletteFits a b c k} (minimumColors a b c) :=
  ⟨(paletteFits_iff_minimumColors_le ..).2 le_rfl,
   fun _ hk => (paletteFits_iff_minimumColors_le ..).1 hk⟩

theorem paletteFits_zero_iff (a b c : ℕ) :
    PaletteFits a b c 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  rw [paletteFits_iff]
  omega

/-- With positive demands, two colors suffice exactly for three ones or for two ones
and one two, in any order. -/
theorem paletteFits_two_iff_of_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    PaletteFits a b c 2 ↔
      (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) := by
  rw [paletteFits_iff]
  omega

theorem one_one_one (k : ℕ) : PaletteFits 1 1 1 k ↔ 2 ≤ k :=
  paletteFits_iff_minimumColors_le 1 1 1 k

theorem two_one_one (k : ℕ) : PaletteFits 2 1 1 k ↔ 2 ≤ k :=
  paletteFits_iff_minimumColors_le 2 1 1 k

theorem two_two_one (k : ℕ) : PaletteFits 2 2 1 k ↔ 3 ≤ k :=
  paletteFits_iff_minimumColors_le 2 2 1 k

/-- Demands `(2,1,1)` and `(2,2,1)` have the same maximum and different optima. -/
theorem no_rule_of_max :
    ¬ ∃ f : ℕ → ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      minimumColors a b c = f (max (max a b) c) := by
  rintro ⟨f, h⟩
  have h₁ : 2 = f 2 := h 2 1 1 (by decide) (by decide) (by decide)
  have h₂ : 3 = f 2 := h 2 2 1 (by decide) (by decide) (by decide)
  omega

/-- Demands `(2,2,2)` and `(4,1,1)` both sum to six and need three and four colors. -/
theorem no_rule_of_sum :
    ¬ ∃ f : ℕ → ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      minimumColors a b c = f (a + b + c) := by
  rintro ⟨f, h⟩
  have h₁ : 3 = f 6 := h 2 2 2 (by decide) (by decide) (by decide)
  have h₂ : 4 = f 6 := h 4 1 1 (by decide) (by decide) (by decide)
  omega

end Minerva.Experiments.AdditiveCapPalette

/-- info: 'Minerva.Experiments.AdditiveCapPalette.card_cyclicBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.card_cyclicBlock

/-- info: 'Minerva.Experiments.AdditiveCapPalette.paletteFits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.paletteFits_iff

/-- info: 'Minerva.Experiments.AdditiveCapPalette.paletteFits_iff_minimumColors_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.paletteFits_iff_minimumColors_le

/-- info: 'Minerva.Experiments.AdditiveCapPalette.isLeast_minimumColors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.isLeast_minimumColors

/-- info: 'Minerva.Experiments.AdditiveCapPalette.paletteFits_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.paletteFits_zero_iff

/-- info: 'Minerva.Experiments.AdditiveCapPalette.paletteFits_two_iff_of_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.paletteFits_two_iff_of_pos

/-- info: 'Minerva.Experiments.AdditiveCapPalette.one_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.one_one_one

/-- info: 'Minerva.Experiments.AdditiveCapPalette.two_one_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.two_one_one

/-- info: 'Minerva.Experiments.AdditiveCapPalette.two_two_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.two_two_one

/-- info: 'Minerva.Experiments.AdditiveCapPalette.no_rule_of_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.no_rule_of_max

/-- info: 'Minerva.Experiments.AdditiveCapPalette.no_rule_of_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapPalette.no_rule_of_sum
