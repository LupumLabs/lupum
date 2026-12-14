import Minerva.Experiments.WeightedFrames.ResidualProgression

/-! The empty-row cone of the residual witness, parameterized by its exact
ordinary unary index. The prefix and the cone law determine the first false
block and the minimum-demand jump. The proof of the jump uses the delay of
the external index 4. -/

namespace Minerva.Experiments.WeightedFrames.ResidualRow

open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)

/-- Indices contributed outside the empty row at a false empty point. -/
def External (σ τ q i : ℕ) : Prop := i = 1 ∨ (i = 2 ∧ σ ≤ q) ∨ (i = 4 ∧ τ ≤ q)

/-- The proposed index has a true prefix, and at a false point the cone
contains the source itself, the nonempty contribution, and the strict spends. -/
structure Cone (menu : Menu) (H : ℕ → ℕ) (M σ τ : ℕ) : Prop where
  one_iff (q : ℕ) : H q = 1 ↔ q < M
  access_iff (q : ℕ) (tail : M ≤ q) (i : ℕ) (positive : 0 < i) :
    BudgetAccess (H q) i ↔ i = H q ∨ External σ τ q i ∨
      ∃ v < q, Spendable menu (q - v) ∧ H v = i

namespace Cone

variable {menu : Menu} {H : ℕ → ℕ} {M σ τ : ℕ} (C : Cone menu H M σ τ)

include C

theorem three_le {q : ℕ} (tail : M ≤ q) : 3 ≤ H q := by
  have ready := (C.access_iff q tail 1 Nat.one_pos).mpr (Or.inr (Or.inl (Or.inl rfl)))
  have isFalse : H q ≠ 1 := fun one => (Nat.not_lt_of_ge tail) ((C.one_iff q).mp one)
  unfold BudgetAccess at ready
  omega

theorem positive (q : ℕ) : 0 < H q := by
  rcases lt_or_ge q M with early | tail
  · rw [(C.one_iff q).mpr early]
    exact Nat.one_pos
  · exact lt_of_lt_of_le (by decide : 0 < 3) (C.three_le tail)

theorem four_le {q : ℕ} (tail : M ≤ q) (activation : σ ≤ q) : 4 ≤ H q := by
  have seesTwo := (C.access_iff q tail 2 (by decide)).mpr
    (Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, activation⟩))))
  have lower := C.three_le tail
  unfold BudgetAccess at seesTwo
  omega

theorem drain {q v : ℕ} (tail : M ≤ q) (down : v ≤ q) (spend : Spendable menu (q - v)) :
    BudgetAccess (H q) (H v) := by
  rcases down.eq_or_lt with rfl | strict
  · exact Or.inl rfl
  · exact (C.access_iff q tail (H v) (C.positive v)).mpr (Or.inr (Or.inr ⟨v, strict, spend, rfl⟩))

/-- A strict drain below one minimum step after the cutoff lands in the true prefix. -/
private theorem strict_prefix {q v : ℕ} (nonempty : menu.demands.Nonempty)
    (initial : q < M + menu.minimum nonempty) (strict : v < q)
    (spend : Spendable menu (q - v)) : H v = 1 := by
  apply (C.one_iff v).mpr
  have least := minimum_le_of_spendable menu nonempty spend (by omega)
  omega

/-- The first minimum-demand block has exactly the odd and even seed bands. -/
theorem first_block (nonempty : menu.demands.Nonempty) {q : ℕ} (tail : M ≤ q)
    (initial : q < M + menu.minimum nonempty) : H q = if q < σ then 3 else 4 := by
  split
  · rename_i before
    have lower := C.three_le tail
    by_contra unequal
    have access : BudgetAccess (H q) 2 := Or.inr (by omega)
    rcases (C.access_iff q tail 2 (by decide)).mp access with same | outside | row
    · omega
    · rcases outside with one | ⟨_, active⟩ | ⟨four, _⟩ <;> omega
    · obtain ⟨v, strict, spend, index⟩ := row
      have truth := C.strict_prefix nonempty initial strict spend
      omega
  · rename_i atOrAfter
    have lower := C.four_le tail (by omega)
    by_contra unequal
    have access : BudgetAccess (H q) 3 := Or.inr (by omega)
    rcases (C.access_iff q tail 3 (by decide)).mp access with same | outside | row
    · omega
    · rcases outside with one | ⟨two, _⟩ | ⟨four, _⟩ <;> omega
    · obtain ⟨v, strict, spend, index⟩ := row
      have truth := C.strict_prefix nonempty initial strict spend
      omega

/-- The minimum demand preserves the index or raises it by exactly two. The
delay keeps index 4 unavailable when shifting a point of index 3. -/
theorem minimum_jump (nonempty : menu.demands.Nonempty)
    (delay : σ + menu.minimum nonempty ≤ τ) (q : ℕ) (tail : M ≤ q) :
    H (q + menu.minimum nonempty) = H q ∨ H (q + menu.minimum nonempty) = H q + 2 := by
  let g := menu.minimum nonempty
  have gPos : 0 < g := menu.minimum_positive nonempty
  have spendMin : Spendable menu g := by simpa using spendable_mul menu (menu.minimum_mem nonempty) 1
  change H (q + g) = H q ∨ H (q + g) = H q + 2
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    have access := C.drain (q := q + g) (v := q) (by omega) (by omega)
      (by simpa using spendMin)
    rcases access with same | rises
    · exact Or.inl same
    · right
      by_contra notTwo
      have oneHigher : BudgetAccess (H (q + g)) (H q + 1) := Or.inr (by omega)
      have lower := C.three_le tail
      rcases (C.access_iff (q + g) (by omega) (H q + 1) (by omega)).mp oneHigher with
        same | outside | row
      · omega
      · rcases outside with one | ⟨two, _⟩ | ⟨four, active⟩
        · omega
        · omega
        · have early : q < σ := by
            by_contra! after
            have fourLe := C.four_le tail after
            omega
          change σ + g ≤ τ at delay
          omega
      · obtain ⟨v, strict, spend, index⟩ := row
        have least : g ≤ q + g - v := minimum_le_of_spendable menu nonempty spend (by omega)
        have vLe : v ≤ q := by omega
        by_cases early : v < M
        · have lowIndex := (C.one_iff v).mpr early
          omega
        by_cases initial : v < M + g
        · have seed := C.first_block nonempty (by omega) initial
          by_cases before : v < σ
          · rw [if_pos before] at seed
            omega
          · rw [if_neg before] at seed
            have fourLe := C.four_le tail (by omega)
            omega
        · have shifted : v - g + g = v := by omega
          have spendShifted : Spendable menu (q - (v - g)) := by
            rw [show q - (v - g) = q + g - v by omega]
            exact spend
          have previous := C.drain tail (by omega : v - g ≤ q) spendShifted
          have jump := ih (v - g) (by omega) (by omega)
          rw [shifted] at jump
          unfold BudgetAccess at previous
          omega

/-- The cone law gives the residual progression in the original potentials. -/
theorem progression (nonempty : menu.demands.Nonempty) (gapPos : M < σ)
    (gapLt : σ < M + menu.minimum nonempty) (delay : σ + menu.minimum nonempty ≤ τ)
    {d : ℕ} (listed : d ∈ menu.demands) (mixes : ¬ menu.minimum nonempty ∣ d) (n : ℕ) :
    let g := menu.minimum nonempty
    let e := menu.demands.gcd id
    let u := M + ResidualProgression.seedOffset g d (σ - M)
    let q := u + n * Nat.lcm g d
    q % e = u % e ∧ 3 + 6 * n ≤ H q := by
  refine ResidualProgression.menu_progression menu nonempty H (M := M) (δ := σ - M)
    (by omega) (by omega) listed mixes ?_ ?_ ?_ n
  · intro r small
    have seed := C.first_block nonempty (by omega : M ≤ M + r) (by omega)
    have same : M + r < σ ↔ r < σ - M := by omega
    simpa only [same] using seed
  · intro q tail
    have jump := C.minimum_jump nonempty delay q tail
    omega
  · intro q s tail spend
    exact C.drain (by omega) (by omega : q ≤ q + s) (by simpa using spend)

end Cone

/-! ## A cone with an earlier external 4 -/

private def earlyMenu : Menu where
  demands := {3, 4}
  positive := by
    intro d listed
    simp at listed
    omega

private theorem earlyNonempty : earlyMenu.demands.Nonempty := ⟨3, by decide⟩

private theorem earlyMinimum : earlyMenu.minimum earlyNonempty = 3 := by decide

private theorem spendThree : Spendable earlyMenu 3 := by
  simpa using spendable_mul earlyMenu (d := 3) (by decide) 1

private theorem spendFour : Spendable earlyMenu 4 := by
  simpa using spendable_mul earlyMenu (d := 4) (by decide) 1

private theorem spend_from_six (s : ℕ) (lower : 6 ≤ s) : Spendable earlyMenu s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases initial : s < 9
    · have shapes : s = 6 ∨ s = 7 ∨ s = 8 := by omega
      rcases shapes with rfl | rfl | rfl
      · exact spendable_add earlyMenu spendThree spendThree
      · exact spendable_add earlyMenu spendThree spendFour
      · exact spendable_add earlyMenu spendFour spendFour
    · convert spendable_add earlyMenu (ih (s - 3) (by omega) (by omega)) spendThree using 1
      omega

private def earlyRow (q : ℕ) : ℕ :=
  if q < 3 then 1 else if q < 5 then 3 else if q < 6 then 4 else 6

private theorem earlyRow_final (q : ℕ) (late : 6 ≤ q) : earlyRow q = 6 := by
  simp [earlyRow, show ¬q < 3 by omega, show ¬q < 5 by omega, show ¬q < 6 by omega]

private theorem earlyRow_values (q : ℕ) :
    earlyRow q = 1 ∨ earlyRow q = 3 ∨ earlyRow q = 4 ∨ earlyRow q = 6 := by
  unfold earlyRow
  split_ifs <;> simp

private theorem earlyRow_reaches_three {q : ℕ} (late : 6 ≤ q) :
    ∃ v < q, Spendable earlyMenu (q - v) ∧ earlyRow v = 3 := by
  by_cases initial : q < 9
  · have shapes : q = 6 ∨ q = 7 ∨ q = 8 := by omega
    rcases shapes with rfl | rfl | rfl
    · exact ⟨3, by decide, spendThree, by decide⟩
    · exact ⟨3, by decide, spendFour, by decide⟩
    · exact ⟨4, by decide, spendFour, by decide⟩
  · exact ⟨3, by omega, spend_from_six _ (by omega), by decide⟩

private theorem earlyCone : Cone earlyMenu earlyRow 3 5 6 where
  one_iff q := by
    unfold earlyRow
    split_ifs <;> omega
  access_iff q tail i positive := by
    by_cases late : 6 ≤ q
    · have current := earlyRow_final q late
      constructor
      · intro access
        by_cases same : i = earlyRow q
        · exact Or.inl same
        by_cases outside : External 5 6 q i
        · exact Or.inr (Or.inl outside)
        have three : i = 3 := by
          unfold External at outside
          unfold BudgetAccess at access
          omega
        rw [three]
        exact Or.inr (Or.inr (earlyRow_reaches_three late))
      · rintro (same | outside | ⟨v, _, _, value⟩)
        · exact Or.inl same.symm
        · unfold External at outside
          exact Or.inr (by omega)
        · have possible := earlyRow_values v
          unfold BudgetAccess
          omega
    · have current : earlyRow q = if q < 5 then 3 else 4 := by
        simp [earlyRow, show ¬q < 3 by omega, show q < 6 by omega]
      have draining (v : ℕ) (strict : v < q) (spend : Spendable earlyMenu (q - v)) :
          earlyRow v = 1 := by
        have least := minimum_le_of_spendable earlyMenu earlyNonempty spend (by omega)
        rw [earlyMinimum] at least
        simp [earlyRow, show v < 3 by omega]
      constructor
      · intro access
        by_cases same : i = earlyRow q
        · exact Or.inl same
        refine Or.inr (Or.inl ?_)
        unfold External
        unfold BudgetAccess at access
        split at current <;> omega
      · rintro (same | outside | ⟨v, strict, spend, value⟩)
        · exact Or.inl same.symm
        · unfold External at outside
          unfold BudgetAccess
          split at current <;> omega
        · have truth := draining v strict spend
          exact Or.inr (by split at current <;> omega)

/-- The thresholds for external indices 2 and 4 can be 5 and 6 with minimum
3. This cone still has both seed bands, but the minimum jump from 3 already
gains three and the row is eventually constant. This is a cone counterexample
with a real menu, independent of any realization by a weighted observation. -/
theorem early_four_counterexample :
    ∃ (menu : Menu) (nonempty : menu.demands.Nonempty) (H : ℕ → ℕ),
      menu.demands = {3, 4} ∧ menu.minimum nonempty = 3 ∧ Cone menu H 3 5 6 ∧
      H 3 = 3 ∧ ∀ q ≥ 6, H q = 6 :=
  ⟨earlyMenu, earlyNonempty, earlyRow, rfl, earlyMinimum, earlyCone, by decide, earlyRow_final⟩

end Minerva.Experiments.WeightedFrames.ResidualRow

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualRow.Cone.first_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualRow.Cone.first_block

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualRow.Cone.minimum_jump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualRow.Cone.minimum_jump

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualRow.Cone.progression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualRow.Cone.progression

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualRow.early_four_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualRow.early_four_counterexample
