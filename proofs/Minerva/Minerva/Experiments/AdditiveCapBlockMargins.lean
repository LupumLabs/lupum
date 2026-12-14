import Minerva.Experiments.AdditiveCapFiberLift
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic

set_option warningAsError true

/-! Scaled leading profiles dominate both a block boundary and three suffix loads. -/

namespace Minerva.Experiments.AdditiveCapBlockMargins

open AdditiveCapCertificates
open AdditiveCapFiberLift (blockCell)

variable {blocks width : Nat}

/-- A unit leading gap dominates three suffix offsets of magnitude at most `bound`. -/
def scaleFor (bound : Nat) : Int := 3 * (bound : Int) + 1

/-- Interpret a full level as one leading level and one offset within that block. -/
def glueProfile (scale : Int) (leading : Fin blocks → Int)
    (offsets : Fin blocks → Fin width → Int) (i : Fin (blocks * width)) : Int :=
  let digits := finProdFinEquiv.symm i
  scale * leading digits.1 + offsets digits.1 digits.2

/-- Across two different blocks, the scaled leading increment dominates the suffix drop. -/
theorem glueProfile_strictAcross (bound : Nat) {scale : Int} (dominates : 2 * (bound : Int) < scale)
    {leading : Fin blocks → Int} (strict : StrictMono leading)
    {offsets : Fin blocks → Fin width → Int}
    (bounded : ∀ a s, -(bound : Int) ≤ offsets a s ∧ offsets a s ≤ (bound : Int))
    {a b : Fin blocks} (r s : Fin width) (across : a < b) :
    glueProfile scale leading offsets (finProdFinEquiv (a, r)) <
      glueProfile scale leading offsets (finProdFinEquiv (b, s)) := by
  have gap : leading a + 1 ≤ leading b := by
    have ordered := strict across
    omega
  have nonnegative : 0 ≤ scale := by omega
  have scaled := Int.mul_le_mul_of_nonneg_left gap nonnegative
  rw [Int.mul_add, Int.mul_one] at scaled
  have lo := (bounded b s).1
  have hi := (bounded a r).2
  simp only [glueProfile, Equiv.symm_apply_apply]
  omega

/-- Monotone suffixes and strict leading margins give a monotone assembled profile. -/
theorem glueProfile_monotone (bound : Nat) {scale : Int} (dominates : 2 * (bound : Int) < scale)
    {leading : Fin blocks → Int} (strict : StrictMono leading)
    {offsets : Fin blocks → Fin width → Int} (within : ∀ a, Monotone (offsets a))
    (bounded : ∀ a s, -(bound : Int) ≤ offsets a s ∧ offsets a s ≤ (bound : Int)) :
    Monotone (glueProfile scale leading offsets) := by
  intro i j order
  let before := (finProdFinEquiv (m := blocks) (n := width)).symm i
  let after := (finProdFinEquiv (m := blocks) (n := width)).symm j
  have leadOrder : before.1 ≤ after.1 := Nat.div_le_div_right order
  rcases lt_or_eq_of_le leadOrder with different | same
  · have higher := glueProfile_strictAcross bound dominates strict bounded before.2 after.2 different
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at higher
    exact higher.le
  · have iVal : before.2.val + width * before.1.val = i.val := Nat.mod_add_div _ _
    have jVal : after.2.val + width * after.1.val = j.val := Nat.mod_add_div _ _
    rw [same] at iVal
    have lowOrder : before.2 ≤ after.2 := by
      change before.2.val ≤ after.2.val
      have fullOrder : i.val ≤ j.val := order
      omega
    change scale * leading before.1 + offsets before.1 before.2 ≤
      scale * leading after.1 + offsets after.1 after.2
    rw [← same]
    exact Int.add_le_add_left (within before.1 lowOrder) _

/-- The coarse comparison retains a unit margin after the three offsets. -/
theorem scaledGap_preserves_unit (bound : Nat) {gap x y z : Int}
    (hx : -(bound : Int) ≤ x ∧ x ≤ (bound : Int))
    (hy : -(bound : Int) ≤ y ∧ y ≤ (bound : Int))
    (hz : -(bound : Int) ≤ z ∧ z ≤ (bound : Int)) :
    (gap ≤ -1 → scaleFor bound * gap + x + y + z ≤ -1) ∧
      (1 ≤ gap → 1 ≤ scaleFor bound * gap + x + y + z) := by
  have nonnegative : 0 ≤ scaleFor bound := by unfold scaleFor; omega
  constructor
  · intro lower
    have scaled := Int.mul_le_mul_of_nonneg_left lower nonnegative
    rw [Int.mul_neg, Int.mul_one] at scaled
    unfold scaleFor at scaled ⊢
    omega
  · intro higher
    have scaled := Int.mul_le_mul_of_nonneg_left higher nonnegative
    rw [Int.mul_one] at scaled
    unfold scaleFor at scaled ⊢
    omega

/-- Per-axis suffix offsets of one assembled cap, indexed by their leading blocks. -/
structure Offsets (blocks width : Nat) where
  x : Fin blocks → Fin width → Int
  y : Fin blocks → Fin width → Int
  z : Fin blocks → Fin width → Int

/-- A common magnitude bound establishes a margin even when all three offsets add. -/
def Offsets.Bounded (offsets : Offsets blocks width) (bound : Nat) : Prop :=
  (∀ a s, -(bound : Int) ≤ offsets.x a s ∧ offsets.x a s ≤ (bound : Int)) ∧
  (∀ a s, -(bound : Int) ≤ offsets.y a s ∧ offsets.y a s ≤ (bound : Int)) ∧
  ∀ a s, -(bound : Int) ≤ offsets.z a s ∧ offsets.z a s ≤ (bound : Int)

/-- Insert suffixes while preserving the layout used by the Cartesian section. -/
def glueCap (bound : Nat) (coarse : Cap blocks blocks blocks) (offsets : Offsets blocks width) :
    Cap (blocks * width) (blocks * width) (blocks * width) :=
  ⟨glueProfile (scaleFor bound) coarse.x offsets.x,
    glueProfile (scaleFor bound) coarse.y offsets.y,
    glueProfile (scaleFor bound) coarse.z offsets.z,
    scaleFor bound * coarse.threshold⟩

theorem glueCap_monotone {bound : Nat} {coarse : Cap blocks blocks blocks}
    {offsets : Offsets blocks width} (bounded : offsets.Bounded bound)
    (strict : StrictMono coarse.x ∧ StrictMono coarse.y ∧ StrictMono coarse.z)
    (within : (∀ a, Monotone (offsets.x a)) ∧ (∀ a, Monotone (offsets.y a)) ∧
      ∀ a, Monotone (offsets.z a)) :
    (glueCap bound coarse offsets).ProfilesMonotone := by
  have dominates : 2 * (bound : Int) < scaleFor bound := by unfold scaleFor; omega
  exact ⟨glueProfile_monotone bound dominates strict.1 within.1 bounded.1,
    glueProfile_monotone bound dominates strict.2.1 within.2.1 bounded.2.1,
    glueProfile_monotone bound dominates strict.2.2 within.2.2 bounded.2.2⟩

theorem glueCap_gap (bound : Nat) (coarse : Cap blocks blocks blocks)
    (offsets : Offsets blocks width) (p : Cell blocks blocks blocks) (s : Cell width width width) :
    (glueCap bound coarse offsets).load (blockCell p s) - (glueCap bound coarse offsets).threshold =
      scaleFor bound * (coarse.load p - coarse.threshold) +
        offsets.x p.1 s.1 + offsets.y p.2.1 s.2.1 + offsets.z p.2.2 s.2.2 := by
  simp only [glueCap, Cap.load, blockCell, glueProfile, Equiv.symm_apply_apply, Int.mul_add, Int.mul_sub]
  omega

/-- A strict coarse comparison is preserved at every cell of its block. -/
theorem glueCap_preserves_strict_coarse {bound : Nat} {coarse : Cap blocks blocks blocks}
    {offsets : Offsets blocks width} (bounded : offsets.Bounded bound)
    (p : Cell blocks blocks blocks) (s : Cell width width width) :
    (coarse.load p < coarse.threshold → (glueCap bound coarse offsets).Accepts (blockCell p s)) ∧
      (coarse.Rejects p → (glueCap bound coarse offsets).Rejects (blockCell p s)) := by
  obtain ⟨below, above⟩ := scaledGap_preserves_unit bound
    (gap := coarse.load p - coarse.threshold) (bounded.1 p.1 s.1)
    (bounded.2.1 p.2.1 s.2.1) (bounded.2.2 p.2.2 s.2.2)
  rw [← glueCap_gap bound coarse offsets p s] at below above
  constructor
  · intro strict
    have separated := below (by omega)
    unfold Cap.Accepts
    omega
  · intro strict
    unfold Cap.Rejects at strict ⊢
    have separated := above (by omega)
    omega

private theorem load_lt_of_dominates {coarse : Cap blocks blocks blocks}
    (strict : StrictMono coarse.x ∧ StrictMono coarse.y ∧ StrictMono coarse.z)
    {p q : Cell blocks blocks blocks} (below : p ≤ q) (different : p ≠ q) :
    coarse.load p < coarse.load q := by
  have x := strict.1.monotone below.1
  have y := strict.2.1.monotone below.2.1
  have z := strict.2.2.monotone below.2.2
  have atLeastOne : p.1 ≠ q.1 ∨ p.2.1 ≠ q.2.1 ∨ p.2.2 ≠ q.2.2 := by
    by_contra same
    simp only [not_or, not_not] at same
    exact different (Prod.ext same.1 (Prod.ext same.2.1 same.2.2))
  unfold Cap.load
  rcases atLeastOne with first | second | third
  · have dominant := strict.1 (lt_of_le_of_ne below.1 first)
    omega
  · have dominant := strict.2.1 (lt_of_le_of_ne below.2.1 second)
    omega
  · have dominant := strict.2.2 (lt_of_le_of_ne below.2.2 third)
    omega

/-- A higher coarse block above a selected threshold block is refused at every suffix. -/
theorem glueCap_rejects_above_threshold {bound : Nat} {coarse : Cap blocks blocks blocks}
    {offsets : Offsets blocks width} (bounded : offsets.Bounded bound)
    (strict : StrictMono coarse.x ∧ StrictMono coarse.y ∧ StrictMono coarse.z)
    {selected higher : Cell blocks blocks blocks} (atThreshold : coarse.load selected = coarse.threshold)
    (below : selected ≤ higher) (different : selected ≠ higher) (s : Cell width width width) :
    (glueCap bound coarse offsets).Rejects (blockCell higher s) := by
  apply (glueCap_preserves_strict_coarse bounded higher s).2
  unfold Cap.Rejects
  rw [← atThreshold]
  exact load_lt_of_dominates strict below different

/-- At a selected threshold block, the installed suffixes determine the comparison exactly. -/
theorem glueCap_accepts_on_threshold {bound : Nat} {coarse : Cap blocks blocks blocks}
    {offsets : Offsets blocks width} {p : Cell blocks blocks blocks}
    {s : Cell width width width} {child : Cap width width width}
    (atThreshold : coarse.load p = coarse.threshold)
    (aligned : offsets.x p.1 s.1 + offsets.y p.2.1 s.2.1 + offsets.z p.2.2 s.2.2 =
      child.load s - child.threshold) :
    (glueCap bound coarse offsets).Accepts (blockCell p s) ↔ child.Accepts s := by
  have gaps := glueCap_gap bound coarse offsets p s
  rw [atThreshold, Int.sub_self, Int.mul_zero, Int.zero_add, aligned] at gaps
  unfold Cap.Accepts
  omega

private def unitLeading : Fin 2 → Int := ![0, 1]
private def flatLeading : Fin 2 → Int := ![0, 0]
private def fallingBlocks : Fin 2 → Fin 2 → Int := ![![1, 1], ![-1, -1]]

/-- A strictly increasing coarse profile can fall after an insufficient scaling. -/
theorem insufficient_scale_reverses_boundary :
    glueProfile 1 unitLeading fallingBlocks 2 < glueProfile 1 unitLeading fallingBlocks 1 := by
  decide

/-- Even the standard scale cannot dominate a drop where the leading profile is flat. -/
theorem flat_leading_reverses_boundary :
    glueProfile (scaleFor 1) flatLeading fallingBlocks 2 <
      glueProfile (scaleFor 1) flatLeading fallingBlocks 1 := by
  decide

end Minerva.Experiments.AdditiveCapBlockMargins

/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.glueProfile_strictAcross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.glueProfile_strictAcross
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.glueProfile_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.glueProfile_monotone
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.scaledGap_preserves_unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.scaledGap_preserves_unit
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.insufficient_scale_reverses_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.insufficient_scale_reverses_boundary
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.flat_leading_reverses_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.flat_leading_reverses_boundary
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.glueCap_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.glueCap_monotone
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.glueCap_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.glueCap_gap
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.glueCap_preserves_strict_coarse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.glueCap_preserves_strict_coarse
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.glueCap_rejects_above_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.glueCap_rejects_above_threshold
/--
info: 'Minerva.Experiments.AdditiveCapBlockMargins.glueCap_accepts_on_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapBlockMargins.glueCap_accepts_on_threshold
