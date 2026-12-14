import Minerva.Process.Deadlock.Clock.Cover
import Minerva.Process.Deadlock.Clock.Complete

/-!
# A clock and one thread per counter: the products cover the walls

## What the module owns

* `clockA_*`, `clockB_*`, `sideCore_*`, `badP_iff`: the sides of the products, family by family.
* `clock_wall_x`, `clock_wall_y`: in a clock plane, a pair excluded by `table` one step of the
  clock, respectively of the thread, after a pair that is not excluded lies in a product.
* `pair_cover`: in a plane of two counter threads every strip lies in a product.
* `coversWalls`: `tableP` excludes every wall of `table`.
* `soundP`: `CReach (tableP n cs).toMaze (goal n cs) → Accepts n cs`.

## Proof

By `cReach_of_coversWalls` every vector reached by the product maze is reached by `table`, and
`sound` applies. A wall next to a band has difference 9 or 2 modulo 10; the other walls are next
to the origin, to a row or inside a window, and each family has its product.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

variable {k : ℕ} {n : ℕ} {cs : List (Check k)}

theorem lead_ten (k n t w : ℕ) : ∃ m, lead k n t w = 10 * m :=
  ⟨(k * n + t) * w, by unfold lead g; ring⟩

section Families

variable {t c x y : ℕ}

theorem clockA_zero : ClockA n cs t 0 x ↔ x = 1 := by simp [ClockA]

theorem clockA_one : ClockA n cs t 1 x ↔ 2 ≤ x := by simp [ClockA]

theorem clockA_res (h1 : 2 ≤ c) (h2 : c < 22) :
    ClockA n cs t c x ↔ x % 10 = (c - 2) % 10 ∧ ¬IsRow n cs x := by
  unfold ClockA
  split_ifs <;> first | exact Iff.rfl | (exfalso; omega)

theorem clockA_row (h1 : 22 ≤ c) (h2 : c < 24) : ClockA n cs t c x ↔ IsRow n cs x := by
  unfold ClockA
  split_ifs <;> first | exact Iff.rfl | (exfalso; omega)

theorem clockA_exit : ClockA n cs t 24 x ↔ ∃ i, i ≤ cs.length ∧ x = row k n i + 1 := by
  simp [ClockA]

theorem clockA_un (h : 25 ≤ c) :
    ClockA n cs t c x ↔ ∃ ci ∈ cs.zipIdx, One n ci.1 t ∧ x = win k n ci.2 + (c - 25) / 2 := by
  unfold ClockA
  split_ifs <;> first | exact Iff.rfl | (exfalso; omega)

theorem clockB_zero : ClockB n cs t 0 y ↔ ¬Band k n t 1 y := by simp [ClockB]

theorem clockB_one : ClockB n cs t 1 y ↔ y = 1 := by simp [ClockB]

theorem clockB_nine (h1 : 2 ≤ c) (h2 : c < 12) :
    ClockB n cs t c y ↔ y % 10 = (c - 2 + 9) % 10 := by
  unfold ClockB
  split_ifs <;> first | exact Iff.rfl | (exfalso; omega)

theorem clockB_two (h1 : 12 ≤ c) (h2 : c < 22) :
    ClockB n cs t c y ↔ y % 10 = (c - 12 + 2) % 10 := by
  unfold ClockB
  split_ifs <;> first | exact Iff.rfl | (exfalso; omega)

theorem clockB_below : ClockB n cs t 22 y ↔ ∃ i, i ≤ cs.length ∧ y + 1 = row k n i := by
  simp [ClockB]

theorem clockB_top :
    ClockB n cs t 23 y ↔ ∃ i, i ≤ cs.length ∧ y = row k n i + lead k n t n + 2 := by
  simp [ClockB]

theorem clockB_exit :
    ClockB n cs t 24 y ↔ ∃ i, i ≤ cs.length ∧ row k n i ≤ y ∧ y ≤ row k n i + lead k n t n + 1 ∧
      ¬Band k n t (row k n i + 1) y := by
  simp [ClockB]

theorem clockB_un (h : 25 ≤ c) :
    ClockB n cs t c y ↔ ∃ ci ∈ cs.zipIdx, One n ci.1 t ∧
      y = win k n ci.2 + (c - 25) / 2 + lead k n t ci.1.r1 + (c - 25) % 2 := by
  unfold ClockB
  split_ifs <;> first | exact Iff.rfl | (exfalso; omega)

end Families

theorem sideCore_clockA {j : ℕ} (hj : j ≠ 0) (c p : ℕ) :
    SideCore n cs 0 j c p ↔ ClockA n cs j c p := by simp [SideCore, hj]

theorem sideCore_clockB {i : ℕ} (hi : i ≠ 0) (c p : ℕ) :
    SideCore n cs i 0 c p ↔ ClockB n cs i c p := by simp [SideCore, hi]

theorem sideCore_lt {i j : ℕ} (hi : i ≠ 0) (hij : i < j) (c p : ℕ) :
    SideCore n cs i j c p ↔ PairA n cs i j c p := by
  have hj : j ≠ 0 := by omega
  simp [SideCore, hi, hj, hij]

theorem sideCore_gt {i j : ℕ} (hj : j ≠ 0) (hji : j < i) (c p : ℕ) :
    SideCore n cs i j c p ↔ PairB n cs j i c p := by
  have hi : i ≠ 0 := by omega
  have hij : ¬i < j := by omega
  simp [SideCore, hi, hj, hij, hji]

theorem badP_iff (i j : Fin (k + 1)) (p q : ℕ) :
    (tableP n cs).toMaze.bad i j p q ↔ ∃ c : Fin 35,
      (0 < p ∧ p < rounds k n cs.length i.val ∧ SideCore n cs i.val j.val c.val p) ∧
        (0 < q ∧ q < rounds k n cs.length j.val ∧ SideCore n cs j.val i.val c.val q) := by
  simp [PMaze.toMaze, tableP]

/-- A wall of a clock plane, one step of the clock after a pair that is not excluded. -/
theorem clock_wall_x {t x y : ℕ} (ht : 1 ≤ t) (hl : x = 0 ∨ ¬BadClock n cs t x y)
    (hb : BadClock n cs t (x + 1) y) :
    ∃ c, c < 35 ∧ ClockA n cs t c (x + 1) ∧ ClockB n cs t c y := by
  rcases hb with hb | ⟨ci, hmem, h1, h2, h3, h4, h5, h6, h7⟩
  · rcases hl with rfl | hl
    · exact ⟨0, by omega, clockA_zero.mpr rfl, clockB_zero.mpr fun h => hb (Or.inl h)⟩
    · have hleg : Band k n t x y ∨ OnRow n cs t x y := by
        by_contra hc; exact hl (Or.inl hc)
      rcases hleg with ⟨w, hw, hw'⟩ | ⟨i, hi, hx, hxy, hle⟩
      · rcases hw' with hy | hy
        · by_cases hrow : IsRow n cs (x + 1)
          · have hw0 : w = 0 := by
              by_contra hne
              obtain ⟨i, hi, hx⟩ := hrow
              have h1 := lead_gap (k := k) (n := n) (t := t) (w := 0) (w' := w) ht (by omega)
              have h2 := lead_mono k n t hw
              rw [lead_zero] at h1
              exact hb (Or.inr ⟨i, hi, hx, by omega, by omega⟩)
            subst hw0
            rw [lead_zero] at hy
            obtain ⟨i, hi, hx⟩ := hrow
            exact ⟨22, by omega, (clockA_row (by omega) (by omega)).mpr ⟨i, hi, hx⟩,
              clockB_below.mpr ⟨i, hi, by omega⟩⟩
          · obtain ⟨m, hm⟩ := lead_ten k n t w
            refine ⟨2 + (x + 1) % 10, by omega, (clockA_res (by omega) (by omega)).mpr
              ⟨by omega, hrow⟩, (clockB_nine (by omega) (by omega)).mpr (by omega)⟩
        · exact absurd (Or.inl ⟨w, hw, Or.inl (by omega)⟩) hb
      · exact ⟨24, by omega, clockA_exit.mpr ⟨i, hi, by omega⟩,
          clockB_exit.mpr ⟨i, hi, by omega, by omega, fun h => hb (Or.inl (hx ▸ h))⟩⟩
  · refine ⟨25 + 2 * (x + 1 - win k n ci.2) + (y - (x + 1 + lead k n t ci.1.r1)), ?_,
      (clockA_un (by omega)).mpr ⟨ci, hmem, ⟨h1, h2, h3, h4⟩, by omega⟩,
      (clockB_un (by omega)).mpr ⟨ci, hmem, ⟨h1, h2, h3, h4⟩, by omega⟩⟩
    omega

/-- A wall of a clock plane, one step of the thread after a pair that is not excluded. -/
theorem clock_wall_y {t x y : ℕ} (ht : 1 ≤ t) (hx : 1 ≤ x) (hl : y = 0 ∨ ¬BadClock n cs t x y)
    (hb : BadClock n cs t x (y + 1)) :
    ∃ c, c < 35 ∧ ClockA n cs t c x ∧ ClockB n cs t c (y + 1) := by
  rcases hb with hb | ⟨ci, hmem, h1, h2, h3, h4, h5, h6, h7⟩
  · rcases hl with rfl | hl
    · have hx2 : 2 ≤ x := by
        by_contra hc
        have hx1 : x = 1 := by omega
        subst hx1
        exact hb (Or.inl ⟨0, Nat.zero_le _, Or.inl (by rw [lead_zero])⟩)
      exact ⟨1, by omega, clockA_one.mpr hx2, clockB_one.mpr rfl⟩
    · have hleg : Band k n t x y ∨ OnRow n cs t x y := by
        by_contra hc; exact hl (Or.inl hc)
      have top : ∀ i, i ≤ cs.length → x = row k n i → y + 1 = x + lead k n t n + 2 →
          ∃ c, c < 35 ∧ ClockA n cs t c x ∧ ClockB n cs t c (y + 1) := fun i hi hxr hy =>
        ⟨23, by omega, (clockA_row (by omega) (by omega)).mpr ⟨i, hi, hxr⟩,
          clockB_top.mpr ⟨i, hi, by omega⟩⟩
      rcases hleg with ⟨w, hw, hw'⟩ | ⟨i, hi, hxr, hxy, hle⟩
      · rcases hw' with hy | hy
        · exact absurd (Or.inl ⟨w, hw, Or.inr (by omega)⟩) hb
        · by_cases hrow : IsRow n cs x
          · obtain ⟨i, hi, hxr⟩ := hrow
            have hwn : w = n := by
              by_contra hne
              have h1 := lead_gap (k := k) (n := n) (t := t) (w := w) (w' := n) ht (by omega)
              exact hb (Or.inr ⟨i, hi, hxr, by omega, by omega⟩)
            subst hwn
            exact top i hi hxr (by omega)
          · obtain ⟨m, hm⟩ := lead_ten k n t w
            refine ⟨12 + x % 10, by omega, (clockA_res (by omega) (by omega)).mpr
              ⟨by omega, hrow⟩, (clockB_two (by omega) (by omega)).mpr (by omega)⟩
      · refine top i hi hxr ?_
        by_contra hc
        exact hb (Or.inr ⟨i, hi, hxr, by omega, by omega⟩)
  · refine ⟨25 + 2 * (x - win k n ci.2) + (y + 1 - (x + lead k n t ci.1.r1)), ?_,
      (clockA_un (by omega)).mpr ⟨ci, hmem, ⟨h1, h2, h3, h4⟩, by omega⟩,
      (clockB_un (by omega)).mpr ⟨ci, hmem, ⟨h1, h2, h3, h4⟩, by omega⟩⟩
    omega

/-- In a plane of two counter threads every strip lies in a product. -/
theorem pair_cover {t u x y : ℕ} (hb : BadPair n cs t u x y) :
    ∃ c, c < 5 ∧ PairA n cs t u c x ∧ PairB n cs t u c y := by
  obtain ⟨ci, hmem, hr1, hr2, ⟨e1, e2, s1, s2, s3, s4⟩ | ⟨e1, e2, s1, s2, s3, s4⟩⟩ := hb
  · refine ⟨x - (win k n ci.2 + lead k n t ci.1.r1), by omega,
      ⟨by omega, ci, hmem, hr1, hr2, Or.inl ⟨e1, e2, by omega⟩⟩,
      ⟨by omega, ci, hmem, hr1, hr2, Or.inl ⟨e1, e2, by omega, by omega⟩⟩⟩
  · refine ⟨x - (win k n ci.2 + lead k n t ci.1.r2), by omega,
      ⟨by omega, ci, hmem, hr1, hr2, Or.inr ⟨e1, e2, by omega⟩⟩,
      ⟨by omega, ci, hmem, hr1, hr2, Or.inr ⟨e1, e2, by omega, by omega⟩⟩⟩

variable (n cs)

/-- `tableP` excludes every wall of `table`. -/
theorem coversWalls : CoversWalls (table n cs) (tableP n cs).toMaze := by
  intro i j p q hl hb
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have hl' : p = 0 ∨ ¬Core n cs i.val j.val p q := by
    by_cases hp : p = 0
    · exact Or.inl hp
    · exact Or.inr fun hc => hl ⟨by omega, by omega, b3, b4, hc⟩
  rw [badP_iff]
  by_cases hi : i.val = 0
  · have hj : j.val ≠ 0 := by
      intro hj
      rw [hi, hj] at b5
      exact core_irrefl n cs 0 _ _ b5
    rw [hi] at b5 hl' ⊢
    rw [core_clock_left hj] at b5
    rw [core_clock_left hj] at hl'
    obtain ⟨c, hc, hA, hB⟩ := clock_wall_x (by omega) hl' b5
    exact ⟨⟨c, hc⟩, ⟨b1, by rw [hi] at b2; exact b2, (sideCore_clockA hj _ _).mpr hA⟩,
      ⟨b3, b4, (sideCore_clockB hj _ _).mpr hB⟩⟩
  · by_cases hj : j.val = 0
    · rw [hj] at b5 hl' ⊢
      rw [core_clock_right hi] at b5
      rw [core_clock_right hi] at hl'
      obtain ⟨c, hc, hA, hB⟩ := clock_wall_y (by omega) (by omega) hl' b5
      exact ⟨⟨c, hc⟩, ⟨b1, b2, (sideCore_clockB hi _ _).mpr hB⟩,
        ⟨b3, by rw [hj] at b4; exact b4, (sideCore_clockA hi _ _).mpr hA⟩⟩
    · rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · rw [core_lt hi hlt] at b5
        obtain ⟨c, hc, hA, hB⟩ := pair_cover b5
        exact ⟨⟨c, by omega⟩, ⟨b1, b2, (sideCore_lt hi hlt _ _).mpr hA⟩,
          ⟨b3, b4, (sideCore_gt hi hlt _ _).mpr hB⟩⟩
      · rw [heq] at b5
        exact absurd b5 (core_irrefl n cs _ _ _)
      · rw [core_gt hj hgt] at b5
        obtain ⟨c, hc, hA, hB⟩ := pair_cover b5
        exact ⟨⟨c, by omega⟩, ⟨b1, b2, (sideCore_gt hj hgt _ _).mpr hB⟩,
          ⟨b3, b4, (sideCore_lt hj hgt _ _).mpr hA⟩⟩

variable {n cs}

/-- A run of the product maze to the goal yields an accepting computation. -/
theorem soundP (h : CReach (tableP n cs).toMaze (goal n cs)) : Accepts n cs :=
  sound (cReach_of_coversWalls (M := table n cs) (M' := (tableP n cs).toMaze) (fun _ => rfl)
    (bad_irrefl n cs) (coversWalls n cs) h)

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.lead_ten' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.lead_ten

/-- info: 'Minerva.Process.Deadlock.Clock.clockA_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockA_zero

/-- info: 'Minerva.Process.Deadlock.Clock.clockA_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockA_one

/-- info: 'Minerva.Process.Deadlock.Clock.clockA_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockA_res

/-- info: 'Minerva.Process.Deadlock.Clock.clockA_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockA_row

/-- info: 'Minerva.Process.Deadlock.Clock.clockA_exit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockA_exit

/-- info: 'Minerva.Process.Deadlock.Clock.clockA_un' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockA_un

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_zero

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_one

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_nine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_nine

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_two

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_below' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_below

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_top' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_top

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_exit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_exit

/-- info: 'Minerva.Process.Deadlock.Clock.clockB_un' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clockB_un

/-- info: 'Minerva.Process.Deadlock.Clock.sideCore_clockA' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.sideCore_clockA

/-- info: 'Minerva.Process.Deadlock.Clock.sideCore_clockB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.sideCore_clockB

/-- info: 'Minerva.Process.Deadlock.Clock.sideCore_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.sideCore_lt

/-- info: 'Minerva.Process.Deadlock.Clock.sideCore_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.sideCore_gt

/-- info: 'Minerva.Process.Deadlock.Clock.badP_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.badP_iff

/-- info: 'Minerva.Process.Deadlock.Clock.clock_wall_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clock_wall_x

/-- info: 'Minerva.Process.Deadlock.Clock.clock_wall_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.clock_wall_y

/-- info: 'Minerva.Process.Deadlock.Clock.pair_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.pair_cover

/-- info: 'Minerva.Process.Deadlock.Clock.coversWalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.coversWalls

/-- info: 'Minerva.Process.Deadlock.Clock.soundP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.soundP
