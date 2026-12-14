import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Tactic.Linarith

/-!
# Counting critical roots at budget four

The exceptional vertices split into those within two steps of the start
(`l`), those within two steps of the end (`r`), and the remainder (`z`).
The quadratic term pays for exceptional pairs and the extra mixed roots
at vertices used in both roles. The count uses a single lost ordinary
root whenever such a vertex occurs.
-/

namespace Lupum.Order.Checkpoint

private theorem balanced (l r : ℕ) : l * r ≤ (l + r) ^ 2 / 4 := by
  have := four_mul_le_sq_add l r
  rw [mul_assoc] at this
  omega

private theorem shifted (l r : ℕ) : l * r + l ≤ (l + r) ^ 2 / 4 + r + 1 := by
  have : 4 * (l * r + l) ≤ (l + r) ^ 2 + 4 * (r + 1) := by
    linarith only [four_mul_le_sq_add l (r + 2)]
  omega

private theorem residual (m z : ℕ) (hm : 2 ≤ m) :
    m ^ 2 / 4 + z ≤ (m + z) ^ 2 / 4 := by
  have : m ^ 2 + 4 * z ≤ (m + z) ^ 2 := by
    linarith only [Nat.mul_le_mul_right z hm, Nat.zero_le (z ^ 2)]
  omega

/-- The four-block upper bound from the root counts. The two distance-two
classes have sizes `a` and `c`. Their product counts missing exceptional
pairs. The double roles of types (2,3), (3,2) and (3,3) contribute `x`,
`y` and `w`. When the opposite distance-two class is empty, `left` or
`right` supplies a saving for every vertex on that side. -/
theorem four_count {l r z a c x y w oo mixed pairs : ℕ}
    (ha : a ≤ l) (hc : c ≤ r) (hx : x ≤ a) (hy : y ≤ c) (hw : w ≤ z)
    (ordinary : oo ≤ 4) (lost : 0 < x + y + w → oo ≤ 3)
    (cross : pairs + a * c ≤ l * r)
    (roles : mixed ≤ l + r + z + (x + y + w))
    (left : 0 < x → c = 0 → mixed + r ≤ l + r + z + (x + y + w))
    (right : 0 < y → a = 0 → mixed + l ≤ l + r + z + (x + y + w)) :
    oo + mixed + pairs ≤ 4 + (l + r + z) + (l + r + z) ^ 2 / 4 := by
  by_cases hm : 2 ≤ l + r
  · have pay := residual (l + r) z hm
    have base := balanced l r
    by_cases hd : 0 < x + y + w
    · have save := lost hd
      by_cases ac : 0 < a ∧ 0 < c
      · have gap : a + c ≤ a * c + 1 := by
          obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le ac.1
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ac.2
          rw [hi, hj]
          linarith only [Nat.zero_le (i * j)]
        omega
      · by_cases dx : 0 < x
        · have := left dx (by omega)
          have := shifted l r
          omega
        · by_cases dy : 0 < y
          · have := right dy (by omega)
            have rev := shifted r l
            rw [mul_comm r l, add_comm r l] at rev
            omega
          · omega
    · omega
  · have empty : l * r = 0 := by
      rcases (show l = 0 ∨ r = 0 by omega) with h | h <;> simp [h]
    have small : 4 * (l + r + z) ≤ (l + r + z) ^ 2 + 4 := by
      linarith only [two_mul_le_add_sq (l + r + z) 2]
    omega

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.four_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.four_count
