import Anna.Funs

/-! Removing a whole multiple of an available scalar width preserves
    reachability throughout the final six bytes of a common run. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP

namespace Anna.Bulk

structure Widths where
  two : Bool
  three : Bool
  four : Bool

def Has (s : Widths) (w : Nat) : Prop :=
  (s.two = true ∧ w = 2) ∨ (s.three = true ∧ w = 3) ∨ (s.four = true ∧ w = 4)

def Reach (s : Widths) (n : Nat) : Prop :=
  ∃ a b c : Nat, (s.two = false → a = 0) ∧ (s.three = false → b = 0) ∧
    (s.four = false → c = 0) ∧ n = 2 * a + 3 * b + 4 * c

private theorem pairs (n : Nat) (large : 6 ≤ n) : ∃ a b : Nat, n = 2 * a + 3 * b := by
  by_cases even : n % 2 = 0
  · exact ⟨n / 2, 0, by omega⟩
  · exact ⟨(n - 3) / 2, 1, by omega⟩

private theorem triples (n : Nat) (large : 6 ≤ n) : ∃ b c : Nat, n = 3 * b + 4 * c := by
  exact ⟨(n - 4 * (n % 3)) / 3, n % 3, by omega⟩

def period (s : Widths) : Nat :=
  if s.three then (if s.two || s.four then 1 else 3) else (if s.two then 2 else 4)

theorem residues (s : Widths) (w n : Nat) (valid : Has s w) (large : 6 ≤ n) :
    Reach s n ↔ period s ∣ n := by
  obtain ⟨x, y, z⟩ := s
  cases x <;> cases y <;> cases z <;> simp [Has, Reach, period] at valid ⊢
  all_goals
    first
    | exact triples n large
    | exact pairs n large
    | obtain ⟨a, b, eq⟩ := pairs n large; exact ⟨a, b, 0, by omega⟩
    | constructor
      · rintro ⟨a, c, eq⟩; omega
      · intro h; exact ⟨n / 2, 0, by omega⟩
    | rfl

/-- info: 'Anna.Bulk.residues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms residues

theorem available {s : Widths} {w : Nat} (h : Has s w) : 2 ≤ w ∧ w ≤ 4 := by
  unfold Has at h
  omega

/-- info: 'Anna.Bulk.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms available

theorem tile {s : Widths} {w : Nat} (h : Has s w) (k : Nat) : Reach s (k * w) := by
  rcases h with ⟨two, rfl⟩ | ⟨three, rfl⟩ | ⟨four, rfl⟩
  · exact ⟨k, 0, 0, by simp [two, Nat.mul_comm]⟩
  · exact ⟨0, k, 0, by simp [three, Nat.mul_comm]⟩
  · exact ⟨0, 0, k, by simp [four, Nat.mul_comm]⟩

/-- info: 'Anna.Bulk.tile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms tile

theorem Reach.add {s : Widths} {m n : Nat} (l : Reach s m) (r : Reach s n) :
    Reach s (m + n) := by
  obtain ⟨a, b, c, u, v, w, left⟩ := l
  obtain ⟨d, e, f, x, y, z, right⟩ := r
  refine ⟨a + d, b + e, c + f, ?_, ?_, ?_, by omega⟩
  · intro no; simp [u no, x no]
  · intro no; simp [v no, y no]
  · intro no; simp [w no, z no]

/-- info: 'Anna.Bulk.Reach.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Reach.add

theorem near {s : Widths} {w : Nat} (h : Has s w) (bound : Nat) :
    ∃ k, Reach s k ∧ k ≤ bound ∧ bound ≤ k + 3 := by
  have width := available h
  have small := Nat.mod_lt bound (show 0 < w by omega)
  have total := Nat.mod_add_div bound w
  rw [Nat.mul_comm] at total
  exact ⟨_, tile h (bound / w), by omega, by omega⟩

/-- info: 'Anna.Bulk.near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms near

end Anna.Bulk
