import Anna.Join
import Anna.Strings
import Anna.Repeat

/-! Each character in a compact JSON string uses at most six bytes.
    Repeating an escaped zero realizes that upper bound. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Paths Anna.Pairs Anna.Overlap
open Anna.Characters Anna.Strings

namespace Anna.Quoted

abbrev quote := 34#u8
abbrev StringOf (n : Nat) := Anna.Strings.Quoted (some n)
def wrap (xs : Bytes) : Bytes := quote :: (xs ++ [quote])

theorem character_bound {xs : Bytes} (h : Character xs) : xs.length ≤ 6 := by
  cases xs with
  | nil => cases h
  | cons b xs =>
    rcases h with ⟨_, _, a, tail, eq, len⟩ | ⟨_, escape⟩
    · rw [len]
      unfold Utf8.width
      split_ifs <;> decide
    · cases escape <;> simp

/-- info: 'Anna.Quoted.character_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms character_bound

private theorem body_bound {xs : Bytes} {n : Nat} (h : Body (some n) xs) :
    xs.length ≤ 6 * n + 1 := by
  induction n generalizing xs with
  | zero =>
    cases h with
    | close => exact le_rfl
    | more room => exact (room rfl).elim
  | succ n ih =>
    cases h with
    | close => simp
    | more _ char rest =>
      have head := character_bound char
      have tail := ih rest
      rw [List.length_append]
      omega

theorem length_bound {xs : Bytes} {n : Nat} (h : StringOf n xs) : xs.length ≤ 6 * n + 2 := by
  cases xs with
  | nil => cases h
  | cons b xs => exact Nat.succ_le_succ (body_bound h.2)

/-- info: 'Anna.Quoted.length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms length_bound

private def zeros : Nat → Bytes
  | 0 => [quote]
  | n + 1 => [92#u8, 117#u8, 48#u8, 48#u8, 48#u8, 48#u8] ++ zeros n

private theorem repeat_zero {n m : Nat} (enough : n ≤ m) : Body (some m) (zeros n) := by
  induction n generalizing m with
  | zero => exact .close
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have zero : Character [92#u8, 117#u8, 48#u8, 48#u8, 48#u8, 48#u8] :=
        .inr ⟨rfl, .control (by simp [Escapes.Numeric, Escapes.High, Escapes.Hex])⟩
      exact .more (by simp) zero (ih (Nat.le_of_succ_le_succ enough))

private theorem length_zero (n : Nat) : (zeros n).length = 6 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, ih]; omega

theorem longest_text (n : Nat) : ∃ xs, StringOf n xs ∧ xs.length = 6 * n + 2 :=
  ⟨quote :: zeros n, ⟨rfl, repeat_zero le_rfl⟩, by rw [List.length_cons, length_zero]⟩

/-- info: 'Anna.Quoted.longest_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms longest_text

theorem texts (m n : Std.Usize) :
    ∃ c, Common.texts m n = ok c ∧ Implements (both (StringOf m.val) (StringOf n.val)) c := by
  obtain ⟨k, count, kv⟩ := min_exact m n
  obtain ⟨len, run, size⟩ := repeated_exact (m := 6) (sat_val 6#usize).symm kv
  obtain ⟨c, call, stores⟩ := equal_exact (add size sat_two)
  refine ⟨c, by simp only [Common.texts, count, run, lift, bind_tc_ok, call],
    _, stores, Exact.same _ ?_ ?_⟩
  · rintro a b z ⟨first, second⟩ left right
    have l := left.length_le.trans (length_bound first)
    have r := right.length_le.trans (length_bound second)
    omega
  · exact ⟨quote :: zeros (min m.val n.val),
      ⟨⟨rfl, repeat_zero (min_le_left _ _)⟩, ⟨rfl, repeat_zero (min_le_right _ _)⟩⟩,
      by rw [List.length_cons, length_zero]⟩

/-- info: 'Anna.Quoted.texts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms texts

end Anna.Quoted
