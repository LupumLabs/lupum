import Anna.Join
import Anna.Numbers

/-! Concrete compact decimal spellings in the u64 and i64 domains.
    Leading zeroes and negative zero are excluded. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Paths Anna.Overlap Anna.Pairs
open Anna.Numbers (Digit)

namespace Anna.Numerals

def BoolWord (xs : Bytes) : Prop :=
  xs = [116#u8, 114#u8, 117#u8, 101#u8] ∨
  xs = [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]

def value : Bytes → Nat
  | [] => 0
  | b :: xs => (b.val - 48) * 10 ^ xs.length + value xs

def Positive (limit : Nat) (xs : Bytes) : Prop :=
  ∃ b tail, xs = b :: tail ∧ 49 ≤ b.val ∧ b.val ≤ 57 ∧
    (∀ d ∈ tail, Digit d) ∧ value xs ≤ limit

def Natural (limit : Nat) (xs : Bytes) : Prop := xs = [48#u8] ∨ Positive limit xs

def Integer (signed : Bool) (xs : Bytes) : Prop :=
  if signed then
    Natural (2 ^ 63 - 1) xs ∨ ∃ ds, xs = 45#u8 :: ds ∧ Positive (2 ^ 63) ds
  else Natural (2 ^ 64 - 1) xs

private theorem small (n : Nat) (le : n ≤ 20) : sat n = n := by
  unfold sat
  rw [UScalar.max, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> simp [*] <;> omega

private theorem bound {limit : Nat} {xs : Bytes} (h : Positive limit xs)
    (k : Nat) (fits : limit < 10 ^ k) : xs.length ≤ k := by
  obtain ⟨b, tail, rfl, nonzero, _, _, upper⟩ := h
  rw [List.length_cons]
  apply Nat.succ_le_of_lt
  by_contra! le
  have pow := Nat.pow_le_pow_right (by decide : 0 < 10) le
  have hi : 10 ^ tail.length ≤ value (b :: tail) := by
    rw [value]
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)
  omega

private theorem zeroes (n : Nat) : value (List.replicate n 48#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

private def power (n : Nat) : Bytes := 49#u8 :: List.replicate n 48#u8

private theorem positive {n limit : Nat} (le : 10 ^ n ≤ limit) : Positive limit (power n) := by
  refine ⟨_, _, rfl, by decide, by decide, ?_, ?_⟩
  · intro d h
    have eq := (List.mem_replicate.mp h).2
    subst d
    simp [Digit]
  · simpa [power, value, zeroes] using le

private theorem size {signed : Bool} {xs : Bytes} (h : Integer signed xs) : xs.length ≤ 20 := by
  cases signed
  · rcases h with rfl | pos
    · simp
    · exact bound pos 20 (by decide)
  · rcases h with (rfl | pos) | ⟨ds, rfl, pos⟩
    · simp
    · exact bound pos 20 (by decide)
    · exact Nat.succ_le_succ (bound pos 19 (by decide))

private theorem lead {limit : Nat} {b : Std.U8} {xs : Bytes}
    (h : Natural limit (b :: xs)) : Digit b := by
  rcases h with eq | ⟨a, _, eq, lo, hi, _⟩
  · cases eq; simp [Digit]
  · cases eq; exact ⟨by omega, hi⟩

private theorem mixed : Exact (both (Integer false) (Integer true)) (.same 19) := by
  apply Exact.same
  · rintro a b z ⟨unsigned, signed⟩ left right
    rcases signed with (rfl | pos) | ⟨ds, rfl, _⟩
    · have := right.length_le
      simp only [List.length_singleton] at this
      omega
    · exact right.length_le.trans (bound pos 19 (by decide))
    · cases z with
      | nil => simp
      | cons c tail =>
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp right
        obtain ⟨rest, rfl⟩ := left
        have first : Digit 45#u8 := lead (limit := 2 ^ 64 - 1) unsigned
        simp [Digit] at first
  · exact ⟨power 18, ⟨.inr (positive (by decide)), .inl (.inr (positive (by decide)))⟩,
      by simp [power]⟩

theorem integer_max (signed : Bool) :
    Exact (both (Integer signed) (Integer signed)) (.same 20) := by
  apply Exact.same
  · exact fun pair pre _ => pre.length_le.trans (size pair.1)
  cases signed
  · have h : Integer false (power 19) := .inr (positive (by decide))
    exact ⟨_, ⟨h, h⟩, by simp [power]⟩
  · have h : Integer true (45#u8 :: power 18) := .inr ⟨_, rfl, positive (by decide)⟩
    exact ⟨_, ⟨h, h⟩, by simp [power]⟩

/-- info: 'Anna.Numerals.integer_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integer_max

theorem boolean_exact :
    ∃ c, Common.booleans = ok c ∧ Implements (both BoolWord BoolWord) c := by
  obtain ⟨c, run, stores⟩ := equal_exact (n := 5#usize) (length := 5) (by rw [small _ (by decide)]; rfl)
  refine ⟨c, run, _, stores, Exact.same _ ?_ ?_⟩
  · rintro _ _ _ ⟨rfl | rfl, _⟩ left _ <;> exact left.length_le.trans (by decide)
  · exact ⟨_, ⟨.inr rfl, .inr rfl⟩, rfl⟩

/-- info: 'Anna.Numerals.boolean_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boolean_exact

theorem integer_exact (a b : Bool) :
    ∃ c, Common.integers a b = ok c ∧ Implements (both (Integer a) (Integer b)) c := by
  obtain ⟨wide, run, stores⟩ := equal_exact (n := 20#usize) (length := 20)
    (by rw [small _ (by decide)]; rfl)
  obtain ⟨narrow, cross, span⟩ := equal_exact (n := 19#usize) (length := 19)
    (by rw [small _ (by decide)]; rfl)
  cases a <;> cases b <;> simp only [Common.integers, reduceCtorEq, ite_true, ite_false, bind_tc_ok]
  · exact ⟨_, run, _, stores, integer_max false⟩
  · exact ⟨_, cross, _, span, mixed⟩
  · exact ⟨_, cross, _, span, mixed.symm.congr fun _ _ => and_comm⟩
  · exact ⟨_, run, _, stores, integer_max true⟩

/-- info: 'Anna.Numerals.integer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integer_exact

end Anna.Numerals
