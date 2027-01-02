import Anna.ShapeReads

/-! A complete digit run may itself prefix a longer integer. It is
    already whole at EOF and can await a delimiter inside a container. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Anna.Paths Anna.Spellings Anna.Numerals
open Anna.Numbers (Digit)
open Anna.Integers (Input Reply Stopped)
open Anna.Search (Language Admits)

namespace Anna.ShapeReads

private theorem monotone (xs ys : Bytes) : value xs ≤ value (xs ++ ys) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.cons_append, value, value]
    exact Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by simp))) ih

private theorem smaller {limit : Nat} {xs ys : Bytes} (more : Positive limit (xs ++ ys))
    (ne : xs ≠ []) : Positive limit xs := by
  cases xs with
  | nil => contradiction
  | cons b xs =>
    obtain ⟨_, _, eq, lo, hi, digits, le⟩ := more
    cases eq
    exact ⟨_, _, rfl, lo, hi, fun d mem => digits d (List.mem_append_left _ mem),
      (monotone _ _).trans le⟩

private theorem truncate {limit : Nat} {xs ys : Bytes} (more : Natural limit (xs ++ ys))
    (ne : xs ≠ []) : Natural limit xs := by
  rcases more with zero | pos
  · rcases List.append_eq_singleton_iff.mp zero with ⟨bad, _⟩ | ⟨h, _⟩
    · contradiction
    · exact .inl h
  · exact .inr (smaller pos ne)

private theorem integer_prefix {signed : Bool} {xs ys : Bytes} (more : Integer signed (xs ++ ys))
    (ne : xs ≠ []) (minus : xs ≠ [45#u8]) : Integer signed xs := by
  cases signed with
  | false => exact truncate more ne
  | true =>
    rcases more with pos | ⟨ds, eq, neg⟩
    · exact .inl (truncate pos ne)
    cases xs with
    | nil => contradiction
    | cons b xs =>
      cases eq
      exact .inr ⟨xs, rfl, smaller neg (by simpa using minus)⟩

variable {S F : Type} {src : Source S F} {s : S}

private theorem digits_prefix (built : Built src s) {b : Std.U8} {xs ys : Bytes}
    (more : src.writes s ((b :: xs) ++ ys)) (num : Numeric ((b :: xs) ++ ys))
    (minus : b :: xs ≠ [45#u8]) : src.writes s (b :: xs) := by
  induction built with
  | @node s k o shape stored fold spec live children ih =>
    have lead := ((sound (.node shape stored fold spec live children)).2 b).mpr ⟨xs ++ ys, more⟩
    obtain ⟨_, get, eq⟩ := Tokens.opening src.cached k
    rw [stored] at get
    cases get
    rw [fold, eq] at lead
    rw [spec] at more ⊢
    cases k with
    | Count => exact integer_prefix (signed := false) more (by simp) minus
    | Int => exact integer_prefix (signed := true) more (by simp) minus
    | Nullable v =>
      rcases more with null | good
      · rw [null] at num
        simp [Numeric, Digit] at num
      · exact .inr (ih v rfl good)
    | AnyOf vs =>
      obtain ⟨v, mem, good⟩ := more
      exact ⟨v, mem, ih v mem good⟩
    | Text | Hex | Bool | Name | Record | List =>
      simp only [Tokens.Starts] at lead
      simp only [List.cons_append, Numeric, Digit] at num
      omega

theorem admits (built : Built src s) (xs : Bytes) :
    Admits (src.writes s) xs ↔ src.writes s xs ∨ Hit (src.writes s) xs none := by
  constructor
  · rintro ⟨_, written, tail, rfl⟩
    by_cases full : src.writes s xs
    · exact .inl full
    have ne : tail ≠ [] := fun eq => full (by simpa [eq] using written)
    refine .inr ⟨_, written, List.prefix_append _ _, by simp [List.length_pos_iff, ne], ?_⟩
    intro num
    cases xs with
    | nil => exact .inl rfl
    | cons b xs => exact .inr (by_contra fun minus => full (digits_prefix built written num minus))
  · rintro (whole | ⟨_, valid, pre, _⟩)
    · exact ⟨_, whole, List.prefix_refl _⟩
    · exact ⟨_, valid, pre⟩

/-- info: 'Anna.ShapeReads.admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admits

end Anna.ShapeReads
