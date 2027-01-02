import Anna.JsonSkip

/-! Shorten the first whole characters covering the skipped bytes.
    Any partial escape and every visible byte stay in place. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Anna.Paths Anna.Characters Anna.JsonSkip Anna.Strings

namespace Anna.TextSkip

variable {parts : List Bytes} {n : Nat}

private theorem widths {x : Bytes} (valid : Character x) : x.length ≤ 6 ∧ x.length ≠ 5 := by
  refine ⟨Quoted.character_bound valid, ?_⟩
  cases x with
  | nil => cases valid
  | cons b xs =>
    rcases valid with ⟨_, _, _, _, _, len⟩ | ⟨_, escape⟩
    · rw [len]
      unfold Utf8.width
      split_ifs <;> decide
    · cases escape <;> simp

private theorem gap (ok : Spells Character parts) :
    parts.flatten.length ≤ 6 * parts.length ∧ parts.flatten.length + 1 ≠ 6 * parts.length := by
  induction parts with
  | nil => decide
  | cons a ps ih =>
    have head := widths (ok a (by simp))
    have tail := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    rw [List.flatten_cons, List.length_append, List.length_cons]
    omega

private def zero : Bytes := [92#u8, 117#u8, 48#u8, 48#u8, 48#u8, 48#u8]

private theorem escaped : Character zero :=
  .inr ⟨rfl, .control (by simp [Escapes.Numeric, Escapes.High, Escapes.Hex])⟩

private theorem short (n : Nat) (small : n ≤ 5) :
    ∃ ps, Spells Character ps ∧ ps.flatten.length = n ∧
      ps.length ≤ (if n = 0 then 0 else if n = 5 then 2 else 1) := by
  have one : Character [65#u8] :=
    .inl ⟨by unfold Raw; decide, .one (by decide) .empty, _, _, rfl, rfl⟩
  have two : Character [92#u8, 92#u8] := .inr ⟨rfl, .short (by simp [Escapes.Short])⟩
  have three : Character [225#u8, 128#u8, 128#u8] :=
    .inl ⟨by unfold Raw; decide, .three (.inr (.inl (by decide))) (by decide) .empty, _, _, rfl, rfl⟩
  have four : Character [241#u8, 128#u8, 128#u8, 128#u8] :=
    .inl ⟨by unfold Raw; decide, .four (.inr (.inl (by decide))) (by decide) (by decide) .empty,
      _, _, rfl, rfl⟩
  match n with
  | 0 => exact ⟨[], by simp [Spells]⟩
  | 1 => exact ⟨[[65#u8]], by simp [Spells, one]⟩
  | 2 => exact ⟨[[92#u8, 92#u8]], by simp [Spells, two]⟩
  | 3 => exact ⟨[[225#u8, 128#u8, 128#u8]], by simp [Spells, three]⟩
  | 4 => exact ⟨[[241#u8, 128#u8, 128#u8, 128#u8]], by simp [Spells, four]⟩
  | 5 => exact ⟨[[65#u8], [241#u8, 128#u8, 128#u8, 128#u8]], by simp [Spells, one, four]⟩
  | _ + 6 => omega

private theorem split (ok : Spells Character parts) (size : n ≤ parts.flatten.length) :
    ∃ first rest, parts = first ++ rest ∧ n ≤ first.flatten.length ∧ first.flatten.length ≤ n + 5 := by
  induction parts generalizing n with
  | nil => exact ⟨[], [], rfl, size, by simp⟩
  | cons x xs ih =>
    by_cases empty : n = 0
    · exact ⟨[], x :: xs, rfl, by simp [empty], by simp⟩
    have h := widths (ok x (by simp))
    by_cases enough : n ≤ x.length
    · exact ⟨[x], xs, rfl, by simpa using enough, by simp; omega⟩
    rw [List.flatten_cons, List.length_append] at size
    obtain ⟨l, r, eq, low, high⟩ := ih
      (fun y hy => ok y (List.mem_cons_of_mem _ hy)) (n := n - x.length) (by omega)
    exact ⟨x :: l, r, by rw [eq]; rfl, by rw [List.flatten_cons, List.length_append]; omega,
      by rw [List.flatten_cons, List.length_append]; omega⟩

private theorem compress {k : Nat} (valid : Spells Character parts)
    (low : 6 * k ≤ parts.flatten.length) (high : parts.flatten.length ≤ 6 * k + 5) :
    ∃ ps, Spells Character ps ∧ ps.length + k ≤ parts.length ∧
      parts.flatten.length = ps.flatten.length + 6 * k := by
  obtain ⟨ps, ok, len, count⟩ := short (parts.flatten.length - 6 * k) (by omega)
  have := gap valid
  refine ⟨ps, ok, ?_, by omega⟩
  split_ifs at count <;> omega

private theorem preserve {k : Nat} (count : k ≤ n) {trailer rest : Bytes} {offset : Nat}
    (covered : k = 0 ∨ 6 * k + 5 ≤ offset - trailer.length) :
    Beyond Character n trailer offset rest ↔
      Beyond Character (n - k) trailer (offset - 6 * k) rest := by
  rcases covered with rfl | room
  · simp
  constructor
  · rintro ⟨parts, cap, valid, past⟩
    have total := past.1
    rw [List.length_append] at total
    obtain ⟨left, right, rfl, lo, hi⟩ := split valid (n := 6 * k) (by omega)
    obtain ⟨first, tail⟩ := spells_append.mp valid
    obtain ⟨ps, ok, saved, width⟩ := compress first lo hi
    rw [List.length_append] at cap
    refine ⟨ps ++ right, by rw [List.length_append]; omega, spells_append.mpr ⟨ok, tail⟩, ?_⟩
    rw [List.flatten_append, List.append_assoc] at past ⊢
    exact (shorten (by omega) width).mp past
  · have size : k * zero.length = 6 * k := Nat.mul_comm k 6
    rw [← size]
    exact prepend escaped count (by omega)

def BodyPast (cap : Nat) (trailer : Bytes) (offset : Nat) (rest : Bytes) : Prop :=
  ∃ xs, Body (some cap) xs ∧ Past (xs ++ trailer) offset rest

private theorem spells_body {xs : Bytes} :
    Body (some n) xs ↔ ∃ ps, ps.length ≤ n ∧ Spells Character ps ∧ xs = ps.flatten ++ [34#u8] := by
  induction n generalizing xs with
  | zero =>
    constructor
    · intro h
      cases h with
      | close => exact ⟨[], by simp [Spells]⟩
      | more ne => exact (ne rfl).elim
    · rintro ⟨ps, len, _, rfl⟩
      have nil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ps
      exact .close
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | close => exact ⟨[], by simp [Spells]⟩
      | @more _ x y _ char body =>
        obtain ⟨ps, lim, ok, rfl⟩ := ih.mp body
        exact ⟨x :: ps, Nat.succ_le_succ lim, by simpa [Spells] using And.intro char ok,
          by simp⟩
    · rintro ⟨_ | ⟨x, ps⟩, len, ok, rfl⟩
      · exact .close
      · rw [List.flatten_cons, List.append_assoc]
        apply Body.more (by simp) (ok x (by simp))
        exact ih.mpr ⟨ps, Nat.le_of_succ_le_succ len,
          fun p mem => ok p (List.mem_cons_of_mem _ mem), rfl⟩

private theorem pending {trailer rest : Bytes} {offset : Nat} :
    BodyPast n trailer offset rest ↔ Beyond Character n (34#u8 :: trailer) offset rest := by
  constructor
  · rintro ⟨s, chars, past⟩
    obtain ⟨ps, len, ok, rfl⟩ := spells_body.mp chars
    exact ⟨ps, len, ok, by simpa only [List.append_assoc, List.singleton_append] using past⟩
  · rintro ⟨ps, len, ok, past⟩
    exact ⟨_, spells_body.mpr ⟨ps, len, ok, rfl⟩, by rwa [List.append_assoc]⟩

theorem text_preserves (chars room : Std.Usize) (trailer : Bytes) (offset : Nat)
    (reserved : room.val ≤ offset - (trailer.length + 1)) :
    ∃ step, anna.skip.text_skip chars room = ok step ∧ step.bytes.val ≤ offset ∧
      ∀ rest, BodyPast chars.val trailer offset rest ↔
        BodyPast step.left.val trailer (offset - step.bytes.val) rest := by
  obtain ⟨step, run, left, bytes, safe⟩ := text_exact chars room
  refine ⟨step, run, by omega, ?_⟩
  intro rest
  rw [pending, pending, left, bytes]
  exact preserve (min_le_left _ _) (by rw [List.length_cons]; omega)

/-- info: 'Anna.TextSkip.text_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms text_preserves

end Anna.TextSkip
