import Anna.Bulk
import Anna.ScalarClass

/-! The arithmetic language of widths describes precisely the lengths
    of complete UTF-8 strings over a class without ASCII. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.classes Anna.Classes Anna.Utf8

namespace Anna.Bulk

def Realizes (a : Class) (s : Widths) := ∀ w, Has s w ↔ Multibyte a w

theorem widths (a : Class) : ∃ s, Realizes a s := by
  obtain ⟨two, _, h₂⟩ := scalar a 2#usize
  obtain ⟨three, _, h₃⟩ := scalar a 3#usize
  obtain ⟨four, _, h₄⟩ := scalar a 4#usize
  refine ⟨⟨two, three, four⟩, ?_⟩
  intro w
  simp only [Has, h₂, h₃, h₄]
  constructor
  · rintro (⟨valid, rfl⟩ | ⟨valid, rfl⟩ | ⟨valid, rfl⟩) <;> exact valid
  · intro h
    have bounds : 2 ≤ w ∧ w ≤ 4 := by
      obtain ⟨lo, xs, ⟨_, x, rest, _, len⟩, eq, _⟩ := h
      unfold width at len
      split_ifs at len <;> omega
    rcases (show w = 2 ∨ w = 3 ∨ w = 4 by omega) with rfl | rfl | rfl
    · exact .inl ⟨h, rfl⟩
    · exact .inr (.inl ⟨h, rfl⟩)
    · exact .inr (.inr ⟨h, rfl⟩)

/-- info: 'Anna.Bulk.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widths

def Writes (a : Class) (n : Nat) : Prop :=
  ∃ xs, Text xs ∧ xs.length = n ∧ ∀ b ∈ xs, Allows a b

def NonAscii (a : Class) : Prop := ¬ Share a (.Range 0#u8 127#u8)

variable {a : Class} {s : Widths}

private theorem empty (a : Class) : Writes a 0 := ⟨[], .empty, rfl, by simp⟩

private theorem join {m n : Nat} (l : Writes a m) (r : Writes a n) : Writes a (m + n) := by
  obtain ⟨xs, x, rfl, left⟩ := l
  obtain ⟨ys, y, rfl, right⟩ := r
  refine ⟨xs ++ ys, (text_append x _).mpr y, List.length_append, ?_⟩
  intro b mem
  exact (List.mem_append.mp mem).elim (left b) (right b)

private theorem copies {w k : Nat} (valid : Realizes a s)
    (permit : 0 < k → Has s w) : Writes a (w * k) := by
  induction k with
  | zero => simpa using empty a
  | succ k ih =>
    obtain ⟨_, xs, val, len, good⟩ := (valid _).mp (permit (by omega))
    rw [Nat.mul_succ]
    exact join (ih (fun _ => permit (by omega))) ⟨xs, val.1, len, good⟩

theorem spells (valid : Realizes a s) {n : Nat} (h : Reach s n) : Writes a n := by
  obtain ⟨i, j, k, hi, hj, hk, rfl⟩ := h
  apply join (join (copies valid ?_) (copies valid ?_)) (copies valid ?_)
  · intro pos
    exact .inl ⟨Bool.eq_true_of_not_eq_false (fun off => pos.ne' (hi off)), rfl⟩
  · intro pos
    exact .inr (.inl ⟨Bool.eq_true_of_not_eq_false (fun off => pos.ne' (hj off)), rfl⟩)
  · intro pos
    exact .inr (.inr ⟨Bool.eq_true_of_not_eq_false (fun off => pos.ne' (hk off)), rfl⟩)

/-- info: 'Anna.Bulk.spells' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms spells

private theorem whole (valid : Realizes a s) (w : Std.Usize) (x y : Std.U8)
    (l : Allows a x) (r : Allows a y) (h : Leading x y w.val) : Reach s w.val := by
  have pair := (supported _ _).mpr ⟨x, y, l, r, h⟩
  have member := (valid _).mpr ((multibyte_exact _ _).mp pair)
  simpa using tile member 1

theorem reach_exact (valid : Realizes a s) (no : NonAscii a) (n : Nat) :
    Reach s n ↔ Writes a n := by
  refine ⟨spells valid, ?_⟩
  rintro ⟨xs, text, rfl, good⟩
  induction text with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | @one x _ lo _ _ =>
    exact (no ⟨x, good _ (by simp), Nat.zero_le _, lo⟩).elim
  | @two x y _ lead t _ ih =>
    have h := whole valid 2#usize x y (good _ (by simp)) (good _ (by simp)) (.inl ⟨rfl, lead, t⟩)
    exact (ih (fun b mem => good b (by simp [mem]))).add h
  | @three x y _ _ lead _ _ ih =>
    have h := whole valid 3#usize x y (good _ (by simp)) (good _ (by simp)) (.inr (.inl ⟨rfl, lead⟩))
    exact (ih (fun b mem => good b (by simp [mem]))).add h
  | @four x y _ _ _ lead _ _ _ ih =>
    have h := whole valid 4#usize x y (good _ (by simp)) (good _ (by simp)) (.inr (.inr ⟨rfl, lead⟩))
    exact (ih (fun b mem => good b (by simp [mem]))).add h

/-- info: 'Anna.Bulk.reach_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reach_exact

end Anna.Bulk
