import Anna.Escapes
import Anna.Scalars

/-! A compact JSON string character has exactly one spelling, raw or escaped. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open core.result.Result.Insts
open anna.json anna.prefix Anna.Paths Anna.Search

namespace Anna.Characters

def Raw (b : Std.U8) := 32 ≤ b.val ∧ b.val ≠ 34 ∧ b.val ≠ 92

def Character : Language
  | [] => False
  | b :: xs => (Raw b ∧ Scalars.Scalar (b :: xs)) ∨ (b = 92#u8 ∧ Escapes.Escape xs)

theorem prefix_free {x y : Bytes} (a : Character x) (b : Character y) (p : x <+: y) :
    x = y := by
  cases x with
  | nil => cases a
  | cons h xs =>
    cases y with
    | nil => cases b
    | cons k ys =>
      obtain ⟨rfl, tail⟩ := List.cons_prefix_cons.mp p
      rcases a with ⟨raw, ax⟩ | ⟨rfl, ax⟩ <;> rcases b with ⟨raw', by'⟩ | ⟨eq, by'⟩
      · exact Scalars.prefix_free ax by' p
      · subst h; exact False.elim (raw.2.2 rfl)
      · exact False.elim (raw'.2.2 rfl)
      · rw [Escapes.prefix_free ax by' tail]

/-- info: 'Anna.Characters.prefix_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prefix_free

theorem starts {xs : Bytes} (c : Character xs) : ∃ b ys, xs = b :: ys ∧ b ≠ 34#u8 := by
  cases xs with
  | nil => cases c
  | cons b ys =>
    refine ⟨b, ys, rfl, ?_⟩
    rintro rfl
    rcases c with ⟨raw, _⟩ | ⟨eq, _⟩
    · exact raw.2.1 rfl
    · cases eq

/-- info: 'Anna.Characters.starts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms starts

private theorem ascii {b : Std.U8} (raw : Raw b) (small : b.val < 128) : Character [b] := by
  refine .inl ⟨raw, .one ?_ .empty, b, [], rfl, ?_⟩
  · omega
  · simp [Utf8.width, show b.val ≤ 127 by omega]

private theorem invalid {b : Std.U8} {xs : Bytes} (bad : b.val < 32 ∨ b.val = 34) :
    Reads Character (b :: xs) (.Err .Foreign) := by
  have no {ys : Bytes} (c : Character (b :: ys)) : False := by
    rcases c with ⟨raw, _⟩ | ⟨rfl, _⟩
    · unfold Raw at raw
      omega
    · simp at bad
  constructor
  · rintro ⟨(_ | ⟨k, ys⟩), h, pre⟩
    · cases h
    obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp pre
    exact no h
  · rintro ⟨(_ | ⟨k, ys⟩), h, pre⟩
    · cases h
    obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp pre
    exact no h

private theorem raw_read {b : Std.U8} {xs : Bytes} {r : Read}
    (raw : Raw b) (h : Reads Scalars.Scalar (b :: xs) r) : Reads Character (b :: xs) r := by
  have plain {ys : Bytes} (c : Character (b :: ys)) : Scalars.Scalar (b :: ys) := by
    rcases c with ⟨_, s⟩ | ⟨rfl, _⟩
    · exact s
    · exact False.elim (raw.2.2 rfl)
  cases r with
  | Ok n =>
    obtain ⟨(_ | ⟨k, ys⟩), good, p, size⟩ := h
    · obtain ⟨_, _, _, eq, _⟩ := good; cases eq
    obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp p
    exact ⟨k :: ys, .inl ⟨raw, good⟩, p, size⟩
  | Err e =>
    cases e with
    | Cut =>
      obtain ⟨(_ | ⟨k, ys⟩), good, p, size⟩ := h
      · obtain ⟨_, _, _, eq, _⟩ := good; cases eq
      obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp p
      exact ⟨b :: ys, .inl ⟨raw, good⟩, p, size⟩
    | Foreign =>
      constructor
      · rintro ⟨(_ | ⟨k, ys⟩), c, p⟩
        · cases c
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp p
        exact h.1 ⟨_, plain c, p⟩
      · rintro ⟨(_ | ⟨k, ys⟩), c, p⟩
        · cases c
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp p
        exact h.2 ⟨_, plain c, p⟩

private theorem escaped_stop {xs : Bytes} {e : Stop}
    (h : Reads Escapes.Escape xs (.Err e)) :
    Reads Character (92#u8 :: xs) (.Err e) := by
  have unescape {ys : Bytes} (c : Character (92#u8 :: ys)) : Escapes.Escape ys := by
    rcases c with ⟨raw, _⟩ | ⟨_, esc⟩
    · exact False.elim (raw.2.2 rfl)
    · exact esc
  cases e with
  | Cut =>
    obtain ⟨ys, good, p, size⟩ := h
    exact ⟨92#u8 :: ys, .inr ⟨rfl, good⟩, List.cons_prefix_cons.mpr ⟨rfl, p⟩,
      by simpa using size⟩
  | Foreign =>
    constructor
    · rintro ⟨(_ | ⟨b, ys⟩), c, p⟩
      · cases c
      obtain ⟨rfl, pre⟩ := List.cons_prefix_cons.mp p
      exact h.1 ⟨_, unescape c, pre⟩
    · rintro ⟨(_ | ⟨b, ys⟩), c, p⟩
      · cases c
      obtain ⟨rfl, pre⟩ := List.cons_prefix_cons.mp p
      exact h.2 ⟨_, unescape c, pre⟩

theorem character_exact (input : Slice Std.U8) :
    ∃ r, character input = ok r ∧ Reads Character input.val r := by
  simp only [character, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases eq : input.val with
  | nil =>
    have empty : input.length = 0 := by simp [Slice.length, eq]
    simp only [empty, ite_true]
    exact ⟨_, rfl, [32#u8], ascii (by simp [Raw]) (by decide), List.nil_prefix, by simp⟩
  | cons b xs =>
    have ne : input.length ≠ 0 := by simp [Slice.length, eq]
    have pos : 0 < input.val.length := by simp [eq]
    obtain ⟨a, read, val⟩ := spec_imp_exists (input.index_usize_spec 0#usize pos)
    have same : a = b := by simp [val, eq]
    rw [same] at read
    simp only [ne, ite_false, read, bind_tc_ok]
    by_cases ctrl : b < 32#u8
    · simp only [ctrl, ite_true]
      exact ⟨_, rfl, invalid (.inl (by simpa using ctrl))⟩
    simp only [ctrl, ite_false]
    by_cases quote : b = 34#u8
    · simp only [quote, ite_true]
      exact ⟨_, rfl, invalid (.inr rfl)⟩
    simp only [quote, ite_false]
    by_cases slash : b = 92#u8
    · cases slash
      obtain ⟨sub, slice, rest⟩ := remaining input 1#usize pos
      have subval : sub.val = xs := by simp [rest, eq]
      obtain ⟨r, run, result⟩ := Escapes.escape_exact sub
      rw [subval] at result
      simp only [ite_true, slice, bind_tc_ok, run]
      cases r with
      | Err e =>
        simp only [CoreOpsTry.branch, bind_tc_ok,
          CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
        exact ⟨_, rfl, escaped_stop result⟩
      | Ok n =>
        obtain ⟨ys, hy, pre, size⟩ := result
        have bound := pre.length_le
        have len := Slice.length_ineq input
        rw [eq, List.length_cons] at len
        obtain ⟨m, inc, val⟩ := spec_imp_exists
          (UScalar.add_spec (x := 1#usize) (y := n) (by scalar_tac))
        simp only [CoreOpsTry.branch, bind_tc_ok, inc]
        exact ⟨_, rfl, 92#u8 :: ys, .inr ⟨rfl, hy⟩, List.cons_prefix_cons.mpr ⟨rfl, pre⟩,
          by simp [size, val, Nat.add_comm]⟩
    have raw : Raw b := by simp [Raw, UScalar.eq_equiv, UScalar.lt_equiv] at *; omega
    simp only [slash, ite_false]
    by_cases small : b < 128#u8
    · simp only [small, ite_true]
      exact ⟨_, rfl, [b], ascii raw (by simpa using small), ⟨xs, rfl⟩, rfl⟩
    obtain ⟨r, run, result⟩ := Scalars.scalar_exact input
    rw [eq] at result
    simp only [small, ite_false]
    exact ⟨_, run, raw_read raw result⟩

/-- info: 'Anna.Characters.character_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms character_exact

end Anna.Characters
