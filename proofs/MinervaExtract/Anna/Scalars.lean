import Anna.Utf8
import Anna.Search

/-! A single Unicode scalar at the front of an untrimmed input. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.utf8 anna.prefix Anna.Utf8 Anna.Search

namespace Anna.Scalars

def Scalar (xs : Bytes) : Prop :=
  Text xs ∧ ∃ b tail, xs = b :: tail ∧ xs.length = width b

theorem prefix_free {xs ys : Bytes} (x : Scalar xs) (y : Scalar ys) (pre : xs <+: ys) :
    xs = ys := by
  obtain ⟨_, a, l, rfl, lx⟩ := x
  obtain ⟨_, b, r, rfl, ly⟩ := y
  obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp pre
  exact pre.eq_of_length (lx.trans ly.symm)

/-- info: 'Anna.Scalars.prefix_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms prefix_free

private theorem step_width {s next : Tail} {b : Std.U8} (step : s.step b = ok (some next)) :
    (s = .Ready → width b = need next + 1) ∧
    (s ≠ .Ready → need s = need next + 1) := by
  cases s <;> simp only [Tail.step, Tail.lead, UScalar.lt_equiv, UScalar.le_equiv,
    UScalar.eq_equiv] at step
  all_goals
    split_ifs at step <;> cases step <;> simp [width, need] at * <;> split_ifs <;> omega

private def Future (seen : Bytes) (s : Tail) :=
  ∀ xs, Text (seen ++ xs) ↔ Residual s xs

private def Started (seen : Bytes) (s : Tail) :=
  ∃ a tail, seen = a :: tail ∧ seen.length + need s = width a

private def Pending (seen : Bytes) (s : Tail) :=
  Future seen s ∧ ((seen = [] ∧ s = .Ready) ∨ (Started seen s ∧ s ≠ .Ready))

private theorem advance {seen : Bytes} {s next : Tail} {b : Std.U8} (p : Pending seen s)
    (step : s.step b = ok (some next)) :
    Future (seen ++ [b]) next ∧ Started (seen ++ [b]) next := by
  obtain ⟨q, h, trans⟩ := step_exact s b
  rw [step] at h
  cases h
  constructor
  · intro xs
    rw [List.append_assoc, List.singleton_append, p.1, trans]
    rfl
  · rcases p.2 with ⟨rfl, rfl⟩ | ⟨⟨a, tail, rfl, len⟩, busy⟩
    · have count := (step_width step).1 rfl
      exact ⟨_, _, rfl, by simp only [List.nil_append, List.length_singleton]; omega⟩
    · have := (step_width step).2 busy
      exact ⟨_, _, rfl, by rw [List.length_append, List.length_singleton]; omega⟩

private theorem nonzero {s : Tail} (busy : s ≠ .Ready) : 0 < need s := by
  cases s <;> simp_all [need]

private theorem cut {seen : Bytes} {s : Tail} (p : Pending seen s) : Strict Scalar seen := by
  rcases p.2 with ⟨rfl, rfl⟩ | ⟨⟨a, tail, rfl, len⟩, busy⟩
  · exact ⟨[0#u8], ⟨.one (by decide) .empty, _, _, rfl, by decide⟩, List.nil_prefix, by simp⟩
  · obtain ⟨xs, size, legal⟩ := complete s (need s) le_rfl
    have lt := nonzero busy
    exact ⟨_, ⟨(p.1 xs).mpr legal, _, _, rfl, by rw [List.length_append, size, len]⟩,
      ⟨xs, rfl⟩, by rw [List.length_append]; omega⟩

private theorem rejected {seen : Bytes} {s : Tail} {b : Std.U8} (p : Pending seen s)
    (step : s.step b = ok none) (input : Bytes) (pre : seen ++ [b] <+: input) :
    Reads Scalar input (.Err .Foreign) := by
  obtain ⟨q, h, trans⟩ := step_exact s b
  rw [step] at h
  cases h
  have bad {xs : Bytes} (text : Text xs) (extends_ : seen ++ [b] <+: xs) : False := by
    obtain ⟨rest, rfl⟩ := extends_
    rw [List.append_assoc, List.singleton_append, p.1, trans] at text
    exact text
  constructor
  · rintro ⟨xs, good, tail⟩
    exact bad good.1 (pre.trans tail)
  · rintro ⟨xs, ⟨text, a, rest, rfl, length⟩, short⟩
    apply bad text
    apply List.prefix_of_prefix_length_le pre short
    rcases p.2 with ⟨rfl, _⟩ | ⟨⟨lead, part, rfl, len⟩, busy⟩
    · simp
    · obtain ⟨suffix, rfl⟩ := pre
      obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp short
      have := nonzero busy
      rw [List.length_append, List.length_singleton]
      omega

/-- A read stops at the first complete scalar. No input past its last
    byte is required to establish validity. -/
theorem scalar_exact (bytes : Slice Std.U8) :
    ∃ r, scalar bytes = ok r ∧ Reads Scalar bytes.val r := by
  let inv := fun st : Tail × Std.Usize =>
    st.2.val ≤ bytes.val.length ∧ Pending (bytes.val.take st.2.val) st.1
  suffices run : scalar bytes ⦃ r => Reads Scalar bytes.val r ⦄ from spec_imp_exists run
  unfold scalar scalar_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun st => bytes.val.length - st.2.val)
  · rintro ⟨s, i⟩ ⟨le, seen⟩
    change i.val ≤ bytes.val.length at le
    change Pending (bytes.val.take i.val) s at seen
    simp only [scalar_loop.body]
    by_cases more : i < bytes.len
    · have lt : i.val < bytes.val.length := by simpa using more
      obtain ⟨b, hb, val⟩ := spec_imp_exists (bytes.index_usize_spec i lt)
      obtain ⟨q, step, _⟩ := step_exact s b
      have take : bytes.val.take (i.val + 1) = bytes.val.take i.val ++ [b] := by
        rw [List.take_succ_eq_append_getElem lt, val]
      simp only [more, ite_true, hb, step, bind_tc_ok]
      cases q with
      | none =>
        simp only [spec_ok]
        exact rejected seen step _ (by rw [← take]; exact List.take_prefix _ _)
      | some next =>
        obtain ⟨j, inc, value⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have succ : j.val = i.val + 1 := by simpa using value
        have safe : j.val ≤ bytes.val.length := by omega
        have h := advance seen step
        rw [← take, ← succ] at h
        have continue_ (busy : next ≠ .Ready) :
            inv (next, j) ∧ bytes.val.length - j.val < bytes.val.length - i.val :=
          ⟨⟨safe, h.1, .inr ⟨h.2, busy⟩⟩, by omega⟩
        have finish (ready : next = .Ready) : Reads Scalar bytes.val (.Ok j) := by
          subst next
          have text := (h.1 []).mpr Text.empty
          rw [List.append_nil] at text
          obtain ⟨a, tail, eq, length⟩ := h.2
          exact ⟨_, ⟨text, a, tail, eq, by simpa [need] using length⟩,
            List.take_prefix _ _, by simp [Nat.min_eq_left safe]⟩
        cases next <;> simp only [inc, bind_tc_ok, ite_true, Bool.false_eq_true, ite_false, spec_ok]
        · exact finish rfl
        all_goals exact continue_ (by simp)
    · have last : bytes.val.length ≤ i.val := by simpa using more
      rw [List.take_of_length_le last] at seen
      simp only [more, ite_false, spec_ok]
      exact cut seen
  · refine ⟨by simp, ?_⟩
    simp [Pending, Future, Residual]

/-- info: 'Anna.Scalars.scalar_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar_exact

end Anna.Scalars
