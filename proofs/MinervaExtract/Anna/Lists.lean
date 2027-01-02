import Anna.ListGrammar
import Anna.Repeat

/-! One item comparison suffices for any two list capacities.
    Only a shared whole followed by a comma can be repeated. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.common Anna.Paths Anna.Search Anna.Overlap Anna.Pairs

namespace Anna.Lists

def stride (x : Best) : Nat :=
  match x.whole with
  | none => 0
  | some n => n + 1

private theorem nonempty (x : Best) (k : Nat) :
    (x.seq (restBest x k)).shift 1 =
      (x.seq (.same 1)).shift (stride x * k + 1) := by
  induction k with
  | zero => simp [restBest]
  | succ k ih =>
    rw [restBest, ih, Nat.mul_succ]
    cases h : x.whole with
    | none => simp [stride, Best.seq, h]
    | some n =>
      simp [stride, Best.seq, Best.shift, Best.same, Best.union, h]
      constructor <;> omega

theorem closed_form (x : Best) (k : Nat) :
    listBest x (k + 1) =
      (Best.same 2).union ((x.seq (.same 1)).shift (stride x * k + 1)) := by
  rw [listBest, nonempty]

/-- info: 'Anna.Lists.closed_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms closed_form

variable {T : Type} (f : core.ops.function.FnOnce T Unit Common) (compareItem : T)
  {a b : Language} (m n : Std.Usize)

/-- With a zero cap the item comparison need not even succeed. -/
theorem empty_exact (a b : Language) (zero_cap : min m.val n.val = 0) :
    ∃ c, Common.lists f m n compareItem = ok c ∧
      Implements (both (ListOf a m.val) (ListOf b n.val)) c := by
  obtain ⟨count, run, len⟩ := min_exact m n
  have zero_count : count = 0#usize := by
    rw [UScalar.eq_equiv, len, zero_cap]
    exact sat_val 0#usize
  obtain ⟨empty, init, stored⟩ := equal_exact sat_two
  exact ⟨_, by simp only [Common.lists, run, init, bind_tc_ok, zero_count, ite_true],
    _, stored, zero a b zero_cap⟩

/-- info: 'Anna.Lists.empty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms empty_exact

private theorem stride_exact {item : Common} {x : Best} (h : Stores item x) :
    ∃ w : Std.Usize, w.val = sat (stride x) ∧
      w = match item.whole with
        | none => 0#usize
        | some bytes => core.num.Usize.saturating_add bytes 1#usize := by
  have same := h.2
  cases hv : item.whole <;> cases hx : x.whole <;>
    simp only [hv, hx, Option.map, Option.some.injEq, reduceCtorEq, stride] at same ⊢
  · exact ⟨_, (sat_val 0#usize).symm, rfl⟩
  · exact ⟨_, add same sat_one, rfl⟩

/-- The output summaries bound all pairs and have byte-level witnesses,
    even when a product or the final addition overflows machine arithmetic. -/
theorem lists (left : Elements a) (right : Elements b)
    (child : 0 < min m.val n.val →
      ∃ item, f.call_once compareItem () = ok item ∧ Implements (both a b) item) :
    ∃ c, Common.lists f m n compareItem = ok c ∧
      Implements (both (ListOf a m.val) (ListOf b n.val)) c := by
  by_cases none : min m.val n.val = 0
  · exact empty_exact f compareItem m n a b none
  have pos := Nat.pos_of_ne_zero none
  obtain ⟨item, call, x, stored, h⟩ := child pos
  obtain ⟨count, run, len⟩ := spec_imp_exists (core.cmp.Ord.min.trait_default_Usize.spec m n)
  have cap : count.val = min m.val n.val := by simp [len]
  have ne : count ≠ 0#usize := by simp [cap, none]
  obtain ⟨empty, init, base⟩ := equal_exact sat_two
  obtain ⟨w, size, step⟩ := stride_exact stored
  obtain ⟨k, sub, kv, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
  have counts : min m.val n.val = k.val + 1 := by simp at kv; omega
  obtain ⟨p, repeated, bytes⟩ := repeated_exact size (sat_val k).symm
  obtain ⟨closing, last, one⟩ := equal_exact sat_one
  obtain ⟨body, suffix, final⟩ := then_exact stored one
  obtain ⟨full, opening, more⟩ := Overlap.prepend_exact final (add bytes sat_one)
  obtain ⟨c, merge, total⟩ := or_exact base more
  refine ⟨c, ?_, listBest x (min m.val n.val), ?_, list_exact left right h _ _⟩
  · simp only [Common.lists, run, init, ne, ite_false, call, bind_tc_ok]
    have finish : (do
        let preceding ← anna.common.repeated w k
        let lastItem ← item.then closing
        let joined ← lastItem.prepend (core.num.Usize.saturating_add preceding 1#usize)
        empty.or joined) = ok c := by
      simp only [repeated, bind_tc_ok, suffix, opening, merge]
    subst w
    obtain ⟨pre, whole⟩ := item
    cases whole <;> simp only [bind_tc_ok, sub, lift, last] <;> exact finish
  · rw [counts, closed_form]
    exact total

/-- info: 'Anna.Lists.lists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lists

end Anna.Lists
