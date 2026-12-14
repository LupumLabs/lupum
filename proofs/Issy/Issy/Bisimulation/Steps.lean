import Issy.Bisimulation.Native

/-! State and edge bounds for relations constructed through the extracted Steps API. -/

namespace Issy.Bisimulation.Native

open Aeneas Aeneas.Std Result WP
open issy.bisimulation (Steps)

/-- Finite histories of the public constructors, including refused connections. -/
inductive Built : Rel → Prop where
  | empty {states : Std.Usize} {r : Rel} (run : Steps.empty states = ok (some r)) : Built r
  | connect {r out : Rel} {source target : Std.Usize} {b : Bool}
      (prior : Built r) (run : Steps.connect r source target = ok (b, out)) : Built out

/-- Construction always returns. Only state counts from one through 64 yield a relation,
and every row of that relation is clear. -/
theorem empty_spec (states : Std.Usize) :
    ∃ out, Steps.empty states = ok out ∧
      (out = none ↔ states.val = 0 ∨ 64 < states.val) ∧
      ∀ r, out = some r → Built r ∧ r.states = states ∧ ∀ x, row r x = 0#u64 := by
  have maxStates : issy.bisimulation.SPOILER_MAX_STATES.val = 64 := by
    simp [issy.bisimulation.SPOILER_MAX_STATES]
  have zero : (0#usize : Std.Usize).val = 0 := by simp
  unfold Steps.empty
  simp only [usize_eq_iff, zero, gt_iff_lt, UScalar.lt_equiv, maxStates]
  split
  · exact ⟨none, rfl, iff_of_true rfl (.inl ‹_›), by simp⟩
  split
  · exact ⟨none, rfl, iff_of_true rfl (.inr ‹_›), by simp⟩
  rename_i nonzero small
  refine ⟨_, rfl, by simp [nonzero, small], ?_⟩
  rintro r eq
  cases eq
  refine ⟨.empty (states := states) ?_, rfl, ?_⟩
  · unfold Steps.empty
    simp only [usize_eq_iff, zero, gt_iff_lt, UScalar.lt_equiv, maxStates, if_neg nonzero, if_neg small]
  · intro x
    simp [row, FixedBitRows.arow_repeat]

/-- A successful connection adds exactly the requested edge. Repeating an edge still
succeeds. A refusal preserves the entire input. -/
structure ConnectEffect (r : Rel) (source target : Std.Usize) (b : Bool) (out : Rel) : Prop where
  accepted : b = true ↔ source.val < r.states.val ∧ target.val < r.states.val
  refused : b = false → out = r
  states : out.states = r.states
  edge : ∀ x y, (row out x).val.testBit y = true ↔
    (row r x).val.testBit y = true ∨ b = true ∧ x = source.val ∧ y = target.val

private theorem connect_of_width (r : Rel) (width : r.states.val ≤ 64)
    (source target : Std.Usize) :
    ∃ b out, Steps.connect r source target = ok (b, out) ∧
      ConnectEffect r source target b out := by
  unfold Steps.connect
  simp only [UScalar.lt_equiv]
  by_cases inside : source.val < r.states.val ∧ target.val < r.states.val
  · obtain ⟨hs, ht⟩ := inside
    rw [if_pos hs, if_pos ht]
    have index : source.val < 64 := by omega
    obtain ⟨bit, shift, bitEq⟩ := FixedBitRows.shift_one_val target (by omega)
    obtain ⟨word, read, wordEq⟩ := FixedBitRows.index_eq_arow r.rows source index
    obtain ⟨rows, write, rowsEq⟩ := spec_imp_exists
      (Array.update_spec r.rows source (word ||| bit) (by simp; omega))
    simp only [shift, read, lift, bind_tc_ok, write]
    refine ⟨true, _, rfl, iff_of_true rfl ⟨hs, ht⟩, by simp, rfl, ?_⟩
    intro x y
    simp only [row, rowsEq, FixedBitRows.arow_set _ _ _ index, true_and]
    by_cases same : x = source.val
    · rw [if_pos same, testBit_or_pow _ _ bitEq, wordEq, same, and_iff_right rfl]
    · simp [same]
  · refine ⟨false, r, ?_, by simp [inside], fun _ => rfl, rfl, by simp⟩
    split_ifs <;> first | rfl | exact (inside ⟨by assumption, by assumption⟩).elim

/-- All set bits in every constructed relation encode edges within its state space. -/
theorem Built.bounds {r : Rel} (h : Built r) :
    0 < r.states.val ∧ r.states.val ≤ 64 ∧
      ∀ x y, (row r x).val.testBit y = true → x < r.states.val ∧ y < r.states.val := by
  induction h with
  | @empty states r run =>
    obtain ⟨out, run', refused, clear⟩ := empty_spec states
    rw [run] at run'
    cases run'
    obtain ⟨_, size, rows⟩ := clear r rfl
    have valid : ¬(states.val = 0 ∨ 64 < states.val) := fun bad => by cases refused.mpr bad
    rw [size]
    exact ⟨by omega, by omega, by simp [rows]⟩
  | @connect r out source target b prior run ih =>
    obtain ⟨pos, width, bounded⟩ := ih
    obtain ⟨b', out', run', effect⟩ := connect_of_width r width source target
    rw [run] at run'
    cases run'
    rw [effect.states]
    refine ⟨pos, width, ?_⟩
    intro x y set
    rcases (effect.edge x y).mp set with prev | ⟨accepted, rfl, rfl⟩
    · exact bounded x y prev
    · exact effect.accepted.mp accepted

/-- Every connection on a constructed relation returns a constructed relation with
the precise edge update, even when one or both endpoints are out of range. -/
theorem connect_spec {r : Rel} (h : Built r) (source target : Std.Usize) :
    ∃ b out, Steps.connect r source target = ok (b, out) ∧
      Built out ∧ ConnectEffect r source target b out := by
  obtain ⟨b, out, run, effect⟩ := connect_of_width r h.bounds.2.1 source target
  exact ⟨b, out, run, .connect h run, effect⟩

/-- info: 'Issy.Bisimulation.Native.empty_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.empty_spec

/-- info: 'Issy.Bisimulation.Native.Built.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.Built.bounds

/-- info: 'Issy.Bisimulation.Native.connect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.connect_spec

end Issy.Bisimulation.Native
