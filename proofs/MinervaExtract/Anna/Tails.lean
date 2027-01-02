import Anna.Objects
import Anna.Positions

/-! EOF never emits a record. Only nonempty pending bytes with
    no prior overflow reach the caller's strict-prefix check. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.tail anna.position Anna.Search Anna.Grammar Anna.Objects

namespace Anna.Tails

abbrev Callback := Slice Std.U8 → Result Bool
abbrev Outcome := core.result.Result End RecordTooLong

theorem record_exact {p : Position} {records bytes : Nat} (prior : Positions.Tracks p records bytes)
    (input : Slice Std.U8) :
    ∃ r, Record.new p input = ok r ∧ r.bytes = input ∧
      r.number.val = min Positions.cap (records + 1) ∧ r.start.val = min Positions.cap bytes := by
  obtain ⟨n, get, number⟩ := Positions.number_exact prior
  exact ⟨⟨n, p.start, input⟩, by simp [Record.new, get], rfl, number, prior.2⟩

/-- info: 'Anna.Tails.record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record_exact

abbrev finish (r : Record) (passed : Option Std.Usize) (test : Callback) :=
  Record.finish (BuiltinFnOnce _ _) r passed test

/-- A prior overflow bypasses the predicate even if it would fail. -/
theorem overlong (r : Record) (max : Std.Usize) (test : Callback) :
    finish r (some max) test = ok (.Err ⟨r.number, r.start, max⟩) := rfl

/-- info: 'Anna.Tails.overlong' depends on axioms: [propext] -/
#guard_msgs in
#print axioms overlong

theorem clean (r : Record) (empty : r.bytes.val = []) (test : Callback) :
    finish r none test = ok (.Ok .Clean) := by
  simp [finish, Record.finish, core.slice.Slice.is_empty, Slice.length, empty]

/-- info: 'Anna.Tails.clean' depends on axioms: [propext] -/
#guard_msgs in
#print axioms clean

theorem pending (r : Record) (nonempty : r.bytes.val ≠ []) (test : Callback) :
    finish r none test = (do
      let cut ← test r.bytes
      if cut then ok (.Ok (.Torn r.start)) else ok (.Ok (.Unended r))) := by
  simp [finish, Record.finish, BuiltinFnOnce, core.slice.Slice.is_empty, Slice.length, nonempty]

/-- info: 'Anna.Tails.pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pending

theorem torn_iff (r : Record) (passed : Option Std.Usize) (test : Callback) (keep : Std.U64) :
    finish r passed test = ok (.Ok (.Torn keep)) ↔
      passed = none ∧ r.bytes.val ≠ [] ∧ test r.bytes = ok true ∧ r.start = keep := by
  cases passed with
  | some max => simp [overlong]
  | none =>
    by_cases empty : r.bytes.val = []
    · simp [clean r empty, empty]
    rw [pending r empty]
    cases h : test r.bytes with
    | ok b => cases b <;> simp [empty]
    | _ => simp [empty]

/-- info: 'Anna.Tails.torn_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms torn_iff

/-- Prefix-freeness prevents a whole value from being called torn.
    Only soundness of the caller's positive answers is needed. -/
theorem not_whole (w : Language) (free : Free w) (r : Record) (passed : Option Std.Usize)
    (test : Callback) (sound : ∀ input, test input = ok true → Strict w input.val)
    (keep : Std.U64) (torn : finish r passed test = ok (.Ok (.Torn keep))) :
    ¬ w r.bytes.val := by
  obtain ⟨_, _, yes, _⟩ := (torn_iff _ _ _ _).mp torn
  obtain ⟨xs, valid, pre, shorter⟩ := sound _ yes
  intro whole
  exact shorter.ne (congrArg List.length (free _ _ whole valid pre))

/-- info: 'Anna.Tails.not_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms not_whole

/-- The concrete JSON checker cannot authorize truncation of a
    whole compact object, even with arbitrary trailing bytes. -/
theorem object_safe (opening : Slice Std.U8) (r : Record) (passed : Option Std.Usize)
    {xs : List Std.U8} (whole : Object xs) (pre : xs <+: r.bytes.val) (keep : Std.U64) :
    finish r passed (anna.json.cut_short opening) ≠ ok (.Ok (.Torn keep)) := by
  rw [Ne, torn_iff, complete_rejected opening r.bytes whole pre]
  simp

/-- info: 'Anna.Tails.object_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms object_safe

theorem object_exact (opening : Slice Std.U8) (r : Record) (passed : Option Std.Usize)
    (keep : Std.U64) :
    finish r passed (anna.json.cut_short opening) = ok (.Ok (.Torn keep)) ↔
      passed = none ∧ r.bytes.val ≠ [] ∧
      (Compatible opening.val r.bytes.val ∧ Strict Object r.bytes.val) ∧ r.start = keep := by
  obtain ⟨b, run, exact_⟩ := cut_short_exact opening r.bytes
  rw [torn_iff, run, Result.ok.injEq, exact_]

/-- info: 'Anna.Tails.object_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms object_exact

/-- The physical buffer may still hold the previously emitted line. -/
theorem suffix_exact (s : anna.line.State) (buf : Slice Std.U8) (max : Std.Usize) :
    ∃ xs passed, s.rest buf = ok xs ∧ s.passed max = ok passed ∧
      xs.val = (match s with | .Open => buf.val | _ => []) ∧
      passed = (match s with | .TooLong => some max | _ => none) := by
  cases s with
  | Open => exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | Ended | TooLong =>
    simp [anna.line.State.rest, anna.line.State.passed, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, List.slice]

/-- info: 'Anna.Tails.suffix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms suffix_exact

/-- Connect both extracted line-state observations to the EOF decision
    and the start offset of the next record. -/
theorem torn_exact (s : anna.line.State) (buf : Slice Std.U8) (max : Std.Usize)
    (p : Position) (test : Callback) (keep : Std.U64) :
    (do let bytes ← s.rest buf
        let passed ← s.passed max
        let record ← Record.new p bytes
        finish record passed test) = ok (.Ok (.Torn keep)) ↔
      s = .Open ∧ buf.val ≠ [] ∧ test buf = ok true ∧ p.start = keep := by
  obtain ⟨xs, passed, read, get, empty, limit⟩ := suffix_exact s buf max
  cases s with
  | Open =>
    obtain ⟨n, number⟩ : ∃ n, p.number = ok n := ⟨_, rfl⟩
    simp [anna.line.State.rest, anna.line.State.passed, Record.new, number, torn_iff]
  | Ended | TooLong =>
    obtain ⟨n, number⟩ : ∃ n, p.number = ok n := ⟨_, rfl⟩
    simp [read, get, Record.new, number, torn_iff, empty, limit]

/-- info: 'Anna.Tails.torn_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torn_exact

end Anna.Tails
