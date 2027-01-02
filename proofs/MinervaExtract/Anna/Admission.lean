import Anna.Spellings

/-! A cached opener excludes impossible inputs before the recursive
    recognizer is called. The exclusion holds even if that call could fail. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.first anna.prefix Anna.Paths

namespace Anna.Admission

abbrev Callback := Slice Std.U8 → Result Prefix

abbrev check (mask : Std.U8) (limit : Std.Usize) (input : Slice Std.U8) (test : Callback) :=
  admits_json (BuiltinFnOnce _ _) mask limit input test

def Allowed (mask : Std.U8) (limit : Std.Usize) (input : Slice Std.U8) : Prop :=
  input.val.length ≤ limit.val ∧ ∀ b xs, input.val = b :: xs → Tokens.Allows mask b

def recognize (test : Callback) (input : Slice Std.U8) : Result Bool := do
  let p ← test input
  match p with
  | .Whole => ok true
  | .Cut => ok true
  | .Foreign => ok false

theorem dispatch (mask : Std.U8) (limit : Std.Usize) (input : Slice Std.U8)
    (test : Callback) :
    (Allowed mask limit input → check mask limit input test = recognize test input) ∧
    (¬ Allowed mask limit input → check mask limit input test = ok false) := by
  simp only [check, admits_json, BuiltinFnOnce, core.slice.Slice.is_empty, bind_tc_ok,
    decide_eq_true_eq, Allowed]
  by_cases long : input.len > limit
  · have big : limit.val < input.val.length := by simpa using long
    simp [long, Nat.not_le.mpr big]
  have fits : input.val.length ≤ limit.val := by simpa using le_of_not_gt long
  simp only [long, ite_false, fits, true_and]
  cases eq : input.val with
  | nil =>
    simp [Slice.length, eq, recognize]
    rintro (_ | _ | _) _ <;> rfl
  | cons b xs =>
    have ne : input.length ≠ 0 := by simp [Slice.length, eq]
    have pos : 0 < input.val.length := by simp [eq]
    obtain ⟨a, read, val⟩ := spec_imp_exists (input.index_usize_spec 0#usize pos)
    have same : a = b := by simp [val, eq]
    obtain ⟨x, run, key⟩ := Heads.json_accepts mask b
    change x = true ↔ Tokens.Allows mask b at key
    rw [same] at read
    simp only [ne, ite_false, read, bind_tc_ok, run]
    cases x with
    | false => simp [← key]
    | true =>
      simp [← key, recognize]
      rintro (_ | _ | _) _ <;> rfl

/-- info: 'Anna.Admission.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dispatch

theorem admits_iff (mask : Std.U8) (limit : Std.Usize) (input : Slice Std.U8) (test : Callback) :
    check mask limit input test = ok true ↔ Allowed mask limit input ∧
      ∃ p, test input = ok p ∧ p ≠ .Foreign := by
  obtain ⟨yes, no⟩ := dispatch mask limit input test
  by_cases h : Allowed mask limit input
  · rw [yes h, and_iff_right h]
    unfold recognize
    cases run : test input with
    | ok p => cases p <;> simp
    | _ => simp
  · simp [no h, h]

/-- info: 'Anna.Admission.admits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admits_iff

/-- The new check preserves the old call on every in-bounds prefix
    of a writer spelling, including an empty cut. -/
theorem transparent {S F : Type} {src : Spellings.Source S F} {s : S}
    (built : Spellings.Built src s) {limit : Std.Usize} {input : Slice Std.U8}
    (fits : input.val.length ≤ limit.val) (ok : Search.Admits (src.writes s) input.val)
    (test : Callback) :
    check (src.cached s) limit input test = recognize test input := by
  apply (dispatch _ _ _ _).1
  refine ⟨fits, fun b xs eq => ((Spellings.sound built).2 b).mpr ?_⟩
  obtain ⟨_, value, tail, rfl⟩ := ok
  rw [eq] at value
  exact ⟨xs ++ tail, value⟩

/-- info: 'Anna.Admission.transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transparent

end Anna.Admission
