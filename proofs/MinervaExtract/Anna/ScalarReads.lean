import Anna.Keys

/-! The literal shortcuts for booleans and null preserve the same
    remainder as the union. Text converts a consumed length to a slice. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.read Anna.Paths Anna.ShapeReads
open Anna.Integers (Input Reply)
open Anna.Search (Language)
open Anna.Quoted (StringOf)

namespace Anna.ScalarReads

private def fallback (first : Reply) (second : Result Reply) : Result Reply :=
  match first with
  | .Ok _ => ok first
  | .Err _ => second

private theorem alternatives {xs : Bytes} {a b : Language} {x y : Reply}
    (agree : Agrees (fun w => a w ∨ b w) xs)
    (left : Reads a xs x) (right : Reads b xs y) :
    ∃ r, fallback x (ok y) = ok r ∧ Reads (fun w => a w ∨ b w) xs r := by
  cases x with
  | Ok t =>
    obtain ⟨w, h, m⟩ := (left t).mp rfl
    have valid : Hit (fun w => a w ∨ b w) xs t := ⟨w, .inl h, m⟩
    exact ⟨_, rfl, fun _ => ⟨fun eq => by cases eq; exact valid, fun h => congrArg _ (agree valid h)⟩⟩
  | Err =>
    refine ⟨y, rfl, fun t => ?_⟩
    rw [right]
    constructor
    · rintro ⟨w, h, m⟩
      exact ⟨w, .inr h, m⟩
    · rintro ⟨w, l | r, m⟩
      · cases (left t).mpr ⟨w, l, m⟩
      · exact ⟨w, r, m⟩

private def yes := Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])
private def no := Array.to_slice (Array.make 5#usize [102#u8, 97#u8, 108#u8, 115#u8, 101#u8])
private def null_ := Array.to_slice (Array.make 4#usize [110#u8, 117#u8, 108#u8, 108#u8])

theorem bool_exact (input : Input) (agree : Agrees Numerals.BoolWord input.val) :
    ∃ r, after_bool input = ok r ∧ Reads Numerals.BoolWord input.val r := by
  obtain ⟨x, first, left⟩ := Keys.word_exact yes input (by
    change ¬Numeric [116#u8,114#u8,117#u8,101#u8]
    simp [Numeric, Numbers.Digit])
  obtain ⟨y, second, right⟩ := Keys.word_exact no input (by
    change ¬Numeric [102#u8,97#u8,108#u8,115#u8,101#u8]
    simp [Numeric, Numbers.Digit])
  obtain ⟨r, h, correct⟩ := alternatives agree left right
  refine ⟨r, ?_, correct⟩
  change (anna.spelling.word yes input >>= fun p =>
    fallback p (anna.spelling.word no input)) = ok r
  rw [first, bind_tc_ok, second, h]

/-- info: 'Anna.ScalarReads.bool_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bool_exact

abbrev nullable (input : Input) (inner : Input → Result Reply) :=
  after_nullable (BuiltinFnOnce _ _) input inner

theorem nullable_exact (input : Input) (inner : Input → Result Reply) {a : Language}
    (agree : Agrees (fun w => w = [110#u8, 117#u8, 108#u8, 108#u8] ∨ a w) input.val)
    (child : ∃ y, inner input = ok y ∧ Reads a input.val y) :
    ∃ r, nullable input inner = ok r ∧
      Reads (fun w => w = [110#u8, 117#u8, 108#u8, 108#u8] ∨ a w) input.val r := by
  obtain ⟨x, first, left⟩ := Keys.word_exact null_ input (by
    change ¬Numeric [110#u8,117#u8,108#u8,108#u8]
    simp [Numeric, Numbers.Digit])
  obtain ⟨y, second, right⟩ := child
  obtain ⟨r, h, correct⟩ := alternatives agree left right
  refine ⟨r, ?_, correct⟩
  change (anna.spelling.word null_ input >>= fun p => fallback p (inner input)) = ok r
  rw [first, bind_tc_ok, second, h]

/-- info: 'Anna.ScalarReads.nullable_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nullable_exact

private theorem text_start {xs : Bytes} {n : Nat} (h : StringOf n xs) : ¬Numeric xs := by
  cases xs with
  | nil => cases h
  | cons b xs =>
    rw [h.1]
    simp [Numeric, Numbers.Digit]

theorem text_exact (n : Std.Usize) (input : Input)
    (agree : Agrees (StringOf n.val) input.val) :
    ∃ r, after_text n input = ok r ∧ Reads (StringOf n.val) input.val r := by
  obtain ⟨r, run, good⟩ := Strings.after_string_exact input n (some n.val) (.inl rfl)
  simp only [after_text, run, bind_tc_ok]
  cases r with
  | Ok i =>
    obtain ⟨word, written, pre, len⟩ := good
    obtain ⟨tail, get, eq⟩ := Search.remaining input i (len ▸ pre.length_le)
    have hit : Hit (StringOf n.val) input.val (some tail) := by
      refine ⟨word, written, ?_, fun h => (text_start written h).elim⟩
      rw [eq, ← len]
      obtain ⟨rest, split⟩ := pre
      rw [← split, List.drop_left]
    exact ⟨.Ok (some tail), by simp only [get, bind_tc_ok],
      fun _ => ⟨fun eq => by cases eq; exact hit, fun h => congrArg _ (agree hit h)⟩⟩
  | Err stop =>
    cases stop with
    | Cut =>
      obtain ⟨word, written, pre, lt⟩ := good
      have hit : Hit (StringOf n.val) input.val none :=
        ⟨word, written, pre, lt, fun h => (text_start written h).elim⟩
      exact ⟨.Ok none, rfl,
        fun _ => ⟨fun eq => by cases eq; exact hit, fun h => congrArg _ (agree hit h)⟩⟩
    | Foreign =>
      refine ⟨.Err (), rfl, fun t => iff_of_false (by simp) ?_⟩
      rintro ⟨word, written, fit⟩
      cases t with
      | none => exact good.1 ⟨word, written, fit.1⟩
      | some tail => exact good.2 ⟨word, written, tail.val, fit.1⟩

/-- info: 'Anna.ScalarReads.text_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms text_exact

end Anna.ScalarReads
