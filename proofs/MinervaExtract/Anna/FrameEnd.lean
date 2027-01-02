import Anna.FrameStream

/-! The actual EOF path calls the predicate only for a pending prefix
    with a possible length. At a stream boundary, passing that check
    implies a strict geometric completion, including the trailer. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.control anna.geometry anna.position
open Anna.Geometry Anna.Chunks Anna.Control Anna.Frames

namespace Anna.FrameEnd

abbrev Callback := Slice Std.U8 → Result Bool

abbrev close (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8) (test : Callback) :=
  s.at_eof (BuiltinFnOnce _ _) p g buf test

abbrev Checker (E : Type) := Slice Std.U8 → Result (core.result.Result Bool E)

abbrev tryClose {E : Type} (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8)
    (test : Checker E) :=
  s.try_at_eof (BuiltinFnOnce _ _) p g buf test

def Eligible (s : State) (g : Layout) (buf : Slice Std.U8) : Prop :=
  Pending s buf.val.length ∧ Wire.Fits g buf.val

def checked {E : Type} : Outcome → Result (core.result.Result End (FinishError E))
  | .Ok result => ok (.Ok result)
  | .Err large => ok (.Err (.TooLong large))

/-- Fallible checks preserve every prior outcome and distinguish a caller
    error from a rejected prefix. -/
theorem try_dispatch {E : Type} (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8)
    (test : Checker E) :
    (Eligible s g buf → tryClose s p g buf test = (do
      let verdict ← test buf
      match verdict with
      | .Ok b => s.finish p buf.len g.max_payload b >>= checked
      | .Err err => ok (.Err (.Tail err)))) ∧
    (¬ Eligible s g buf → tryClose s p g buf test =
      (s.finish p buf.len g.max_payload false >>= checked)) := by
  obtain ⟨b, request, want⟩ := pending_exact s buf.len
  obtain ⟨c, can, fits⟩ := Wire.can_fit_exact g buf
  rw [Slice.len_val, Slice.length] at want
  cases b <;> cases c <;>
    simp [Eligible, ← want, ← fits, tryClose, State.try_at_eof, BuiltinFnOnce,
      Layout.impl.max_payload, request, can] <;>
    intro v _ <;> cases v <;> rfl

/-- info: 'Anna.FrameEnd.try_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms try_dispatch

theorem tail_error_iff {E : Type} (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8)
    (test : Checker E) (err : E) :
    tryClose s p g buf test = ok (.Err (.Tail err)) ↔
      Eligible s g buf ∧ test buf = ok (.Err err) := by
  have other (b : Bool) : (s.finish p buf.len g.max_payload b >>= checked) ≠
      ok (.Err (.Tail err)) := by
    obtain ⟨_, r, _, eq, _⟩ := finish_exact s p buf.len g.max_payload b
    cases r <;> simp [eq, checked]
  obtain ⟨yes, no⟩ := try_dispatch s p g buf test
  by_cases h : Eligible s g buf
  · rw [yes h, and_iff_right h]
    cases test buf with
    | ok verdict => cases verdict <;> simp [other]
    | _ => simp
  · simp [no h, h, other]

/-- info: 'Anna.FrameEnd.tail_error_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_error_iff

theorem dispatch (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8)
    (test : Callback) :
    (Eligible s g buf → close s p g buf test =
      (test buf >>= s.finish p buf.len g.max_payload)) ∧
    (¬ Eligible s g buf → close s p g buf test = s.finish p buf.len g.max_payload false) := by
  let lift : Checker core.convert.Infallible := fun x => do let b ← test x; ok (.Ok b)
  obtain ⟨yes, no⟩ := try_dispatch s p g buf lift
  unfold close State.at_eof
  constructor
  · intro h
    refine Eq.trans (congrArg (fun r => r >>= _) (yes h)) ?_
    cases run : test buf with
    | ok value =>
      obtain ⟨_, r, _, eq, _⟩ := finish_exact s p buf.len g.max_payload value
      cases r <;> simp only [lift, run, bind_tc_ok, eq, checked]
    | _ => simp [lift, run]
  · intro h
    refine Eq.trans (congrArg (fun r => r >>= _) (no h)) ?_
    obtain ⟨_, r, _, eq, _⟩ := finish_exact s p buf.len g.max_payload false
    cases r <;> rw [eq] <;> rfl

/-- info: 'Anna.FrameEnd.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dispatch

private theorem report (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8)
    (allowed : Bool) (keep : Std.U64) :
    s.finish p buf.len g.max_payload allowed = ok (.Ok (.Torn keep)) ↔
      Pending s buf.val.length ∧ allowed = true ∧ p.start = keep := by
  obtain ⟨_, _, _, finish, _, torn, _⟩ := finish_exact s p buf.len g.max_payload allowed
  rw [finish, Result.ok.injEq, torn, Slice.len_val, Slice.length]

theorem try_torn_iff {E : Type} (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8)
    (test : Checker E) (keep : Std.U64) :
    tryClose s p g buf test = ok (.Ok (.Torn keep)) ↔
      Eligible s g buf ∧ test buf = ok (.Ok true) ∧ p.start = keep := by
  have kept (b : Bool) : (s.finish p buf.len g.max_payload b >>= checked (E := E)) =
      ok (.Ok (.Torn keep)) ↔ Pending s buf.val.length ∧ b = true ∧ p.start = keep := by
    rw [← report s p g buf b keep]
    obtain ⟨_, r, _, eq, _⟩ := finish_exact s p buf.len g.max_payload b
    cases r <;> simp [eq, checked]
  obtain ⟨yes, no⟩ := try_dispatch s p g buf test
  by_cases h : Eligible s g buf
  · rw [yes h, and_iff_right h]
    cases test buf with
    | ok verdict => cases verdict <;> simp [kept, h.1]
    | _ => simp
  · simp [no h, h, kept]

/-- info: 'Anna.FrameEnd.try_torn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms try_torn_iff

theorem torn_iff (s : State) (p : Position) (g : Layout) (buf : Slice Std.U8)
    (test : Callback) (keep : Std.U64) :
    close s p g buf test = ok (.Ok (.Torn keep)) ↔
      Eligible s g buf ∧ test buf = ok true ∧ p.start = keep := by
  obtain ⟨yes, no⟩ := dispatch s p g buf test
  by_cases h : Eligible s g buf
  · rw [yes h, and_iff_right h]
    cases run : test buf with
    | ok b => simp only [bind_tc_ok, report, h.1, true_and, Result.ok.injEq]
    | _ => simp
  · simp [no h, report, h]

/-- info: 'Anna.FrameEnd.torn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torn_iff

private theorem extend {g : Layout} (valid : Valid g) {xs : Bytes} (permitted : Permitted g xs)
    (short : xs.length ≤ size g xs) :
    ∃ frame, Frame g frame ∧ xs <+: frame := by
  let rest := List.replicate (size g xs - xs.length) 0#u8
  have pre := List.prefix_append xs rest
  have stable := Wire.stable valid permitted.1 pre
  refine ⟨_, ⟨⟨permitted.1.trans pre.length_le, by rw [← stable]; exact permitted.2⟩, ?_⟩, pre⟩
  rw [List.length_append, List.length_replicate, Nat.add_sub_of_le short, size, stable]
  rfl

/-- Credible header bytes and arbitrary missing body or trailer bytes
    give an actual frame extension. The verifier may impose extra checks. -/
theorem completion (g : Layout) (valid : Valid g) (buf : Slice Std.U8)
    (waiting : First (FrameStream.code g valid) buf.val none) :
    Wire.Fits g buf.val ↔ Search.Strict (Frame g) buf.val := by
  obtain ⟨b, can, fits⟩ := Wire.can_fit_exact g buf
  rw [← fits]
  by_cases short : buf.val.length < g.header_bytes.val
  · obtain ⟨c, read, iff⟩ := Wire.header_exact g valid buf short.le
    rw [can] at read
    cases read
    rw [iff]
    constructor
    · rintro ⟨h, pre, full, allowed⟩
      obtain ⟨f, whole, prefix_⟩ := extend valid (xs := h) ⟨full.ge, allowed⟩
        (by unfold size total; omega)
      exact ⟨f, whole, pre.trans prefix_, short.trans_le whole.1.1⟩
    · rintro ⟨f, whole, pre, _⟩
      have hi := whole.1.1
      have len : (f.take g.header_bytes.val).length = g.header_bytes.val := by
        rw [List.length_take, min_eq_left hi]
      have stable := Wire.stable valid len.ge (List.take_prefix _ f)
      exact ⟨_, List.prefix_of_prefix_length_le pre (List.take_prefix _ f) (short.le.trans_eq len.symm),
        len, stable.trans_le whole.1.2⟩
  · obtain ⟨_, h⟩ | ⟨k, _, permit, eq, lt⟩ := FrameStream.waiting g valid buf waiting
    · contradiction
    obtain ⟨f, whole, pre⟩ := extend valid permit (lt.le.trans_eq eq)
    have stable := Wire.stable valid permit.1 pre
    refine iff_of_true ?_ ⟨f, whole, pre, ?_⟩
    · obtain ⟨n, read, decl⟩ := Wire.read_exact g valid buf permit.1
      obtain ⟨_, _, same, run, allowed, _⟩ := Wire.agree g valid buf permit.1
      rw [read] at same
      rw [can] at run
      cases same
      cases run
      exact allowed.mpr (decl.trans_le permit.2)
    · rw [whole.2, size, ← stable]
      exact lt.trans_eq eq

/-- info: 'Anna.FrameEnd.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion

private theorem pending_of_run {E : Type} {c : Code E} {check : Verify}
    {p q : Position} {xs buf : Bytes} {events : List Event} {tail : Tail E}
    (run : Run c check p xs events q tail) (pending : tail = .pending buf) :
    First c buf none := by
  induction run with
  | pending first => cases pending; exact first
  | over _ | rejected _ _ => cases pending
  | emit _ _ _ _ ih => exact ih pending

/-- For an undelivered stream suffix, a torn report is exactly a
    pending strict frame prefix accepted by the caller. -/
theorem torn_after_run {g : Layout} {valid : Valid g} {check : Verify}
    {p q : Position} {xs : Bytes} {events : List Event} {buf : Slice Std.U8}
    (run : Run (FrameStream.code g valid) check p xs events q (.pending buf.val))
    (s : State) (test : Callback) (keep : Std.U64) :
    close s q g buf test = ok (.Ok (.Torn keep)) ↔
      Pending s buf.val.length ∧ Search.Strict (Frame g) buf.val ∧
      test buf = ok true ∧ q.start = keep := by
  rw [torn_iff, Eligible, completion g valid buf (pending_of_run run rfl), and_assoc]

/-- info: 'Anna.FrameEnd.torn_after_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torn_after_run

end Anna.FrameEnd
