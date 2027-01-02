import Anna.Positions
import Anna.Wire

/-! Framing failures stop delivery. A later byte distinguishes interior
    corruption from failure exactly at EOF. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.control anna.position Anna.Positions

namespace Anna.Control

/-- Only the transition from Ended requests a buffer reset. -/
theorem resume_exact (s : State) (offered : Std.Usize) :
    s.resume offered = ok (match s with
      | .NeedHeader => (.Header false, .NeedHeader)
      | .NeedPayload len => (.Payload len, s)
      | .Ended => (.Header true, .NeedHeader)
      | .Corrupt was => (.Discard, .Corrupt (was || decide (0 < offered.val)))
      | .TooLong n => (.Fail n, .TooLong n)) := by
  cases s with
  | Corrupt was => cases was <;> simp [State.resume, gt_iff_lt]
  | _ => rfl

/-- info: 'Anna.Control.resume_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resume_exact

theorem accepted {p : Position} {records bytes : Nat} (prior : Tracks p records bytes)
    (width rest : Std.Usize) :
    ∃ q, State.after_verification p width true rest = ok (.Ended, q) ∧
      Tracks q (records + 1) (bytes + width.val) := by
  obtain ⟨q, run, next⟩ := after_exact prior width
  exact ⟨q, by simp [State.after_verification, run], next⟩

/-- info: 'Anna.Control.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepted

theorem rejected (p : Position) (width rest : Std.Usize) :
    State.after_verification p width false rest =
      ok (.Corrupt (decide (0 < rest.val)), p) := by
  simp [State.after_verification, gt_iff_lt]

/-- info: 'Anna.Control.rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rejected

theorem discard_exact (input : Slice Std.U8) :
    anna.control.discard input = ok ⟨[], Nat.zero_le _⟩ := by
  simp [anna.control.discard, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  apply Subtype.ext
  simp

/-- info: 'Anna.Control.discard_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms discard_exact

/-- The old cursor may still point at a borrowed frame or already follow a
    buffered one. Only the suffix matters when the verifier returns. -/
theorem verify_dispatch (p : Position) (frame rest old : Slice Std.U8)
    (test : Position × Slice Std.U8 → Result Bool) :
    State.verify_frame (BuiltinFnOnce _ _) p frame rest old test = (do
      let passed ← test (p, frame)
      let next ← State.after_verification p frame.len passed rest.len
      ok (next, if passed then rest else ⟨[], Nat.zero_le _⟩)) := by
  obtain ⟨q, step⟩ : ∃ q, p.after frame.len = ok q := ⟨_, rfl⟩
  cases run : test (p, frame) with
  | ok passed =>
    cases passed <;>
      simp [State.verify_frame, BuiltinFnOnce, run, State.after_verification, step, discard_exact]
  | _ => simp [State.verify_frame, BuiltinFnOnce, run]

/-- info: 'Anna.Control.verify_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verify_dispatch

/-- A trailing byte counts even if it arrives after any number of empty chunks. -/
theorem corrupt_split (was : Bool) (a b together : Std.Usize)
    (size : together.val = a.val + b.val) :
    (do let (_, s) ← State.resume (.Corrupt was) a
        State.resume s b) = State.resume (.Corrupt was) together := by
  simp only [resume_exact, bind_tc_ok]
  cases was <;> simp [size]

/-- info: 'Anna.Control.corrupt_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corrupt_split

/-- An overlength error requests the same failure on every subsequent call. -/
theorem sticky (n : Std.U64) (a b : Std.Usize) :
    (do let (first, s) ← State.resume (.TooLong n) a
        let (second, next) ← s.resume b
        ok (first, second, next)) = ok (.Fail n, .Fail n, .TooLong n) := rfl

/-- info: 'Anna.Control.sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sticky

def Pending (s : State) (held : Nat) : Prop :=
  (s = .NeedHeader ∧ 0 < held) ∨ ∃ k, s = .NeedPayload k

theorem pending_exact (s : State) (held : Std.Usize) :
    ∃ b, s.pending held = ok b ∧ (b = true ↔ Pending s held.val) := by
  cases s <;> simp [State.pending, Pending, gt_iff_lt]

/-- info: 'Anna.Control.pending_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pending_exact

abbrev Outcome := core.result.Result End FrameTooLong

def Reports (s : State) (held max : Std.Usize) (n start : Std.U64) (allowed : Bool)
    (r : Outcome) : Prop :=
  (r = .Ok .Clean ↔ s = .Ended ∨ (s = .NeedHeader ∧ held.val = 0)) ∧
  (∀ keep, r = .Ok (.Torn keep) ↔ Pending s held.val ∧ allowed = true ∧ start = keep) ∧
  (∀ i, r = .Ok (.Corrupt n start i) ↔ s = .Corrupt i ∨
    (Pending s held.val ∧ allowed = false ∧ i = false)) ∧
  (∀ e, r = .Err e ↔ ∃ d, s = .TooLong d ∧ (⟨n, start, d, max⟩ : FrameTooLong) = e)

/-- Exact EOF outcomes, including stale physical bytes from an emitted frame. -/
theorem finish_exact (s : State) (p : Position) (held max : Std.Usize) (allowed : Bool) :
    ∃ n r, p.number = ok n ∧ s.finish p held max allowed = ok r ∧
      Reports s held max n p.start allowed r := by
  obtain ⟨n, number⟩ : ∃ n, p.number = ok n := ⟨_, rfl⟩
  refine ⟨n, ?_⟩
  cases s <;> cases allowed <;>
    simp [State.finish, State.pending, number, FrameTooLong.new, Reports, Pending, gt_iff_lt]
  all_goals
    split <;> simp_all
    omega

/-- info: 'Anna.Control.finish_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finish_exact

/-- Torn requires a pending prefix, a completable length field and
    acceptance by the caller's predicate. These conditions suffice. -/
theorem torn_exact (g : anna.geometry.Layout) (s : State) (p : Position)
    (input : Slice Std.U8) (tail : Bool) :
    ∃ pending fits r, s.pending input.len = ok pending ∧
      g.length_prefix_can_fit input = ok fits ∧
      s.finish p input.len g.max_payload (pending && fits && tail) = ok r ∧
      (∀ keep, r = .Ok (.Torn keep) ↔ Pending s input.val.length ∧
        Wire.Fits g input.val ∧ tail = true ∧ p.start = keep) := by
  obtain ⟨b, check, test⟩ := pending_exact s input.len
  obtain ⟨c, fit, valid⟩ := Wire.can_fit_exact g input
  obtain ⟨_, r, _, finish, _, torn, _⟩ :=
    finish_exact s p input.len g.max_payload (b && c && tail)
  refine ⟨b, c, r, check, fit, finish, ?_⟩
  intro keep
  rw [torn]
  simp only [Bool.and_eq_true, test, valid, Slice.len_val, Slice.length]
  tauto

/-- info: 'Anna.Control.torn_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torn_exact

end Anna.Control
