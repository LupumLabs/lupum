import Anna.FrameEnd
import Anna.LineStream

/-! EOF observations are independent of chunking, including whether
    the last delivery borrowed from the input or from a retained buffer. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.control anna.geometry anna.position Anna.Chunks
open Anna.FrameEnd

namespace Anna.Eof

/-- EOF ignores retained bytes after delivery. While waiting for a
    payload it only needs the pending buffer to be nonempty. -/
def Binary (t : Tail Std.U64) (s : State) (buf : Slice Std.U8) : Prop :=
  match t, s with
  | .pending xs, .NeedHeader => buf.val = xs
  | .pending xs, .NeedPayload _ => buf.val = xs ∧ xs ≠ []
  | .pending xs, .Ended => xs = []
  | .over n _, .TooLong m => n = m
  | .corrupt b, .Corrupt c => b = c
  | _, _ => False

/-- The extracted body decision supplies the stronger full-header bound. -/
theorem from_boundary {g : Layout} (valid : Geometry.Valid g)
    {buf : Slice Std.U8} {k : Std.Usize} (read : g.boundary buf = ok (.NeedBody k)) :
    g.header_bytes.val ≤ buf.val.length ∧ Binary (.pending buf.val) (.NeedPayload k) buf := by
  have full := ((Frames.classifies_iff g valid buf _).mp read).1.1
  exact ⟨full, rfl, List.ne_nil_of_length_pos (valid.header_positive.trans_le full)⟩

/-- info: 'Anna.Eof.from_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_boundary

private theorem pending {E : Type} {xs : Bytes} {s : State} {buf : Slice Std.U8}
    (h : Binary (.pending xs) s buf) (p : Position) (g : Layout) (test : Checker E) :
    ∃ view : Slice Std.U8, view.val = xs ∧
      tryClose s p g buf test = tryClose .NeedHeader p g view test := by
  cases s with
  | NeedHeader => exact ⟨buf, h, rfl⟩
  | NeedPayload n =>
    obtain ⟨eq, ne⟩ := h
    have positive : 0 < buf.val.length := by rw [eq]; exact List.length_pos_of_ne_nil ne
    refine ⟨buf, eq, ?_⟩
    simp [tryClose, State.try_at_eof, State.pending, State.finish, gt_iff_lt, positive]
  | Ended =>
    refine ⟨⟨[], by simp⟩, Eq.symm h, ?_⟩
    simp [tryClose, State.try_at_eof, State.pending, State.finish, gt_iff_lt]
  | _ => exact False.elim h

theorem try_same {E : Type} {t : Tail Std.U64} {s u : State} {a b : Slice Std.U8}
    (one : Binary t s a) (two : Binary t u b) (p : Position) (g : Layout) (test : Checker E) :
    tryClose s p g a test = tryClose u p g b test := by
  cases t with
  | pending xs =>
    obtain ⟨x, first, l⟩ := pending one p g test
    obtain ⟨y, second, r⟩ := pending two p g test
    rw [l, r, show x = y from Subtype.ext (first.trans second.symm)]
  | over n unread =>
    have l : s = .TooLong n := by cases s <;> simp_all [Binary]
    have r : u = .TooLong n := by cases u <;> simp_all [Binary]
    rw [l, r]
    rfl
  | corrupt bad =>
    have l : s = .Corrupt bad := by cases s <;> simp_all [Binary]
    have r : u = .Corrupt bad := by cases u <;> simp_all [Binary]
    rw [l, r]
    rfl

/-- info: 'Anna.Eof.try_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms try_same

theorem binary_same {t : Tail Std.U64} {s u : State} {a b : Slice Std.U8}
    (one : Binary t s a) (two : Binary t u b) (p : Position) (g : Layout) (test : Callback) :
    close s p g a test = close u p g b test := by
  have same := try_same (E := core.convert.Infallible) one two p g
    (fun x => do let valid ← test x; ok (.Ok valid))
  unfold close State.at_eof
  exact congrArg (fun r => r >>= _) same

/-- info: 'Anna.Eof.binary_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binary_same

theorem binary_split {g : Layout} {valid : Geometry.Valid g} {verify : Verify}
    {p q r last : Position} {start middle whole part : Tail Std.U64}
    {a b : Bytes} {events left right : List Event}
    (one : Feed (FrameStream.code g valid) verify p start (a ++ b) events last whole)
    (first : Feed (FrameStream.code g valid) verify p start a left q middle)
    (second : Feed (FrameStream.code g valid) verify q middle b right r part)
    {s u : State} {x y : Slice Std.U8} (l : Binary whole s x) (k : Binary part u y)
    (test : Callback) :
    events = left ++ right ∧ last = r ∧ whole = part ∧
      close s last g x test = close u r g y test := by
  obtain ⟨rfl, rfl, rfl⟩ := feed_unique one (Chunks.append first second)
  exact ⟨rfl, rfl, rfl, binary_same l k _ _ _⟩

/-- info: 'Anna.Eof.binary_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms binary_split

def Line (max : Std.Usize) (t : Tail Std.Usize) (s : anna.line.State) (buf : Slice Std.U8) : Prop :=
  match t, s with
  | .pending xs, .Open => buf.val = xs
  | .pending xs, .Ended => xs = []
  | .over n _, .TooLong => n = max
  | _, _ => False

abbrev finish (s : anna.line.State) (p : Position) (max : Std.Usize) (buf : Slice Std.U8)
    (test : Tails.Callback) := do
  let xs ← s.rest buf
  let over ← s.passed max
  let r ← anna.tail.Record.new p xs
  Tails.finish r over test

private def held : Tail Std.Usize → Bytes
  | .pending xs => xs
  | _ => []

private def overflow : Tail Std.Usize → Option Std.Usize
  | .over n _ => some n
  | _ => none

private theorem observes {max : Std.Usize} {t : Tail Std.Usize} {s : anna.line.State}
    {buf : Slice Std.U8} (h : Line max t s buf) :
    ∃ xs passed, s.rest buf = ok xs ∧ s.passed max = ok passed ∧
      xs.val = held t ∧ passed = overflow t := by
  obtain ⟨xs, passed, read, count, bytes, limit⟩ := Tails.suffix_exact s buf max
  refine ⟨xs, passed, read, count, ?_⟩
  cases t <;> cases s <;> simp_all [Line, held, overflow]

theorem line_same {max : Std.Usize} {t : Tail Std.Usize} {s u : anna.line.State}
    {a b : Slice Std.U8} (one : Line max t s a) (two : Line max t u b)
    (p : Position) (test : Tails.Callback) :
    finish s p max a test = finish u p max b test := by
  obtain ⟨x, over, rx, px, valX, maxX⟩ := observes one
  obtain ⟨y, past, ry, py, valY, maxY⟩ := observes two
  simp only [finish, rx, px, ry, py, maxX, maxY, show x = y from Subtype.ext (valX.trans valY.symm)]

/-- info: 'Anna.Eof.line_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms line_same

theorem line_split {max : Std.Usize} {bounded : max.val ≤ Routes.sliceMax.val}
    {p q r last : Position} {start middle whole part : Tail Std.Usize}
    {a b : Bytes} {records left right : List Event}
    (one : LineStream.Read max bounded p start (a ++ b) records last whole)
    (first : LineStream.Read max bounded p start a left q middle)
    (second : LineStream.Read max bounded q middle b right r part)
    {s u : anna.line.State} {x y : Slice Std.U8} (l : Line max whole s x) (k : Line max part u y)
    (test : Tails.Callback) :
    records = left ++ right ∧ last = r ∧ whole = part ∧
      finish s last max x test = finish u r max y test := by
  obtain ⟨_, all, rfl⟩ := one
  obtain ⟨_, aRun, rfl⟩ := first
  obtain ⟨_, bRun, rfl⟩ := second
  obtain ⟨rfl, rfl, rfl⟩ := feed_unique all (Chunks.append aRun bRun)
  exact ⟨List.map_append, rfl, rfl, line_same l k _ _⟩

/-- info: 'Anna.Eof.line_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms line_split

end Anna.Eof
