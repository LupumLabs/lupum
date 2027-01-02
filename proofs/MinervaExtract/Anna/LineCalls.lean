import Anna.Eof
import Anna.Growth

/-! Traces use the extracted split and write for each offered slice. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.line anna.position Anna.Chunks Anna.Routes Anna.LineStream
open Anna.Lines (Clear lf)

namespace Anna.LineCalls

abbrev Input := Slice Std.U8

/-- Unread bytes stay with the caller after a sticky error. -/
structure Cursor where
  state : State
  buf : Input
  unread : Bytes

private def empty : Input := ⟨[], Nat.zero_le _⟩

def start : Cursor := ⟨.Open, empty, []⟩

def Cursor.Valid (c : Cursor) (max : Std.Usize) : Prop :=
  (c.state = .Open → Clear c.buf.val ∧ c.buf.val.length ≤ max.val) ∧
    (c.state ≠ .TooLong → c.unread = [])

theorem start_valid (max : Std.Usize) : start.Valid max := by
  exact ⟨fun _ => ⟨List.not_mem_nil, Nat.zero_le _⟩, fun _ => rfl⟩

/-- info: 'Anna.LineCalls.start_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_valid

def Cursor.tail (c : Cursor) (max : Std.Usize) : Tail Std.Usize :=
  match c.state with
  | .Open => .pending c.buf.val
  | .Ended => .pending []
  | .TooLong => .over max c.unread

private theorem projects (c : Cursor) (max : Std.Usize) :
    Eof.Line max (c.tail max) c.state c.buf := by
  cases h : c.state <;> simp [Cursor.tail, h, Eof.Line]

def handed (s : State) (held line : Input) : Cursor :=
  ⟨s, if 0 < held.val.length then line else empty, []⟩

def failed (unread : Bytes) : Cursor := ⟨.TooLong, empty, unread⟩

/-- With no pending prefix the reader returns the borrowed piece directly. -/
def Delivery (s : State) (held piece body : Input) : Prop :=
  match s with
  | .Open => body = piece
  | .Ended => Growth.Appended held piece body
  | .TooLong => False

private theorem delivery_iff (held piece body : Input) (i : Std.Usize) :
    Delivery (Resync.after held.val.length (.Line i)) held piece body ↔
      body.val = held.val ++ piece.val := by
  simp only [Resync.after]
  split
  · exact Growth.append_iff held piece body
  · have nil : held.val = [] := List.length_eq_zero_iff.mp (by omega)
    change body = piece ↔ body.val = held.val ++ piece.val
    rw [nil, List.nil_append]
    exact Subtype.ext_iff

/-- Delivery advances through the LF. With no suffix the caller may
    stop immediately, whether the line was borrowed or assembled. -/
inductive Calls (max : Std.Usize) :
    Position → Cursor → Input → List Event → Position → Cursor → Prop where
  | stop {p : Position} {c : Cursor} {x : Input}
      (spent : c.state = .Ended ∨ c.state = .Open ∧ c.buf.val = [])
      (nil : x.val = []) : Calls max p c x [] p c
  | more {p : Position} {c : Cursor} {x held piece buf : Input}
      (view : c.state.rest c.buf = ok held)
      (run : c.state.split c.buf.len max x = ok (.More piece, empty, .Open))
      (write : Growth.Appended held piece buf) :
      Calls max p c x [] p ⟨.Open, buf, []⟩
  | over {p : Position} {c : Cursor} {x rest : Input}
      (run : c.state.split c.buf.len max x = ok (.Over, rest, .TooLong)) :
      Calls max p c x [] p (failed (c.unread ++ rest.val))
  | line {p q last : Position} {c out : Cursor} {x held piece body rest : Input}
      {s : State} {records : List Event}
      (view : c.state.rest c.buf = ok held)
      (run : c.state.split c.buf.len max x = ok (.Line piece, rest, s))
      (deliver : Delivery s held piece body)
      (advance : p.after_line body.len = ok q)
      (later : Calls max q (handed s held body) rest records last out) :
      Calls max p c x ((p, body.val) :: records) last out

variable {max : Std.Usize} {p last : Position} {c out : Cursor}
  {x : Input} {records : List Event}

private theorem divide (bounded : max.val ≤ sliceMax.val) (inv : c.Valid max) (x : Input) :
    ∃ cut t, c.state.next c.buf.len max x = ok (cut, t) ∧
      c.state.split c.buf.len max x = ok (Resync.slices x t cut) := by
  apply Resync.split_exact _ _ _ _ _ bounded
  cases h : c.state with
  | Open => exact (inv.1 h).2
  | _ => exact Nat.zero_le _

private theorem active (bounded : max.val ≤ sliceMax.val) (inv : c.Valid max)
    (reading : c.state ≠ .TooLong) (xs : Input) :
    ∃ held cut, c.state.rest c.buf = ok held ∧
      c.state.next c.buf.len max xs = ok (cut, Resync.after held.val.length cut) ∧
      c.tail max = .pending held.val ∧
      First (code max bounded) (held.val ++ xs.val) (front max held.val xs.val cut) := by
  obtain ⟨held, cut, view, step, first⟩ := next_exact max bounded c.state c.buf xs reading inv.1
  obtain ⟨other, _, read, _, value, _⟩ := Tails.suffix_exact c.state c.buf max
  have eq := Result.ok.inj (read.symm.trans view)
  subst other
  refine ⟨held, cut, view, step, ?_, first⟩
  cases h : c.state <;> simp_all [Cursor.tail]

private theorem fresh (held body : Input) (i : Std.Usize) (max : Std.Usize) :
    let next := handed (Resync.after held.val.length (.Line i)) held body
    next.Valid max ∧ next.tail max = .pending [] := by
  by_cases h : 0 < held.val.length <;>
    simp [handed, Resync.after, h, empty, Cursor.Valid, Cursor.tail, Clear]

private theorem ready {i : Std.Usize} {bounded : max.val ≤ sliceMax.val}
    {held : Input} (first : First (code max bounded) (held.val ++ x.val)
      (front max held.val x.val (.Line i))) :
    (held.val ++ x.val.take i.val).length ≤ max.val ∧
      (x.val.drop (i.val + 1)).length < x.val.length := by
  cases first with
  | found word eq =>
    obtain ⟨body, _, le, equal⟩ := word
    have same := List.append_cancel_right equal
    refine ⟨same ▸ le, ?_⟩
    have width := congrArg List.length eq
    simp only [List.length_append, List.length_singleton] at width
    omega

theorem total (bounded : max.val ≤ sliceMax.val) (p : Position) (c : Cursor)
    (inv : c.Valid max) (x : Input) :
    ∃ events last out, Calls max p c x events last out := by
  obtain ⟨cut, _, decision, run⟩ := divide bounded inv x
  by_cases reading : c.state ≠ .TooLong
  · obtain ⟨held, _, view, step, _, first⟩ := active bounded inv reading x
    rw [decision] at step
    cases step
    cases cut with
    | More =>
      have fits := ((waiting _ bounded _).mp first).2
      let buf : Input := ⟨held.val ++ x.val, by scalar_tac⟩
      exact ⟨_, _, _, .more view run ((Growth.append_iff held x buf).mpr rfl)⟩
    | Over n => exact ⟨_, _, _, .over run⟩
    | Line i =>
      obtain ⟨fits, smaller⟩ := ready first
      let body : Input := ⟨held.val ++ x.val.take i.val, by scalar_tac⟩
      let rest : Input := ⟨x.val.drop (i.val + 1), by scalar_tac⟩
      obtain ⟨q, advance, _, _⟩ := emit max bounded p _ rest.val body first
      obtain ⟨_, _, _, later⟩ := total bounded q _ (fresh held body i max).1 rest
      exact ⟨_, _, _, .line view run ((delivery_iff held _ body i).mpr rfl) advance later⟩
  · rw [not_ne_iff.mp reading, Resync.sticky] at decision
    cases decision
    exact ⟨_, _, _, .over run⟩
termination_by x.val.length
decreasing_by exact smaller

/-- info: 'Anna.LineCalls.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total

private theorem receipt {held : Input} {cut : Cut} {s : State}
    (bounded : max.val ≤ sliceMax.val) (inv : c.Valid max)
    (view : c.state.rest c.buf = ok held)
    (step : c.state.next c.buf.len max x = ok (cut, s))
    (present : cut = .More ∨ ∃ i, cut = .Line i) :
    s = Resync.after held.val.length cut ∧ c.tail max = .pending held.val ∧
      First (code max bounded) (held.val ++ x.val) (front max held.val x.val cut) := by
  have reading : c.state ≠ .TooLong := by
    intro h
    rw [h, Resync.sticky] at step
    rcases present with rfl | ⟨i, rfl⟩ <;> cases step
  obtain ⟨a, b, read, call, pending, first⟩ := active bounded inv reading x
  rw [view] at read
  rw [step] at call
  cases read
  cases call
  exact ⟨rfl, pending, first⟩

/-- The buffer invariant survives every delivery. Even the first
    overflowing byte is accounted for in the logical stream. -/
theorem refines (bounded : max.val ≤ sliceMax.val)
    (trace : Calls max p c x records last out) (inv : c.Valid max) :
    out.Valid max ∧ Read max bounded p (c.tail max) x.val records last (out.tail max) := by
  induction trace with
  | @stop p c x spent nil =>
    refine ⟨inv, [], ?_, rfl⟩
    have clear : c.tail max = .pending [] := by
      rcases spent with h | ⟨h, empty⟩
      · simp [Cursor.tail, h]
      · simp [Cursor.tail, h, empty]
    rw [nil, clear]
    exact Run.pending ((waiting max bounded []).mpr ⟨List.not_mem_nil, Nat.zero_le _⟩)
  | @more p c x held piece buf view read write =>
    obtain ⟨cut, _, run, split⟩ := divide bounded inv x
    rw [read] at split
    cases cut <;> cases split
    obtain ⟨_, pending, first⟩ := receipt bounded inv view run (.inl rfl)
    have clear := (waiting _ bounded _).mp first
    have kept := (Growth.append_iff held x buf).mp write
    rw [pending]
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, [], ?_, rfl⟩
    · rwa [kept]
    · change Run _ _ _ _ [] _ (.pending buf.val)
      rw [kept]
      exact .pending first
  | @over p c x rest read =>
    obtain ⟨cut, _, run, split⟩ := divide bounded inv x
    rw [read] at split
    cases cut <;> cases split
    refine ⟨by simp [failed, Cursor.Valid], [], ?_, rfl⟩
    by_cases reading : c.state ≠ .TooLong
    · obtain ⟨_, cut, _, step, pending, first⟩ := active bounded inv reading x
      rw [run] at step
      cases step
      rw [pending, inv.2 reading, List.nil_append]
      exact Run.over first
    · have h := not_ne_iff.mp reading
      rw [h, Resync.sticky] at run
      cases run
      simp [Cursor.tail, h, Feed, failed]
  | @line p q last c out x held piece body rest s records view read deliver advance _later ih =>
    obtain ⟨cut, _, run, split⟩ := divide bounded inv x
    rw [read] at split
    cases cut <;> cases split
    rename_i i
    obtain ⟨rfl, pending, first⟩ := receipt bounded inv view run (.inr ⟨i, rfl⟩)
    have bytes := (delivery_iff held _ body i).mp deliver
    obtain ⟨valid, empty⟩ := fresh held body i max
    obtain ⟨done, wire, later, rfl⟩ := ih valid
    rw [empty] at later
    change Run _ _ _ ([] ++ x.val.drop (i.val + 1)) _ _ _ at later
    rw [List.nil_append] at later
    have hit : First (code max bounded) (held.val ++ x.val)
        (some (body.val ++ [lf], .record, x.val.drop (i.val + 1))) := by
      rw [bytes]
      exact first
    obtain ⟨next, call, delivered_, prepend⟩ := emit max bounded p _ _ _ hit
    rw [advance] at call
    cases call
    rw [pending]
    exact ⟨done, _, prepend _ _ _ later, by rw [List.map_cons, delivered_]⟩

/-- info: 'Anna.LineCalls.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refines

/-- Taking ownership leaves the same scan state and an empty physical buffer. -/
def taken (s : State) : Cursor := ⟨s, empty, []⟩

/-- No delivered bytes can contribute to a subsequent read or drain. -/
def Cursor.Reset (c : Cursor) (max : Std.Usize) : Prop :=
  c.Valid max ∧ c.tail max = .pending [] ∧
    c.state.rest c.buf = ok empty ∧ c.state.passed max = ok none ∧
    (∀ input, c.state.next c.buf.len max input = State.next .Open 0#usize max input) ∧
    (∀ input limit, c.state.drain input limit = ok (.Done 0#usize, c.state))

private theorem reset_ended (buf : Input) (max : Std.Usize) :
    Cursor.Reset ⟨.Ended, buf, []⟩ max := by
  obtain ⟨xs, _, read, _, eq, _⟩ := Tails.suffix_exact .Ended buf max
  have zero : xs = empty := Subtype.ext eq
  exact ⟨by simp [Cursor.Valid], rfl, zero ▸ read, rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem reset_open (max : Std.Usize) : start.Reset max :=
  ⟨start_valid max, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- The extracted state selects the complete buffer exactly for a split
    line. Retaining it for a borrow and moving it out give the same reset. -/
theorem take_reset {held body : Input} {s : State} {i : Std.Usize}
    (bounded : max.val ≤ sliceMax.val) (inv : c.Valid max)
    (view : c.state.rest c.buf = ok held)
    (step : c.state.next c.buf.len max x = ok (.Line i, s))
    (bytes : body.val = held.val ++ x.val.take i.val) :
    let saved := handed s held body
    ((s = .Ended ∧ 0 < held.val.length ∧ saved.buf = body) ∨
     (s = .Open ∧ held.val = [] ∧ body.val = x.val.take i.val)) ∧
    saved.Reset max ∧ (taken s).Reset max := by
  obtain ⟨rfl, _, _⟩ := receipt bounded inv view step (.inr ⟨i, rfl⟩)
  by_cases split : 0 < held.val.length
  · dsimp only [handed, Resync.after]
    rw [if_pos split, if_pos split]
    exact ⟨.inl ⟨rfl, split, rfl⟩, reset_ended body max, reset_ended empty max⟩
  · have nil : held.val = [] := List.length_eq_zero_iff.mp (by omega)
    dsimp only [handed, Resync.after]
    rw [if_neg split, if_neg split]
    exact ⟨.inr ⟨rfl, nil, by simpa [nil] using bytes⟩, reset_open max, reset_open max⟩

/-- info: 'Anna.LineCalls.take_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms take_reset

/-- The delivered bytes, LF and unread suffix account for the entire input
    and pending prefix. Neither form of ownership carries a prefix forward. -/
theorem handoff {held piece body rest : Input} {s : State}
    (bounded : max.val ≤ sliceMax.val) (inv : c.Valid max)
    (view : c.state.rest c.buf = ok held)
    (read : c.state.split c.buf.len max x = ok (.Line piece, rest, s))
    (deliver : Delivery s held piece body) :
    body.val = held.val ++ piece.val ∧ body.val.length ≤ max.val ∧
      held.val ++ x.val = (body.val ++ [lf]) ++ rest.val ∧
      (handed s held body).Reset max ∧ (taken s).Reset max := by
  obtain ⟨cut, _, run, split⟩ := divide bounded inv x
  rw [read] at split
  cases cut <;> cases split
  rename_i i
  obtain ⟨rfl, _, first⟩ := receipt bounded inv view run (.inr ⟨i, rfl⟩)
  have bytes := (delivery_iff held _ body i).mp deliver
  refine ⟨bytes, ?_, ?_, (take_reset bounded inv view run bytes).2⟩
  · rw [bytes]
    exact (ready first).1
  · rw [bytes]
    cases first with
    | found _ eq => exact eq.symm

/-- info: 'Anna.LineCalls.handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms handoff

/-- Any subsequent chunk gives the same lines, positions, unread suffix
    and EOF decision from either post-delivery cursor. -/
theorem after_delivery (bounded : max.val ≤ sliceMax.val)
    {d other : Cursor} {more : List Event} {q : Position}
    (one : c.Reset max) (two : d.Reset max)
    (left : Calls max p c x records last out) (right : Calls max p d x more q other)
    (test : Tails.Callback) :
    records = more ∧ last = q ∧ out.tail max = other.tail max ∧
      Eof.finish out.state last max out.buf test = Eof.finish other.state q max other.buf test := by
  obtain ⟨_, _, a, rfl⟩ := refines bounded left one.1
  obtain ⟨_, _, b, rfl⟩ := refines bounded right two.1
  rw [one.2.1] at a
  rw [two.2.1] at b
  obtain ⟨rfl, rfl, same⟩ := feed_unique a b
  have view := projects out max
  rw [same] at view
  exact ⟨rfl, rfl, same, Eof.line_same view (projects other max) _ _⟩

/-- info: 'Anna.LineCalls.after_delivery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_delivery

/-- All calls see the same deliveries, counters, pending or unread
    bytes, and EOF result, even if only one trace uses a buffer. -/
theorem chunk_split (bounded : max.val ≤ sliceMax.val) (inv : c.Valid max)
    {a b together : Input} (bytes : together.val = a.val ++ b.val)
    {left right : List Event} {q r : Position} {mid part : Cursor}
    (one : Calls max p c together records last out)
    (first : Calls max p c a left q mid) (second : Calls max q mid b right r part)
    (test : Tails.Callback) :
    records = left ++ right ∧ last = r ∧ out.tail max = part.tail max ∧
      Eof.finish out.state last max out.buf test = Eof.finish part.state r max part.buf test := by
  obtain ⟨_, all⟩ := refines bounded one inv
  obtain ⟨good, before⟩ := refines bounded first inv
  obtain ⟨_, after⟩ := refines bounded second good
  rw [bytes] at all
  exact Eof.line_split all before after (projects _ _) (projects _ _) test

/-- info: 'Anna.LineCalls.chunk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunk_split

end Anna.LineCalls
