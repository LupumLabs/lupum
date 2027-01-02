import Anna.FrameReads
import Anna.Eof

/-! Observations of the frame reader on one chunk. Failed verification
    ends the stream. A later offered byte makes the failure interior. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.geometry anna.control anna.position Anna.Geometry Anna.FrameStream Anna.Chunks
open Anna.Transfers Anna.FrameReads

namespace Anna.FrameCalls

structure Cursor where
  state : State
  buf : Input
  unread : Bytes

def start : Cursor := ⟨.NeedHeader, empty, []⟩

def Cursor.Valid (c : Cursor) (g : Layout) : Prop :=
  (Live g c.state c.buf ∧ c.unread = []) ∨
    (∃ n, c.state = .TooLong n) ∨ ((∃ b, c.state = .Corrupt b) ∧ c.unread = [])

def Cursor.tail (c : Cursor) : Tail Std.U64 :=
  match c.state with
  | .TooLong n => .over n c.unread
  | .Corrupt b => .corrupt b
  | _ => .pending (pending c.state c.buf)

def handed (c : Cursor) (frame : Input) : Cursor :=
  ⟨.Ended, if 0 < (pending c.state c.buf).length then frame else empty, []⟩

def failed (n : Std.U64) (unread : Bytes) : Cursor := ⟨.TooLong n, empty, unread⟩

def rejected (interior : Bool) : Cursor := ⟨.Corrupt interior, empty, []⟩

variable {g : Layout} {c out : Cursor} {x : Input} {check : Verify}
  {p last : Position} {events : List Event}

theorem start_valid (valid : Valid g) : start.Valid g :=
  .inl ⟨.inr valid.header_positive, rfl⟩

/-- info: 'Anna.FrameCalls.start_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_valid

private theorem projects (valid : Valid g) (inv : c.Valid g) :
    Eof.Binary c.tail c.state c.buf := by
  cases h : c.state with
  | NeedPayload k =>
    have wait : Waiting g c.buf (.NeedPayload k) := by
      simp [Cursor.Valid, h, Live] at inv
      exact inv.1
    have read := (Frames.classifies_iff g valid c.buf (.NeedBody k)).mpr wait
    simpa only [Cursor.tail, h, pending] using (Eof.from_boundary valid read).2
  | _ => simp [Cursor.tail, h, pending, Eof.Binary]

private theorem fresh (g : Layout) (c : Cursor) (frame : Input) :
    (handed c frame).Valid g ∧ (handed c frame).tail = .pending [] :=
  ⟨.inl ⟨.inl rfl, rfl⟩, rfl⟩

private theorem reading (inv : c.Valid g) {d : Finding}
    (call : Read g c.state c.buf x d) :
    Live g c.state c.buf ∧ c.tail = .pending (pending c.state c.buf) := by
  rcases inv with ⟨live, _⟩ | ⟨n, h⟩ | ⟨⟨b, h⟩, _⟩
  · refine ⟨live, ?_⟩
    cases h : c.state <;> simp_all [Cursor.tail, Live, Waiting]
  all_goals rw [h] at call; cases call with
    | header run _ | body run _ => rw [Control.resume_exact] at run; cases run

abbrev verify (check : Verify) (p : Position) (frame rest old : Input) :=
  State.verify_frame (BuiltinFnOnce _ _) p frame rest old
    (fun pair => ok (check pair.1 pair.2.val))

private theorem verify_iff {q : Position} {frame rest remaining : Input} {s : State}
    (old : Input) :
    verify check p frame rest old = ok ((s, q), remaining) ↔
      State.after_verification p frame.len (check p frame.val) rest.len = ok (s, q) ∧
      remaining = if check p frame.val then rest else empty := by
  unfold verify
  rw [Control.verify_dispatch]
  obtain ⟨next, run⟩ : ∃ next, p.after frame.len = ok next := ⟨_, rfl⟩
  cases answer : check p frame.val <;>
    simp [State.after_verification, run, empty, eq_comm]

/-- A delivery may end on the borrow or be followed by another call
    on an empty slice. The final list records all verifier calls,
    including the frame that caused a rejection. -/
inductive Trace (g : Layout) (check : Verify) :
    Position → Cursor → Input → List Event → Position → Cursor → List Event → Prop where
  | stop {p : Position} {c : Cursor} {x : Input}
      (retained : c.state = .Ended) (nil : x.val = []) : Trace g check p c x [] p c []
  | sticky {p : Position} {c : Cursor} {x : Input} {n : Std.U64}
      (run : c.state.resume x.len = ok (.Fail n, .TooLong n)) :
      Trace g check p c x [] p (failed n (c.unread ++ x.val)) []
  | discard {p : Position} {c : Cursor} {x : Input} {b : Bool}
      (run : c.state.resume x.len = ok (.Discard, .Corrupt b))
      (clear : anna.control.discard x = ok empty) :
      Trace g check p c x [] p (rejected b) []
  | more {p : Position} {c : Cursor} {x buf : Input} {s : State}
      (read : Read g c.state c.buf x (.more s buf)) :
      Trace g check p c x [] p ⟨s, buf, []⟩ []
  | limit {p : Position} {c : Cursor} {x rest : Input} {h : Bytes} {n : Std.U64}
      (read : Read g c.state c.buf x (.limit n h rest)) :
      Trace g check p c x [] p (failed n rest.val) []
  | reject {p q : Position} {c : Cursor} {x frame rest : Input} {b : Bool}
      (read : Read g c.state c.buf x (.frame frame rest))
      (dispatch : ∀ old, verify check p frame rest old = ok ((.Corrupt b, q), empty)) :
      Trace g check p c x [] q (rejected b) [(p, frame.val)]
  | emit {p q last : Position} {c out : Cursor} {x frame rest remaining : Input}
      {events seen : List Event}
      (read : Read g c.state c.buf x (.frame frame rest))
      (dispatch : ∀ old, verify check p frame rest old = ok ((.Ended, q), remaining))
      (later : Trace g check q (handed c frame) remaining events last out seen) :
      Trace g check p c x ((p, frame.val) :: events) last out ((p, frame.val) :: seen)

/-- The read result forgets the verifier log. -/
def Calls (g : Layout) (check : Verify) (p : Position) (c : Cursor) (x : Input)
    (events : List Event) (last : Position) (out : Cursor) : Prop :=
  ∃ seen, Trace g check p c x events last out seen

theorem total (valid : Valid g) (check : Verify) (p : Position)
    (c : Cursor) (inv : c.Valid g) (x : Input) :
    ∃ events last out, Calls g check p c x events last out := by
  rcases inv with ⟨live, _⟩ | ⟨n, h⟩ | ⟨⟨b, h⟩, _⟩
  · obtain ⟨d, read⟩ := read_exists valid live x
    cases d with
    | more => exact ⟨_, _, _, _, .more read⟩
    | limit => exact ⟨_, _, _, _, .limit read⟩
    | frame frame rest =>
      cases pass : check p frame.val with
      | false =>
        exact ⟨_, _, _, _, .reject (q := p) (b := decide (0 < rest.len.val)) read
          (fun old => (verify_iff old).mpr (by rw [pass]; exact ⟨Control.rejected _ _ _, rfl⟩))⟩
      | true =>
        obtain ⟨q, step⟩ : ∃ q, p.after frame.len = ok q := ⟨_, rfl⟩
        obtain ⟨_, _, _, _, later⟩ := total valid check q _ (fresh g c frame).1 rest
        exact ⟨_, _, _, _, .emit read (fun old => (verify_iff old).mpr
          (by rw [pass]; exact ⟨by simp [State.after_verification, step], rfl⟩)) later⟩
  · exact ⟨_, _, _, _, .sticky (n := n) (by rw [h]; rfl)⟩
  · obtain ⟨_, run, _⟩ := corrupt_step g valid check p b x
    exact ⟨_, _, _, _, .discard (by rw [← h] at run; exact run) (Control.discard_exact x)⟩
termination_by x.val.length
decreasing_by exact progress valid live read

/-- info: 'Anna.FrameCalls.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total

private theorem empty_pending (valid : Valid g) : First (code g valid) [] none := by
  apply First.need
  intro w tag word pre
  exact (code g valid).progress word |>.not_ge pre.length_le

/-- A verifier observes each delivery and at most one final rejected frame.
    Corruption inherited from an earlier offer causes no new call. -/
def Logged (g : Layout) (check : Verify) (prior : Tail Std.U64) (input : Bytes)
    (events : List Event) (last : Position) (final : Tail Std.U64) (seen : List Event) : Prop :=
  match prior, final with
  | .pending held, .corrupt _ =>
    ∃ frame rest, Frames.Frame g frame ∧ check last frame = false ∧
      committed events ++ frame ++ rest = held ++ input ∧ seen = events ++ [(last, frame)]
  | _, _ => seen = events

/-- A read trace implements both the logical deliveries and the exact verifier log. -/
theorem trace_exact {seen : List Event} (valid : Valid g)
    (trace : Trace g check p c x events last out seen) (inv : c.Valid g) :
    out.Valid g ∧ Feed (code g valid) check p c.tail x.val events last out.tail ∧
      Logged g check c.tail x.val events last out.tail seen := by
  induction trace with
  | @stop p c x retained nil =>
    refine ⟨inv, ?_⟩
    rw [nil, show c.tail = .pending [] by simp [Cursor.tail, retained, pending]]
    exact ⟨Run.pending (empty_pending valid), rfl⟩
  | @sticky p c x n run =>
    rw [Control.resume_exact] at run
    cases h : c.state <;> rw [h] at run <;> cases run
    exact ⟨.inr (.inl ⟨_, rfl⟩), by simp [Cursor.tail, h, Feed, failed, Logged]⟩
  | @discard p c x b run _ =>
    rw [Control.resume_exact] at run
    cases h : c.state <;> rw [h] at run <;> cases run
    exact ⟨.inr (.inr ⟨⟨_, rfl⟩, rfl⟩), by simp [Cursor.tail, h, Feed, rejected, Logged]⟩
  | @more p c x buf s read =>
    obtain ⟨live, view⟩ := reading inv read
    obtain ⟨hit, same, wait⟩ := read_exact valid live read
    have next : Cursor.tail ⟨s, buf, []⟩ = .pending buf.val := by
      cases s <;> simp_all [Waiting, Cursor.tail, pending]
    refine ⟨.inl ⟨.inr wait, rfl⟩, ?_⟩
    rw [view, next, same]
    exact ⟨Run.pending hit, rfl⟩
  | limit read =>
    obtain ⟨live, view⟩ := reading inv read
    rw [view]
    exact ⟨.inr (.inl ⟨_, rfl⟩), Run.over (read_exact valid live read).1, rfl⟩
  | @reject p q c x frame rest b read dispatch =>
    obtain ⟨live, view⟩ := reading inv read
    obtain ⟨_, _, call, result⟩ := verified_step g valid check p _ frame rest
      (read_exact valid live read).1
    have step := ((verify_iff x).mp (dispatch x)).1
    rw [step] at call
    cases call
    have bad : check p frame.val ≠ true := by
      intro pass
      rw [if_pos pass] at result
      cases result.1
    rw [if_neg bad] at result
    obtain ⟨_, eq, same, run⟩ := result
    subst q
    cases eq
    rw [view]
    refine ⟨.inr (.inr ⟨⟨_, rfl⟩, rfl⟩), run, ?_⟩
    cases (read_exact valid live read).1 with
    | found word split => exact ⟨frame.val, rest.val, word, by simpa using bad, split, rfl⟩
  | @emit p q last c out x frame rest remaining events seen read dispatch _ ih =>
    obtain ⟨live, view⟩ := reading inv read
    obtain ⟨_, _, call, result⟩ := verified_step g valid check p _ frame rest
      (read_exact valid live read).1
    obtain ⟨step, same⟩ := (verify_iff x).mp (dispatch x)
    rw [step] at call
    cases call
    have pass : check p frame.val = true := by
      cases h : check p frame.val with
      | true => rfl
      | false => simp [h] at result
    rw [if_pos pass] at result same
    subst remaining
    obtain ⟨good, nil⟩ := fresh g c frame
    obtain ⟨final, later, log⟩ := ih good
    rw [nil] at later log
    rw [view]
    refine ⟨final, result.2 _ _ _ later, ?_⟩
    have split : frame.val ++ rest.val = pending c.state c.buf ++ x.val := by
      cases (read_exact valid live read).1 with
      | found _ h => exact h
    generalize out.tail = t at log ⊢
    cases t with
    | pending | over => exact congrArg (List.cons (p, frame.val)) log
    | corrupt =>
      obtain ⟨w, tail, word, bad, eq, used⟩ := log
      rw [List.nil_append] at eq
      refine ⟨w, tail, word, bad, ?_, by simp only [used, List.cons_append]⟩
      change (frame.val ++ committed events) ++ w ++ tail = _
      rw [List.append_assoc, List.append_assoc, ← List.append_assoc (committed events), eq, split]

/-- info: 'Anna.FrameCalls.trace_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trace_exact

/-- Forgetting the verifier log preserves both sticky outcomes. -/
theorem refines (valid : Valid g) (trace : Calls g check p c x events last out) (inv : c.Valid g) :
    out.Valid g ∧ Feed (code g valid) check p c.tail x.val events last out.tail := by
  obtain ⟨_, trace⟩ := trace
  obtain ⟨end_, feed, _⟩ := trace_exact valid trace inv
  exact ⟨end_, feed⟩

/-- info: 'Anna.FrameCalls.refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refines

private theorem Logged.unique {s t : Tail Std.U64} {xs : Bytes} {a b : List Event}
    (valid : Valid g) (left : Logged g check s xs events last t a)
    (right : Logged g check s xs events last t b) : a = b := by
  cases s <;> cases t <;> try exact Eq.trans left (Eq.symm right)
  obtain ⟨frame, rest, word, _, split, rfl⟩ := left
  obtain ⟨other, tail, alt, _, also, rfl⟩ := right
  rw [List.append_assoc] at split also
  have eq := List.append_cancel_left (split.trans also.symm)
  have one : First (code g valid) (frame ++ rest) (some (frame, .record, rest)) :=
    .found word rfl
  have two : First (code g valid) (frame ++ rest) (some (other, .record, tail)) :=
    .found alt eq.symm
  cases first_unique one two
  rfl

private theorem Logged.append {s t u : Tail Std.U64} {xs ys : Bytes}
    {left right a b : List Event} {q r : Position} {valid : Valid g}
    (before : Feed (code g valid) check p s xs left q t)
    (after_ : Feed (code g valid) check q t ys right r u)
    (first : Logged g check s xs left q t a) (second : Logged g check t ys right r u b) :
    Logged g check s (xs ++ ys) (left ++ right) r u (a ++ b) := by
  cases s with
  | over | corrupt =>
    obtain ⟨rfl, rfl, rfl⟩ := before
    obtain ⟨rfl, rfl, rfl⟩ := after_
    rw [show a = [] from first, show b = [] from second]
    rfl
  | pending held =>
    cases t with
    | over =>
      obtain ⟨rfl, rfl, rfl⟩ := after_
      rw [show a = left from first, show b = [] from second]
      rfl
    | corrupt =>
      obtain ⟨rfl, rfl, rfl⟩ := after_
      obtain ⟨frame, rest, word, bad, split, rfl⟩ := first
      rw [show b = [] from second, List.append_nil, List.append_nil]
      exact ⟨frame, rest ++ ys, word, bad, by rw [← List.append_assoc, split, List.append_assoc], rfl⟩
    | pending buf =>
      rw [show a = left from first]
      cases u with
      | pending | over => exact congrArg (List.append left) second
      | corrupt =>
        obtain ⟨frame, rest, word, bad, split, rfl⟩ := second
        simp only [Feed] at before
        have done : committed left ++ buf = held ++ xs := conservation before
        have join : committed (left ++ right) = committed left ++ committed right := by
          simp [committed]
        refine ⟨frame, rest, word, bad, ?_, (List.append_assoc _ _ _).symm⟩
        rw [join, List.append_assoc, List.append_assoc, ← List.append_assoc (committed right),
          split, ← List.append_assoc, done, List.append_assoc]

/-- Splitting preserves every verification position and frame, including
    the rejected frame even when its suffix arrives in a later offer. -/
theorem verifier_split (valid : Valid g) (inv : c.Valid g)
    {a b together : Input} (bytes : together.val = a.val ++ b.val)
    {left right seen before after_ : List Event} {q r : Position} {mid part : Cursor}
    (one : Trace g check p c together events last out seen)
    (first : Trace g check p c a left q mid before)
    (second : Trace g check q mid b right r part after_) :
    seen = before ++ after_ ∧ events = left ++ right ∧ last = r ∧ out.tail = part.tail := by
  obtain ⟨_, whole, log⟩ := trace_exact valid one inv
  obtain ⟨good, l, xlog⟩ := trace_exact valid first inv
  obtain ⟨_, rrun, ylog⟩ := trace_exact valid second good
  rw [bytes] at whole log
  obtain ⟨rfl, rfl, same⟩ := feed_unique whole (Chunks.append l rrun)
  rw [same] at log
  exact ⟨Logged.unique valid log (Logged.append l rrun xlog ylog), rfl, rfl, same⟩

/-- info: 'Anna.FrameCalls.verifier_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verifier_split

/-- The comparison includes the verification position, the unread
    suffix on overflow, interior corruption and the result at EOF. -/
theorem chunk_split (valid : Valid g) (inv : c.Valid g)
    {a b together : Input} (bytes : together.val = a.val ++ b.val)
    {left right : List Event} {q r : Position} {mid part : Cursor}
    (one : Calls g check p c together events last out)
    (first : Calls g check p c a left q mid) (second : Calls g check q mid b right r part)
    (test : FrameEnd.Callback) :
    events = left ++ right ∧ last = r ∧ out.tail = part.tail ∧
      FrameEnd.close out.state last g out.buf test = FrameEnd.close part.state r g part.buf test := by
  obtain ⟨end₁, all⟩ := refines valid one inv
  obtain ⟨good, before⟩ := refines valid first inv
  obtain ⟨end₂, after⟩ := refines valid second good
  rw [bytes] at all
  exact Eof.binary_split all before after (projects valid end₁) (projects valid end₂) test

/-- info: 'Anna.FrameCalls.chunk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunk_split

/-- A fixed fallible tail check observes the same suffix at either split,
    including when it returns a domain error. -/
theorem try_chunk_split {E : Type} (valid : Valid g) (inv : c.Valid g)
    {a b together : Input} (bytes : together.val = a.val ++ b.val)
    {left right : List Event} {q r : Position} {mid part : Cursor}
    (one : Calls g check p c together events last out)
    (first : Calls g check p c a left q mid) (second : Calls g check q mid b right r part)
    (test : FrameEnd.Checker E) :
    events = left ++ right ∧ last = r ∧ out.tail = part.tail ∧
      FrameEnd.tryClose out.state last g out.buf test =
        FrameEnd.tryClose part.state r g part.buf test := by
  obtain ⟨end₁, all⟩ := refines valid one inv
  obtain ⟨good, before⟩ := refines valid first inv
  obtain ⟨end₂, after⟩ := refines valid second good
  rw [bytes] at all
  obtain ⟨rfl, rfl, same⟩ := feed_unique all (Chunks.append before after)
  have view := projects valid end₁
  rw [same] at view
  exact ⟨rfl, rfl, same, Eof.try_same view (projects valid end₂) _ _ _⟩

/-- info: 'Anna.FrameCalls.try_chunk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms try_chunk_split

private theorem accounted (valid : Valid g) (inv : c.Valid g) {held : Bytes}
    (ready : c.tail = .pending held) (trace : Calls g check p c x events last out) :
    out.Valid g ∧
      Chunks.Ended (code g valid) check last (held ++ x.val) (committed events) out.tail := by
  obtain ⟨finished, feed⟩ := refines valid trace inv
  rw [ready, Feed] at feed
  exact ⟨finished, conservation feed⟩

/-- Rejection discards the suffix. Its presence still distinguishes
    interior corruption from a rejected frame at EOF. -/
theorem on_rejection (valid : Valid g) (inv : c.Valid g) {held : Bytes}
    (ready : c.tail = .pending held) (trace : Calls g check p c x events last out)
    {interior : Bool} (bad : out.state = .Corrupt interior) :
    out.unread = [] ∧ ∃ frame rest, Frames.Frame g frame ∧ check last frame = false ∧
      committed events ++ frame ++ rest = held ++ x.val ∧ interior = decide (0 < rest.length) := by
  obtain ⟨finished, bytes⟩ := accounted valid inv ready trace
  rw [show out.tail = .corrupt interior by simp [Cursor.tail, bad]] at bytes
  simp [Cursor.Valid, bad, Live, Waiting] at finished
  exact ⟨finished, bytes⟩

/-- info: 'Anna.FrameCalls.on_rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms on_rejection

/-- An oversized declaration consumes exactly the header and leaves
    its entire suffix with the caller. -/
theorem on_overlength (valid : Valid g) (inv : c.Valid g) {held : Bytes}
    (ready : c.tail = .pending held) (trace : Calls g check p c x events last out)
    {n : Std.U64} (large : out.state = .TooLong n) :
    ∃ header : Bytes, header.length = g.header_bytes.val ∧ Wire.declared g header = n.val ∧
      g.max_payload.val < n.val ∧ committed events ++ header ++ out.unread = held ++ x.val := by
  obtain ⟨_, bytes⟩ := accounted valid inv ready trace
  rw [show out.tail = .over n out.unread by simp [Cursor.tail, large]] at bytes
  obtain ⟨header, ⟨len, value, over⟩, same⟩ := bytes
  exact ⟨header, len, value, over, same⟩

/-- info: 'Anna.FrameCalls.on_overlength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms on_overlength

end Anna.FrameCalls
