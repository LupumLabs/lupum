import Anna.Chunks
import Anna.Frames
import Anna.Control

/-! Both a complete frame and an excessive header end a read.
    The latter consumes just the header and never calls the verifier. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.geometry Anna.Geometry Anna.Frames Anna.Chunks

namespace Anna.FrameStream

def Segment (g : Layout) (xs : Bytes) : Mark Std.U64 → Prop
  | .record => Frame g xs
  | .limit n => xs.length = g.header_bytes.val ∧ Wire.declared g xs = n.val ∧
      g.max_payload.val < n.val

private theorem header {g : Layout} {xs : Bytes} {k : Mark Std.U64}
    (h : Segment g xs k) : g.header_bytes.val ≤ xs.length := by
  cases k with
  | record => exact h.1.1
  | limit => exact h.1.ge

private theorem unique {g : Layout} (valid : Valid g) {x y : Bytes} {a b : Mark Std.U64}
    (u : Segment g x a) (v : Segment g y b) (pre : x <+: y) : x = y ∧ a = b := by
  have same := Wire.stable valid (header u) pre
  cases a <;> cases b <;> simp only [Segment, Frame, Permitted, size] at u v
  · exact ⟨pre.eq_of_length (by rw [u.2, v.2, same]), rfl⟩
  · omega
  · omega
  · exact ⟨pre.eq_of_length (u.1.trans v.1.symm), by rw [Mark.limit.injEq, UScalar.eq_equiv]; omega⟩

def code (g : Layout) (valid : Valid g) : Code Std.U64 where
  word := Segment g
  progress := by
    intro xs k h
    have room := valid.1
    have full := header h
    obtain ⟨_, _, w, pos, _⟩ := width_exact g.length_width
    omega
  bounded := by
    intro xs k h
    have max := valid.2
    have hi : xs.length ≤ Routes.sliceMax.val := by
      cases k <;> simp only [Segment, Frame, Permitted, size, total] at h
      all_goals unfold total at max; omega
    have small := lt_of_le_of_lt hi Routes.sliceMax.hBounds
    exact ⟨Usize.ofNatCore xs.length small, Usize.ofNatCore_val_eq small⟩
  unique := unique valid

/-- Interpret the extracted boundary at a logical stream cursor. -/
def front (g : Layout) (xs : Bytes) : Boundary → Option (Bytes × Mark Std.U64 × Bytes)
  | .NeedHeader | .NeedBody _ => none
  | .TooLong n => some (xs.take g.header_bytes.val, .limit n, xs.drop g.header_bytes.val)
  | .Complete k => some (xs.take k.val, .record, xs.drop k.val)

private theorem incomplete (g : Layout) (valid : Valid g) {xs : Bytes}
    (full : Permitted g xs) (short : xs.length < size g xs) :
    First (code g valid) xs none := by
  apply First.need
  intro w tag v pre
  have same := Wire.stable valid (header v) pre
  cases tag with
  | record =>
    change Frame g w at v
    have eq : w.length = size g xs := by rw [v.2, size, size, same]
    exact short.not_ge (eq ▸ pre.length_le)
  | limit n =>
    change Segment g w (.limit n) at v
    exact v.2.2.not_ge (by rw [← v.2.1, same]; exact full.2)

theorem first_exact (g : Layout) (valid : Valid g) (input : Slice Std.U8) :
    ∃ b, g.boundary input = ok b ∧ First (code g valid) input.val (front g input.val b) := by
  obtain ⟨b, run, h⟩ := boundary_exact g valid input
  refine ⟨b, run, ?_⟩
  cases b with
  | NeedHeader =>
    apply First.need
    intro w tag v pre
    exact (not_lt.mpr ((header v).trans pre.length_le)) h
  | NeedBody k =>
    obtain ⟨full, count, short⟩ := h
    exact incomplete g valid full (by rwa [← count])
  | TooLong n =>
    obtain ⟨le, eq, large⟩ := h
    have len : (input.val.take g.header_bytes.val).length = g.header_bytes.val := by
      rw [List.length_take, min_eq_left le]
    exact .found ⟨len, (Wire.stable valid len.ge (List.take_prefix _ _)).trans eq.symm, large⟩
      (List.take_append_drop _ _)
  | Complete k =>
    obtain ⟨w, hw, pre, len⟩ := (whole_exact g valid input k).mp run
    apply First.found _ (List.take_append_drop _ _)
    change Frame g (input.val.take k.val)
    rwa [← len, List.prefix_iff_eq_take.mp pre |>.symm]

/-- info: 'Anna.FrameStream.first_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_exact

/-- Transfers consume precisely a prefix of the new input. In particular
    the concatenated stream need not fit in one machine slice. -/
theorem transfer_parts (k : Std.Usize) (held input : Slice Std.U8)
    (le : held.val.length ≤ k.val) :
    ∃ n ready, transfer k held.len input.len = ok (n, ready) ∧
      (ready = true ↔ k.val ≤ (held.val ++ input.val).length) ∧
      held.val ++ input.val.take n.val = (held.val ++ input.val).take k.val ∧
      input.val.drop n.val = (held.val ++ input.val).drop k.val := by
  obtain ⟨n, ready, call, value, _, _, complete, _⟩ :=
    transfer_exact k held.len input.len (by simpa using le)
  simp only [Slice.len_val, Slice.length] at value complete
  refine ⟨n, ready, call, by rw [complete, List.length_append]; omega, ?_, ?_⟩
  · rw [List.take_append, List.take_of_length_le le, value, min_comm,
      ← List.take_take, List.take_length]
  · rw [List.drop_append, List.drop_eq_nil_of_le le, List.nil_append, value]
    rcases le_total input.val.length (k.val - held.val.length) with h | h
    · rw [min_eq_left h, List.drop_length, List.drop_eq_nil_of_le h]
    · rw [min_eq_right h]

/-- info: 'Anna.FrameStream.transfer_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_parts

/-- A previously decoded header is sufficient. Filling to its target
    cannot skip a byte of the following frame or omit a trailer byte. -/
theorem body_step (g : Layout) (valid : Valid g) (k : Std.Usize)
    (held input : Slice Std.U8) (full : Permitted g held.val)
    (goal : k.val = size g held.val) (le : held.val.length ≤ k.val) :
    ∃ n ready, transfer k held.len input.len = ok (n, ready) ∧
      First (code g valid) (held.val ++ input.val)
        (if ready then some (held.val ++ input.val.take n.val, .record, input.val.drop n.val)
          else none) := by
  obtain ⟨n, ready, call, enough, bytes, rest⟩ := transfer_parts k held input le
  have same := Wire.stable valid full.1 (List.prefix_append held.val input.val)
  refine ⟨n, ready, call, ?_⟩
  split
  next h =>
    have len : (held.val ++ input.val.take n.val).length = k.val := by
      rw [bytes, List.length_take, min_eq_left (enough.mp h)]
    have fixed := Wire.stable valid full.1 (List.prefix_append held.val (input.val.take n.val))
    apply First.found
    · change Frame g (held.val ++ input.val.take n.val)
      refine ⟨⟨full.1.trans (by omega), by rw [← fixed]; exact full.2⟩, ?_⟩
      rw [len, goal, size, size, fixed]
    · rw [bytes, rest, List.take_append_drop]
  next h =>
    have short := Nat.lt_of_not_ge (mt enough.mpr h)
    apply incomplete g valid
    · exact ⟨full.1.trans (List.prefix_append _ _).length_le, by rw [← same]; exact full.2⟩
    · rwa [goal, size, same] at short

/-- info: 'Anna.FrameStream.body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_step

/-- Buffered headers reject, or fill to the decoded frame boundary.
    A zero-length second transfer is allowed. -/
def AfterHeader (g : Layout) (valid : Valid g) (h rest : Slice Std.U8) : Boundary → Prop
  | .NeedHeader => False
  | .TooLong n => First (code g valid) (h.val ++ rest.val) (some (h.val, .limit n, rest.val))
  | .NeedBody k | .Complete k =>
    ∃ n ready, transfer k h.len rest.len = ok (n, ready) ∧
      First (code g valid) (h.val ++ rest.val)
        (if ready then some (h.val ++ rest.val.take n.val, .record, rest.val.drop n.val)
          else none)

private theorem dispatch (g : Layout) (valid : Valid g) (h rest : Slice Std.U8)
    (full : h.val.length = g.header_bytes.val) :
    ∃ b, g.boundary h = ok b ∧ AfterHeader g valid h rest b := by
  obtain ⟨b, call, exact_⟩ := boundary_exact g valid h
  refine ⟨b, call, ?_⟩
  have safe : ∀ k : Std.Usize, k.val = size g h.val → h.val.length ≤ k.val := by
    intro k eq
    unfold size total at eq
    omega
  cases b with
  | NeedHeader => exact (full.not_lt exact_).elim
  | TooLong n => exact .found ⟨full, exact_.2.1.symm, exact_.2.2⟩ rfl
  | NeedBody k | Complete k =>
    exact body_step g valid k h rest exact_.1 exact_.2.1 (safe k exact_.2.1)

/-- A split header consumes no body bytes before checking the ceiling. -/
theorem header_step (g : Layout) (valid : Valid g) (held input : Slice Std.U8)
    (short : held.val.length < g.header_bytes.val) :
    ∃ n ready, transfer g.header_bytes held.len input.len = ok (n, ready) ∧
      (if ready then ∃ h : Slice Std.U8, h.val = held.val ++ input.val.take n.val ∧
        h.val.length = g.header_bytes.val ∧ h.val ++ (input.drop n).val = held.val ++ input.val ∧
        ∃ b, g.boundary h = ok b ∧ AfterHeader g valid h (input.drop n) b
      else First (code g valid) (held.val ++ input.val) none) := by
  obtain ⟨n, ready, run, enough, bytes, _⟩ := transfer_parts g.header_bytes held input short.le
  refine ⟨n, ready, run, ?_⟩
  split
  next hit =>
    have len : (held.val ++ input.val.take n.val).length = g.header_bytes.val := by
      rw [bytes, List.length_take, min_eq_left (enough.mp hit)]
    let h : Slice Std.U8 := ⟨held.val ++ input.val.take n.val, by rw [len]; scalar_tac⟩
    refine ⟨h, rfl, len, ?_, dispatch g valid h (input.drop n) len⟩
    change held.val ++ input.val.take n.val ++ input.val.drop n.val = _
    rw [List.append_assoc, List.take_append_drop]
  next miss =>
    exact .need fun _ _ v p => miss (enough.mpr ((header v).trans p.length_le))

/-- info: 'Anna.FrameStream.header_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms header_step

open anna.control anna.position

/-- End of input uniquely determines which bytes are still needed. -/
theorem waiting (g : Layout) (valid : Valid g) (held : Slice Std.U8)
    (pending : First (code g valid) held.val none) :
    (g.boundary held = ok .NeedHeader ∧ held.val.length < g.header_bytes.val) ∨
      ∃ k, g.boundary held = ok (.NeedBody k) ∧ Permitted g held.val ∧
        k.val = size g held.val ∧ held.val.length < k.val := by
  obtain ⟨b, call, step⟩ := first_exact g valid held
  have wait := first_unique step pending
  have exact_ := (classifies_iff g valid held b).mp call
  cases b with
  | NeedHeader => exact .inl ⟨call, exact_⟩
  | NeedBody k => exact .inr ⟨k, call, exact_⟩
  | Complete | TooLong => cases wait

/-- info: 'Anna.FrameStream.waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms waiting

/-- Only a successful verification emits a frame. The returned suffix
    is the next input on success, and evidence of interior damage on failure. -/
theorem verified_step (g : Layout) (valid : Valid g) (check : Verify) (p : Position)
    (input : Bytes) (frame rest : Slice Std.U8)
    (first : First (code g valid) input (some (frame.val, .record, rest.val))) :
    ∃ state q, State.after_verification p frame.len (check p frame.val) rest.len = ok (state, q) ∧
      (if check p frame.val then state = .Ended ∧
         ∀ events last tail, Run (code g valid) check q rest.val events last tail →
           Run (code g valid) check p input ((p, frame.val) :: events) last tail
       else ∃ interior, state = .Corrupt interior ∧ q = p ∧
         Run (code g valid) check p input [] q (.corrupt interior)) := by
  cases h : check p frame.val with
  | true =>
    obtain ⟨q, step⟩ : ∃ q, p.after frame.len = ok q := ⟨_, rfl⟩
    refine ⟨.Ended, q, by simp [State.after_verification, step], rfl, ?_⟩
    exact fun _ _ _ run => .emit first h ⟨frame.len, Slice.len_val _, step⟩ run
  | false =>
    refine ⟨_, p, Control.rejected _ _ _, ?_⟩
    simp only [Bool.false_eq_true, ite_false, Slice.len_val, Slice.length]
    exact ⟨_, rfl, trivial, .rejected first h⟩

/-- info: 'Anna.FrameStream.verified_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verified_step

/-- An overlength witness leaves all later bytes unread. -/
theorem overlong_step (g : Layout) (valid : Valid g) (check : Verify) (p : Position)
    (n : Std.U64) (unread : Bytes) (input : Slice Std.U8) :
    State.resume (.TooLong n) input.len = ok (.Fail n, .TooLong n) ∧
    Feed (code g valid) check p (.over n unread) input.val [] p (.over n (unread ++ input.val)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- info: 'Anna.FrameStream.overlong_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms overlong_step

/-- Once a verifier rejects a frame, all later bytes are discarded. -/
theorem corrupt_step (g : Layout) (valid : Valid g) (check : Verify) (p : Position)
    (was : Bool) (input : Slice Std.U8) :
    ∃ interior, State.resume (.Corrupt was) input.len = ok (.Discard, .Corrupt interior) ∧
      Feed (code g valid) check p (.corrupt was) input.val [] p (.corrupt interior) := by
  refine ⟨was || decide (0 < input.val.length), ?_, rfl, rfl, rfl⟩
  simp only [Control.resume_exact, Slice.len_val, Slice.length]

/-- info: 'Anna.FrameStream.corrupt_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corrupt_step

/-- The same verifier on the same positions and frame bytes yields
    identical deliveries, counters and terminal state at every split. -/
theorem chunk_split (g : Layout) (valid : Valid g) (check : Verify) (p : Position)
    (before : Tail Std.U64) (a b : Bytes) :
    ∃ events last tail, Feed (code g valid) check p before (a ++ b) events last tail ∧
      ∀ left q mid right r z, Feed (code g valid) check p before a left q mid →
        Feed (code g valid) check q mid b right r z →
        events = left ++ right ∧ last = r ∧ tail = z := by
  obtain ⟨events, last, tail, one⟩ := feed_exists (code g valid) check p before (a ++ b)
  exact ⟨events, last, tail, one, fun _ _ _ _ _ _ x y => feed_unique one (Chunks.append x y)⟩

/-- info: 'Anna.FrameStream.chunk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunk_split

end Anna.FrameStream
