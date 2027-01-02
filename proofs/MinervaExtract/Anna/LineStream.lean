import Anna.Chunks
import Anna.Resync
import Anna.Tails

/-! The newline belongs to the wire record, never to the delivered
    line. The first overlength byte leaves an exact unread suffix. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.line anna.position Anna.Chunks Anna.Routes
open Anna.Lines (Clear lf Boundary before room_for_lf)

namespace Anna.LineStream

def Segment (max : Std.Usize) (xs : Bytes) : Mark Std.Usize → Prop
  | .record => ∃ body, Clear body ∧ body.length ≤ max.val ∧ xs = body ++ [lf]
  | .limit n => Clear xs ∧ xs.length = max.val + 1 ∧ n = max

private theorem unique {max : Std.Usize} {xs ys : Bytes} {a b : Mark Std.Usize}
    (x : Segment max xs a) (y : Segment max ys b) (pre : xs <+: ys) : xs = ys ∧ a = b := by
  cases a <;> cases b <;> simp only [Segment] at x y
  · obtain ⟨u, _, _, rfl⟩ := x
    obtain ⟨v, hv, _, rfl⟩ := y
    have le := before pre (List.prefix_append v [lf]) hv
    have upper := pre.length_le
    refine ⟨pre.eq_of_length ?_, rfl⟩
    simp only [List.length_append, List.length_singleton] at upper ⊢
    omega
  · obtain ⟨body, _, _, rfl⟩ := x
    exact (y.1 (pre.subset (by simp))).elim
  · obtain ⟨body, _, count, rfl⟩ := y
    have size := pre.length_le
    have eq : xs = body ++ [lf] := pre.eq_of_length (by
      simp only [List.length_append, List.length_singleton] at size ⊢; omega)
    exact (x.1 (by rw [eq]; simp)).elim
  · exact ⟨pre.eq_of_length (x.2.1.trans y.2.1.symm), congrArg Mark.limit (x.2.2.trans y.2.2.symm)⟩

def code (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) : Code Std.Usize where
  word := Segment max
  progress := by
    intro xs k valid
    cases k with
    | record => obtain ⟨_, _, _, rfl⟩ := valid; simp
    | limit => rw [valid.2.1]; omega
  bounded := by
    intro xs k valid
    have le : xs.length ≤ max.val + 1 := by
      cases k with
      | record =>
        obtain ⟨body, _, fits, rfl⟩ := valid
        simp [fits]
      | limit => exact valid.2.1.le
    have small := le.trans (room_for_lf max bounded)
    refine ⟨Usize.ofNatCore xs.length (by scalar_tac), ?_⟩
    rw [Usize.ofNatCore_val_eq]
  unique := unique

private theorem decompose (xs : Bytes) :
    Clear xs ∨ ∃ body rest, Clear body ∧ body ++ lf :: rest = xs := by
  induction xs with
  | nil => exact .inl (by simp [Clear])
  | cons byte xs ih =>
    by_cases hit : byte = lf
    · subst byte
      exact .inr ⟨[], xs, by simp [Clear], rfl⟩
    rcases ih with clear | ⟨body, rest, clear, split⟩
    · exact .inl (by simp [Clear, Ne.symm hit, show lf ∉ xs from clear])
    · exact .inr ⟨byte :: body, rest, by simp [Clear, Ne.symm hit, show lf ∉ body from clear],
        by simp [split]⟩

/-- Pending bytes can be represented in one buffer and contain no LF. -/
theorem waiting (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) (xs : Bytes) :
    First (code max bounded) xs none ↔ Clear xs ∧ xs.length ≤ max.val := by
  constructor
  · intro pending
    cases pending with
    | need no =>
      have short (body : Bytes) (clear : Clear body) (pre : body <+: xs) :
          body.length ≤ max.val := by
        by_contra! longer
        have clean : Clear (body.take (max.val + 1)) :=
          fun h => clear ((List.take_prefix _ body).subset h)
        exact no _ (.limit max) ⟨clean, by rw [List.length_take, min_eq_left longer], rfl⟩
          ((List.take_prefix _ body).trans pre)
      rcases decompose xs with clean | ⟨body, rest, clear, rfl⟩
      · exact ⟨clean, short xs clean (List.prefix_refl _)⟩
      · have len := short body clear (List.prefix_append _ _)
        exact (no _ .record ⟨body, clear, len, rfl⟩ ⟨rest, by simp⟩).elim
  · rintro ⟨clear, len⟩
    apply First.need
    intro w tag valid pre
    cases tag with
    | record =>
      obtain ⟨body, _, _, rfl⟩ := valid
      exact clear (pre.subset (by simp))
    | limit =>
      have size := pre.length_le
      rw [valid.2.1] at size
      omega

/-- info: 'Anna.LineStream.waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms waiting

def front (max : Std.Usize) (held xs : Bytes) : Cut → Option (Bytes × Mark Std.Usize × Bytes)
  | .More => none
  | .Line i => some ((held ++ xs.take i.val) ++ [lf], .record, xs.drop (i.val + 1))
  | .Over n => some (held ++ xs.take n.val, .limit max, xs.drop n.val)

private theorem join {a b : Bytes} (x : Clear a) (y : Clear b) : Clear (a ++ b) := by
  simp [Clear, show lf ∉ a from x, show lf ∉ b from y]

private theorem first {max : Std.Usize} (bounded : max.val ≤ sliceMax.val)
    {held xs : Bytes} {cut : Cut} (clear : Clear held)
    (valid : Boundary held.length max.val xs cut) :
    First (code max bounded) (held ++ xs) (front max held xs cut) := by
  cases valid with
  | more fits clean =>
    exact (waiting _ bounded _).mpr ⟨join clear clean, by rwa [List.length_append]⟩
  | line i fits present clean split =>
    apply First.found
    · exact ⟨_, join clear clean, by rw [List.length_append, List.length_take]; omega, rfl⟩
    · simp [List.append_assoc, split]
  | over n len present clean =>
    apply First.found
    · exact ⟨join clear clean, by rw [List.length_append, List.length_take]; omega, rfl⟩
    · rw [List.append_assoc, List.take_append_drop]

/-- A fresh call after emission ignores any previous contents. The
    concatenation itself need not fit a slice. -/
theorem next_exact (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) (s : State)
    (buf input : Slice Std.U8) (active : s ≠ .TooLong)
    (inv : s = .Open → Clear buf.val ∧ buf.val.length ≤ max.val) :
    ∃ held cut, s.rest buf = ok held ∧
      s.next buf.len max input = ok (cut, Resync.after held.val.length cut) ∧
      First (code max bounded) (held.val ++ input.val) (front max held.val input.val cut) := by
  obtain ⟨held, _, rest, _, xs, _⟩ := Tails.suffix_exact s buf max
  have size : (Resync.pending s buf.len).val = held.val.length := by
    cases s <;> simp [Resync.pending, xs]
  have valid : Clear held.val ∧ held.val.length ≤ max.val := by
    cases s with
    | Open => rw [xs]; exact inv rfl
    | _ => simp [xs, Clear]
  obtain ⟨cut, run, step⟩ := Resync.next_exact s buf.len max input active
    (size.trans_le valid.2) bounded
  rw [size] at run step
  exact ⟨_, _, rest, run, first bounded valid.1 step⟩

/-- info: 'Anna.LineStream.next_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_exact

/-- Line framing never consults a content predicate. -/
def accept : Verify := fun _ _ => true

def delivered (event : Event) : Event := (event.1, event.2.dropLast)

theorem emit (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) (p : Position)
    (input rest : Bytes) (line : Slice Std.U8)
    (found : First (code max bounded) input (some (line.val ++ [lf], .record, rest))) :
    ∃ q, p.after_line line.len = ok q ∧ delivered (p, line.val ++ [lf]) = (p, line.val) ∧
      ∀ events last tail, Run (code max bounded) accept q rest events last tail →
        Run (code max bounded) accept p input ((p, line.val ++ [lf]) :: events) last tail := by
  have fits : line.val.length ≤ max.val := by
    cases found with
    | found valid _ =>
      obtain ⟨body, _, le, eq⟩ := valid
      rwa [List.append_cancel_right eq]
  obtain ⟨n, add, width⟩ := spec_imp_exists
    (UScalar.add_spec (x := line.len) (y := 1#usize) (by
      simpa using (Nat.add_le_add_right fits 1).trans (room_for_lf max bounded)))
  obtain ⟨q, advance⟩ : ∃ q, p.after n = ok q := ⟨_, rfl⟩
  refine ⟨q, by simp only [Position.after_line, add, bind_tc_ok, advance], by simp [delivered], ?_⟩
  exact fun _ _ _ later =>
    .emit found rfl ⟨n, by simpa using width, advance⟩ later

/-- info: 'Anna.LineStream.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emit

/-- Once overflow is reported the unread suffix is preserved verbatim. -/
theorem sticky (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) (p : Position)
    (buf input : Slice Std.U8) (unread : Bytes) :
    State.next .TooLong buf.len max input = ok (.Over 0#usize, .TooLong) ∧
      Feed (code max bounded) accept p (.over max unread) input.val [] p
        (.over max (unread ++ input.val)) := ⟨Resync.sticky _ _ _, rfl, rfl, rfl⟩

/-- info: 'Anna.LineStream.sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sticky

def Terminal (max : Std.Usize) : Tail Std.Usize → Prop
  | .pending held => Clear held ∧ held.length ≤ max.val
  | .over n _ => n = max
  | .corrupt _ => False

theorem terminal {max : Std.Usize} {bounded : max.val ≤ sliceMax.val} {p last : Position}
    {xs : Bytes} {events : List Event} {tail : Tail Std.Usize}
    (run : Run (code max bounded) accept p xs events last tail) :
    Terminal max tail := by
  induction run with
  | pending h => exact (waiting _ _ _).mp h
  | over h => cases h with | found valid _ => exact valid.2.2
  | rejected _ bad => cases bad
  | emit _ _ _ _ ih => exact ih

/-- info: 'Anna.LineStream.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal

def Read (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) (start : Position)
    (prior : Tail Std.Usize) (xs : Bytes) (records : List Event) (last : Position)
    (tail : Tail Std.Usize) : Prop :=
  ∃ wire, Feed (code max bounded) accept start prior xs wire last tail ∧
    records = wire.map delivered

/-- Deliveries exclude LF. Positions include LF. Both and the complete
    terminal state, including unread overflow bytes, are split-invariant. -/
theorem chunk_split (max : Std.Usize) (bounded : max.val ≤ sliceMax.val) (start : Position)
    (prior : Tail Std.Usize) (a b : Bytes) :
    ∃ records last tail, Read max bounded start prior (a ++ b) records last tail ∧
      ∀ left q mid right r z, Read max bounded start prior a left q mid →
        Read max bounded q mid b right r z →
        records = left ++ right ∧ last = r ∧ tail = z := by
  obtain ⟨wire, last, tail, one⟩ := feed_exists (code max bounded) accept start prior (a ++ b)
  refine ⟨_, _, _, ⟨_, one, rfl⟩, ?_⟩
  rintro _ _ _ _ _ _ ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := feed_unique one (Chunks.append x y)
  exact ⟨List.map_append, rfl, rfl⟩

/-- info: 'Anna.LineStream.chunk_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chunk_split

end Anna.LineStream
