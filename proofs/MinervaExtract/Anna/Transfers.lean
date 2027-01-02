import Anna.FrameStream
import Anna.Growth

/-! Buffered reads call transfer at most twice, first to complete a
    partial header and then to reach the declared end of the frame. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.geometry anna.control Anna.Geometry Anna.Frames Anna.FrameStream Anna.Chunks

namespace Anna.Transfers

abbrev Input := Slice Std.U8

/-- One physical fill. The cursor comes from the same write as the new buffer. -/
structure Transfer (k : Std.Usize) (held input : Input) (n : Std.Usize) (ready : Bool)
    (buf rest : Input) : Prop where
  step : transfer k held.len input.len = ok (n, ready)
  write : anna.buffer.append_reserved_prefix ⟨held.val, held.property⟩ input n =
    ok (⟨buf.val, buf.property⟩, rest)

/-- A fill without naming the returned suffix. -/
def Fill (k : Std.Usize) (held input : Input) (n : Std.Usize) (ready : Bool)
    (buf : Input) : Prop :=
  ∃ rest, Transfer k held input n ready buf rest

variable {k n : Std.Usize} {held input buf rest : Input} {ready : Bool} {g : Layout}

private theorem prefix_iff (held input buf rest : Input) (n : Std.Usize)
    (inside : n.val ≤ input.val.length) :
    anna.buffer.append_reserved_prefix ⟨held.val, held.property⟩ input n =
      ok (⟨buf.val, buf.property⟩, rest) ↔
      buf.val = held.val ++ input.val.take n.val ∧ rest = input.drop n := by
  obtain ⟨⟨piece, tail⟩, cut, _, _, front, back⟩ :=
    spec_imp_exists (core.slice.Slice.split_at.spec input n inside)
  have kept := Growth.append_iff held piece buf
  rw [front] at kept
  have eq : tail = input.drop n := Subtype.ext back
  subst tail
  simp only [anna.buffer.append_reserved_prefix, cut, bind_tc_ok, ← kept, Growth.Appended]
  have pair (write : Result (alloc.vec.Vec Std.U8)) :
      (do let out ← write; ok (out, input.drop n)) = ok (⟨buf.val, buf.property⟩, rest) ↔
        write = ok ⟨buf.val, buf.property⟩ ∧ rest = input.drop n := by
    cases write <;> simp [eq_comm]
  exact pair (anna.buffer.append_reserved ⟨held.val, held.property⟩ piece)

theorem fill_exists (k : Std.Usize) (held input : Input) (le : held.val.length ≤ k.val) :
    ∃ n ready buf, Fill k held input n ready buf := by
  obtain ⟨n, ready, step, _, fits, inside, _, _⟩ :=
    transfer_exact k held.len input.len (by simpa using le)
  simp only [Slice.len_val, Slice.length] at fits inside
  let buf : Input := ⟨held.val ++ input.val.take n.val, by
    rw [List.length_append, List.length_take]; scalar_tac⟩
  exact ⟨n, ready, buf, input.drop n, step, (prefix_iff _ _ _ _ _ inside).mpr ⟨rfl, rfl⟩⟩

/-- info: 'Anna.Transfers.fill_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fill_exists

theorem Transfer.slices (call : Transfer k held input n ready buf rest)
    (le : held.val.length ≤ k.val) :
    buf.val = held.val ++ input.val.take n.val ∧ rest = input.drop n := by
  obtain ⟨_, _, run, _, _, inside, _, _⟩ :=
    transfer_exact k held.len input.len (by simpa using le)
  rw [call.step] at run
  cases run
  simp only [Slice.len_val, Slice.length] at inside
  exact (prefix_iff _ _ _ _ _ inside).mp call.write

/-- info: 'Anna.Transfers.Transfer.slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Transfer.slices

theorem Fill.kept (call : Fill k held input n ready buf) (le : held.val.length ≤ k.val) :
    buf.val = held.val ++ input.val.take n.val ∧ Transfer k held input n ready buf (input.drop n) := by
  obtain ⟨rest, move⟩ := call
  obtain ⟨kept, rfl⟩ := move.slices le
  exact ⟨kept, move⟩

/-- info: 'Anna.Transfers.Fill.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fill.kept

/-- Every offered byte is in exactly one part. An incomplete fill consumes
    the entire offer, even if the offer was empty. -/
theorem Transfer.exact (call : Transfer k held input n ready buf rest) (le : held.val.length ≤ k.val) :
    buf.val ++ rest.val = held.val ++ input.val ∧ buf.val.length ≤ k.val ∧
      (ready = true ↔ buf.val.length = k.val) ∧
      (ready = false → rest.val = [] ∧ buf.val.length < k.val) := by
  obtain ⟨_, _, run, value, fits, inside, full, short⟩ :=
    transfer_exact k held.len input.len (by simpa using le)
  rw [call.step] at run
  cases run
  simp only [Slice.len_val, Slice.length] at full short inside value fits
  obtain ⟨kept, rfl⟩ := call.slices le
  have len : buf.val.length = held.val.length + n.val := by
    rw [kept, List.length_append, List.length_take, min_eq_left inside]
  rw [len]
  refine ⟨?_, fits, full, fun h => ?_⟩
  · change buf.val ++ input.val.drop n.val = _
    rw [kept, List.append_assoc, List.take_append_drop]
  · have small := short.mp h
    have all : n.val = input.val.length := by omega
    change input.val.drop n.val = [] ∧ _
    rw [all, List.drop_length]
    exact ⟨rfl, small⟩

/-- info: 'Anna.Transfers.Transfer.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Transfer.exact

private theorem Transfer.pending (call : Transfer k held input n false buf rest)
    (le : held.val.length ≤ k.val) :
    buf.val = held.val ++ input.val ∧ buf.val.length < k.val := by
  obtain ⟨parts, _, _, short⟩ := call.exact le
  obtain ⟨nil, small⟩ := short rfl
  rw [nil, List.append_nil] at parts
  exact ⟨parts, small⟩

theorem Fill.parts (call : Fill k held input n ready buf) (le : held.val.length ≤ k.val) :
    buf.val ++ (input.drop n).val = held.val ++ input.val ∧
      (ready = true → buf.val.length = k.val) ∧
      (ready = false → buf.val = held.val ++ input.val ∧ buf.val.length < k.val) := by
  obtain ⟨_, move⟩ := call.kept le
  obtain ⟨parts, _, full, _⟩ := move.exact le
  refine ⟨parts, full.mp, ?_⟩
  rintro rfl
  exact move.pending le

/-- info: 'Anna.Transfers.Fill.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fill.parts

inductive Finding where
  | more (s : State) (buf : Input)
  | limit (n : Std.U64) (header : Bytes) (rest : Input)
  | frame (body rest : Input)

def observed : Finding → Option (Bytes × Mark Std.U64 × Bytes)
  | .more _ _ => none
  | .limit n header rest => some (header, .limit n, rest.val)
  | .frame body rest => some (body.val, .record, rest.val)

def Waiting (g : Layout) (buf : Input) : State → Prop
  | .NeedHeader => buf.val.length < g.header_bytes.val
  | .NeedPayload k => Permitted g buf.val ∧ k.val = size g buf.val ∧ buf.val.length < k.val
  | _ => False

def Sound (g : Layout) (valid : Valid g) (xs : Bytes) (d : Finding) : Prop :=
  First (code g valid) xs (observed d) ∧
    match d with
    | .more s buf => buf.val = xs ∧ Waiting g buf s
    | _ => True

/-- The transfer target includes the trailer. It can already be
    reached when an empty frame's header has just been assembled. -/
inductive Body (k : Std.Usize) (held x : Input) : Finding → Prop where
  | short {n : Std.Usize} {buf rest : Input} (fill : Transfer k held x n false buf rest) :
      Body k held x (.more (.NeedPayload k) buf)
  | done {n : Std.Usize} {buf rest : Input} (fill : Transfer k held x n true buf rest) :
      Body k held x (.frame buf rest)

theorem body_exists (k : Std.Usize) (held x : Input) (le : held.val.length ≤ k.val) :
    ∃ d, Body k held x d := by
  obtain ⟨_, ready, _, _, fill⟩ := fill_exists k held x le
  cases ready with
  | true => exact ⟨_, .done fill⟩
  | false => exact ⟨_, .short fill⟩

/-- info: 'Anna.Transfers.body_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_exists

theorem body_exact (valid : Valid g) (full : Permitted g held.val)
    (len : k.val = size g held.val) (le : held.val.length ≤ k.val)
    {d : Finding} (call : Body k held input d) : Sound g valid (held.val ++ input.val) d := by
  obtain ⟨_, _, run, hit⟩ := body_step g valid k held input full len le
  cases call with
  | @short n buf rest fill =>
    rw [fill.step] at run
    cases run
    obtain ⟨same, short⟩ := fill.pending le
    have pre : held.val <+: buf.val := by rw [same]; exact List.prefix_append _ _
    have eq := Wire.stable valid full.1 pre
    exact ⟨hit, same, ⟨full.1.trans pre.length_le, by rw [← eq]; exact full.2⟩,
      by rw [size, ← eq]; exact len, short⟩
  | done fill =>
    rw [fill.step] at run
    cases run
    refine ⟨?_, trivial⟩
    obtain ⟨kept, rfl⟩ := fill.slices le
    rw [observed, kept]
    exact hit

/-- info: 'Anna.Transfers.body_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms body_exact

/-- A direct frame stays unconsumed until verification. A direct oversized
    header advances immediately. Buffered headers were consumed by the fill. -/
def selected (g : Layout) (held x : Input) : Boundary → FrameStep × Input
  | .NeedHeader => (.BufferHeader, x)
  | .NeedBody k => (.BufferFrame k, x)
  | .TooLong n => (.TooLong n, if held.val = [] then x.drop g.header_bytes else x)
  | .Complete k =>
    if held.val = [] then
      (.Borrow ⟨x.val.take k.val, by rw [List.length_take]; scalar_tac⟩ (x.drop k), x)
    else (.BufferFrame k, x)

theorem header_step_exact (g : Layout) (valid : Valid g) (held x : Input) (b : Boundary)
    (read : g.boundary (if held.val = [] then x else held) = ok b) :
    g.header_step held x = ok (selected g held x b) := by
  by_cases direct : held.val = []
  · rw [if_pos direct] at read
    have classified := (classifies_iff g valid x b).mp read
    cases b with
    | NeedHeader | NeedBody =>
      simp [Layout.header_step, core.slice.Slice.is_empty, direct, read, selected]
    | TooLong n =>
      have room : g.header_bytes.val ≤ x.val.length := classified.1
      simp [Layout.header_step, core.slice.Slice.is_empty, direct, read, selected,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, room]
    | Complete k =>
      obtain ⟨⟨frame, rest⟩, step, _, _, front, back⟩ :=
        spec_imp_exists (core.slice.Slice.split_at.spec x k classified.2.2)
      simp [Layout.header_step, core.slice.Slice.is_empty, direct, read, selected, step]
      exact ⟨Subtype.ext front, Subtype.ext back⟩
  · rw [if_neg direct] at read
    cases b <;> simp [Layout.header_step, core.slice.Slice.is_empty, direct, read, selected]

/-- info: 'Anna.Transfers.header_step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms header_step_exact

/-- A full buffered header may itself be the entire frame. Both
    admissible decisions go through the same second transfer. -/
inductive Header (g : Layout) (held x : Input) : Finding → Prop where
  | short {n : Std.Usize} {h rest : Input}
      (fill : Transfer g.header_bytes held x n false h rest) :
      Header g held x (.more .NeedHeader h)
  | long {n : Std.Usize} {h rem rest : Input} {declared : Std.U64}
      (fill : Transfer g.header_bytes held x n true h rem)
      (read : g.header_step h rem = ok (.TooLong declared, rest)) :
      Header g held x (.limit declared h.val rest)
  | allowed {n k : Std.Usize} {h rem rest : Input} {d : Finding}
      (fill : Transfer g.header_bytes held x n true h rem)
      (read : g.header_step h rem = ok (.BufferFrame k, rest))
      (body : Body k h rest d) :
      Header g held x d

private theorem assembled {h : Input} (valid : Valid g) (complete : h.val.length = g.header_bytes.val)
    (x : Input) :
    (∃ n, g.header_step h x = ok (.TooLong n, x) ∧ Segment g h.val (.limit n)) ∨
      ∃ k, g.header_step h x = ok (.BufferFrame k, x) ∧ Permitted g h.val ∧
        k.val = size g h.val ∧ h.val.length ≤ k.val := by
  have has : h.val ≠ [] := by
    intro nil
    have pos := valid.header_positive
    rw [nil, List.length_nil] at complete
    omega
  obtain ⟨b, read, cl⟩ := boundary_exact g valid h
  have step := header_step_exact g valid h x b (by simpa only [if_neg has] using read)
  cases b with
  | NeedHeader => exact (complete.not_lt cl).elim
  | TooLong n =>
    exact .inl ⟨n, by simpa [selected, has] using step, complete, cl.2.1.symm, cl.2.2⟩
  | NeedBody k | Complete k =>
    obtain ⟨full, len, _⟩ := cl
    exact .inr ⟨k, by simpa [selected, has] using step, full, len,
      by rw [complete, len]; unfold size total; omega⟩

theorem header_exists (valid : Valid g) (held x : Input)
    (short : held.val.length < g.header_bytes.val) :
    ∃ d, Header g held x d := by
  obtain ⟨_, ready, h, rest, fill⟩ := fill_exists g.header_bytes held x short.le
  cases ready with
  | false => exact ⟨_, .short fill⟩
  | true =>
    have complete := (fill.exact short.le).2.2.1.mp rfl
    rcases assembled valid complete rest with ⟨_, read, _⟩ | ⟨k, read, _, _, le⟩
    · exact ⟨_, .long fill read⟩
    · obtain ⟨_, call⟩ := body_exists k h rest le
      exact ⟨_, .allowed fill read call⟩

/-- info: 'Anna.Transfers.header_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms header_exists

theorem header_exact (valid : Valid g) (short : held.val.length < g.header_bytes.val)
    {d : Finding} (call : Header g held input d) : Sound g valid (held.val ++ input.val) d := by
  cases call with
  | @short n h rest fill =>
    obtain ⟨same, small⟩ := fill.pending short.le
    obtain ⟨b, step, fact⟩ := first_exact g valid h
    have pending := (classifies_iff g valid h .NeedHeader).mpr small
    rw [pending] at step
    cases step
    rw [← same]
    exact ⟨fact, rfl, small⟩
  | @long n h rem rest declared fill read =>
    obtain ⟨eq, _, complete, _⟩ := fill.exact short.le
    rcases assembled valid (complete.mp rfl) rem with ⟨_, call, word⟩ | ⟨_, call, _⟩ <;>
      rw [read] at call <;> cases call
    exact ⟨.found word eq, trivial⟩
  | @allowed n k h rem rest d fill read body =>
    obtain ⟨eq, _, complete, _⟩ := fill.exact short.le
    rcases assembled valid (complete.mp rfl) rem with ⟨_, call, _⟩ | ⟨_, call, full, len, le⟩ <;>
      rw [read] at call <;> cases call
    rw [← eq]
    exact body_exact valid full len le body

/-- info: 'Anna.Transfers.header_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms header_exact

end Anna.Transfers
