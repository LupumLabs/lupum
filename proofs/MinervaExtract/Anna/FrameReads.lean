import Anna.Transfers

/-! An offered slice either continues a buffered read or goes straight
    to the extracted boundary test. A returned frame always consumes
    a positive number of bytes from this slice. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.geometry anna.control Anna.Geometry Anna.Frames Anna.FrameStream Anna.Chunks
open Anna.Transfers

namespace Anna.FrameReads

def empty : Input := ⟨[], Nat.zero_le _⟩

def Live (g : Layout) (s : State) (buf : Input) : Prop :=
  s = .Ended ∨ Waiting g buf s

def pending (s : State) (buf : Input) : Bytes :=
  match s with
  | .Ended => []
  | _ => buf.val

def direct (g : Layout) (x : Input) : Boundary → Finding
  | .NeedHeader => .more .NeedHeader x
  | .NeedBody k => .more (.NeedPayload k) x
  | .TooLong n => .limit n (x.val.take g.header_bytes.val) (x.drop g.header_bytes)
  | .Complete k => .frame ⟨x.val.take k.val, by rw [List.length_take]; scalar_tac⟩ (x.drop k)

/-- Follow the returned action with the same fill as the frame reader. -/
def Forward (g : Layout) (held x : Input) (d : Finding) : FrameStep × Input → Prop
  | (.BufferHeader, input) =>
    ∃ n ready buf, Fill g.header_bytes held input n ready buf ∧ d = .more .NeedHeader buf
  | (.BufferFrame k, input) => Body k held input d
  | (.TooLong n, rest) => d = .limit n (x.val.take g.header_bytes.val) rest
  | (.Borrow frame rest, _) => d = .frame frame rest

def Direct (g : Layout) (held x : Input) (d : Finding) : Prop :=
  ∃ step, g.header_step held x = ok step ∧ Forward g held x d step

private theorem short_fill {k n : Std.Usize} {x buf rest : Input} {ready : Bool}
    (short : x.val.length < k.val) (move : Transfer k empty x n ready buf rest) :
    ready = false ∧ buf = x := by
  obtain ⟨parts, _, full, pending⟩ := move.exact (Nat.zero_le _)
  change buf.val ++ rest.val = x.val at parts
  cases ready with
  | false =>
    rw [(pending rfl).1, List.append_nil] at parts
    exact ⟨rfl, Subtype.ext parts⟩
  | true =>
    have len := congrArg List.length parts
    rw [List.length_append, full.mp rfl] at len
    omega

/-- With no buffered prefix the physical step determines the entire finding,
    including the borrowed frame or the suffix after an oversized header. -/
theorem direct_exact {g : Layout} {held : Input} (valid : Valid g) (nil : held.val = []) (x : Input) :
    ∃ b, g.boundary x = ok b ∧ ∀ d, Direct g held x d ↔ d = direct g x b := by
  have zero : held = empty := Subtype.ext nil
  subst held
  obtain ⟨b, read, cl⟩ := boundary_exact g valid x
  have step := header_step_exact g valid empty x b (by rw [if_pos nil]; exact read)
  refine ⟨b, read, fun d => ?_⟩
  have eq : Direct g empty x d ↔ Forward g empty x d (selected g empty x b) := by
    constructor
    · rintro ⟨_, run, follow⟩
      rw [step] at run
      cases run
      exact follow
    · exact fun follow => ⟨_, step, follow⟩
  rw [eq]
  cases b with
  | NeedHeader =>
    simp only [selected, Forward, direct]
    constructor
    · rintro ⟨_, _, _, ⟨_, move⟩, rfl⟩
      rw [(short_fill cl move).2]
    · rintro rfl
      obtain ⟨_, _, _, rest, move⟩ := fill_exists g.header_bytes empty x (Nat.zero_le _)
      exact ⟨_, _, _, ⟨rest, move⟩, by rw [(short_fill cl move).2]⟩
  | NeedBody k =>
    have short : x.val.length < k.val := cl.2.2
    change Body k empty x d ↔ d = .more (.NeedPayload k) x
    constructor
    · intro call
      cases call with
      | short move => rw [(short_fill short move).2]
      | done move => cases (short_fill short move).1
    · rintro rfl
      obtain ⟨_, _, _, _, move⟩ := fill_exists k empty x (Nat.zero_le _)
      obtain ⟨rfl, rfl⟩ := short_fill short move
      exact .short move
  | TooLong | Complete => simp [selected, Forward, direct, empty]

/-- info: 'Anna.FrameReads.direct_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms direct_exact

/-- After releasing an old borrow the driver can use the direct
    path again. An empty offer never triggers a header read. -/
inductive Offer (g : Layout) (held x : Input) : Finding → Prop where
  | none (nil : x.val = []) : Offer g held x (.more .NeedHeader held)
  | direct {d : Finding} (nil : held.val = []) (present : x.val ≠ [])
      (read : Direct g held x d) : Offer g held x d
  | copy {d : Finding} (kept : held.val ≠ []) (present : x.val ≠ [])
      (read : Header g held x d) : Offer g held x d

inductive Read (g : Layout) (s : State) (buf x : Input) : Finding → Prop where
  | header {clear : Bool} {d : Finding}
      (run : s.resume x.len = ok (.Header clear, .NeedHeader))
      (read : Offer g (if clear then empty else buf) x d) : Read g s buf x d
  | body {k : Std.Usize} {d : Finding}
      (run : s.resume x.len = ok (.Payload k, .NeedPayload k))
      (read : Body k buf x d) : Read g s buf x d

variable {g : Layout} {held buf x : Input} {s : State} {d : Finding}

private theorem offer_exists (valid : Valid g) (held x : Input)
    (short : held.val.length < g.header_bytes.val) : ∃ d, Offer g held x d := by
  by_cases nil : x.val = []
  · exact ⟨_, .none nil⟩
  by_cases direct : held.val = []
  · obtain ⟨_, _, eq⟩ := direct_exact valid direct x
    exact ⟨_, .direct direct nil ((eq _).mpr rfl)⟩
  obtain ⟨_, call⟩ := header_exists valid held x short
  exact ⟨_, .copy direct nil call⟩

private theorem incomplete_header (valid : Valid g) (buf : Input)
    (short : buf.val.length < g.header_bytes.val) : First (code g valid) buf.val none := by
  obtain ⟨_, step, hit⟩ := first_exact g valid buf
  rw [(classifies_iff g valid buf .NeedHeader).mpr short] at step
  cases step
  exact hit

private theorem offer_exact (valid : Valid g) (short : held.val.length < g.header_bytes.val)
    (call : Offer g held x d) : Sound g valid (held.val ++ x.val) d := by
  cases call with
  | none nil =>
    rw [nil, List.append_nil]
    exact ⟨incomplete_header valid held short, rfl, short⟩
  | copy _ _ read => exact Transfers.header_exact valid short read
  | @direct d nil _ step =>
    obtain ⟨b, read, eq⟩ := direct_exact valid nil x
    rw [(eq d).mp step, nil, List.nil_append]
    obtain ⟨_, run, hit⟩ := first_exact g valid x
    rw [read] at run
    cases run
    have exact_ := (classifies_iff g valid x b).mp read
    cases b with
    | NeedHeader | NeedBody => exact ⟨hit, rfl, exact_⟩
    | TooLong | Complete => exact ⟨hit, trivial⟩

theorem read_exists (valid : Valid g) (live : Live g s buf) (x : Input) :
    ∃ d, Read g s buf x d := by
  cases s with
  | Ended =>
    obtain ⟨_, look⟩ := offer_exists valid empty x valid.header_positive
    exact ⟨_, .header (clear := true) rfl look⟩
  | NeedHeader =>
    obtain ⟨_, look⟩ := offer_exists valid buf x (live.resolve_left (by simp))
    exact ⟨_, .header (clear := false) rfl look⟩
  | NeedPayload k =>
    have waited := live.resolve_left (by simp)
    obtain ⟨_, look⟩ := body_exists k buf x waited.2.2.le
    exact ⟨_, .body rfl look⟩
  | TooLong | Corrupt => simp [Live, Waiting] at live

/-- info: 'Anna.FrameReads.read_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_exists

theorem read_exact (valid : Valid g) (live : Live g s buf) (call : Read g s buf x d) :
    Sound g valid (pending s buf ++ x.val) d := by
  cases call with
  | header run read =>
    rw [Control.resume_exact] at run
    cases s <;> cases run
    · exact offer_exact valid (live.resolve_left (by simp)) read
    · exact offer_exact (held := empty) valid valid.header_positive read
  | body run read =>
    rw [Control.resume_exact] at run
    cases s <;> cases run
    obtain ⟨full, len, short⟩ := live.resolve_left (by simp)
    exact body_exact valid full len short.le read

/-- info: 'Anna.FrameReads.read_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_exact

private theorem pending_short (valid : Valid g) (live : Live g s buf) :
    First (code g valid) (pending s buf) none := by
  cases s with
  | Ended => exact incomplete_header valid empty valid.header_positive
  | NeedHeader => exact incomplete_header valid buf (live.resolve_left (by simp))
  | NeedPayload k =>
    obtain ⟨_, run, hit⟩ := first_exact g valid buf
    rw [(classifies_iff g valid buf (.NeedBody k)).mpr (live.resolve_left (by simp))] at run
    cases run
    exact hit
  | TooLong | Corrupt => simp [Live, Waiting] at live

/-- There was no complete record in the pending buffer. A new
    delivery strictly reduces the offered input, even at a split. -/
theorem progress (valid : Valid g) (live : Live g s buf) {frame rest : Input}
    (call : Read g s buf x (.frame frame rest)) : rest.val.length < x.val.length := by
  have before := pending_short valid live
  have hit := (read_exact valid live call).1
  cases before with
  | need no =>
    cases hit with
    | found word eq =>
      have size := congrArg List.length eq
      simp only [List.length_append] at size
      by_contra! long
      apply no _ _ word
      have pre : frame.val <+: pending s buf ++ x.val := ⟨rest.val, eq⟩
      have left := List.prefix_iff_eq_take.mp pre
      rw [List.take_append_of_le_length (by omega : frame.val.length ≤ (pending s buf).length)] at left
      exact List.prefix_iff_eq_take.mpr left

/-- info: 'Anna.FrameReads.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms progress

end Anna.FrameReads
