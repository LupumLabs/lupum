import Desc.SourceCapacity

open Aeneas Aeneas.Std Result
open affectio vav_core
open MinervaExtract.ResultModel

namespace Desc.SourceDependent

open Source RunResult DependentResult

def cursorRule (request : Request) (initial : desc.State) : Rule request initial Cursor :=
  fun success _ => cursor success

/-- The continuation reads its bound cursor, whose support is part of the package. -/
def selected {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program)
    (packet : Sigma Cursor) : Request :=
  request checked.program.«then»
    (bodyValue inputs checked.program.body checked.scope.2.2 packet.2.index.val)

theorem selected_eq_next {source : owned.Source} (checked : Checked source)
    (inputs : Inputs checked.program) (packet : Sigma Cursor) :
    selected checked inputs packet = next checked inputs packet.1.outcome packet.1.claim.state := by
  simp only [selected, next, packet.2.terminal]

structure Input {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program)
    (frame : List Claim) (packet : Sigma Cursor) (after : desc.Store) : Type where
  owns : Owns after (packet.1.claim :: frame)
  room : StoreRunRoom after (selected checked inputs packet).program packet.1.claim.state

def Tail {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program)
    (frame : List Claim) : Computation (Sigma Cursor) → Type
  | .ok (.Ok packet, after) => Input checked inputs frame packet after
  | _ => Unit

def continueWith {source : owned.Source} {checked : Checked source} {inputs : Inputs checked.program}
    {frame : List Claim} (packet : Sigma Cursor) (after : desc.Store)
    (input : Input checked inputs frame packet after) : Computation (Sigma Cursor) :=
  interpret (input.owns.run_judgment _ _ (admitted_scoped (selected checked inputs packet).admitted) input.room)
    (cursorRule (selected checked inputs packet) packet.1.claim.state)

theorem continuation_erases {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {frame : List Claim} (packet : Sigma Cursor) (after : desc.Store)
    (input : Input checked inputs frame packet after) :
    restore (State.mapValue Sigma.fst (continueWith packet after input)) =
      desc.Store.run after (next checked inputs packet.1.outcome packet.1.claim.state).program
        packet.1.claim.handle (next checked inputs packet.1.outcome packet.1.claim.state).env := by
  rw [continueWith, interpret_erases, selected_eq_next]

def producer {source : owned.Source} {checked : Checked source} {inputs : Inputs checked.program}
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) : Computation (Sigma Cursor) :=
  interpret (ready.owns.run_judgment _ _ (admitted_scoped (first checked inputs).admitted) ready.firstRoom)
    (cursorRule (first checked inputs) origin.state)

/-- The actual return discharges the tail's authority and capacity obligations. -/
def provider {source : owned.Source} {checked : Checked source} {inputs : Inputs checked.program}
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) : Tail checked inputs frame (producer ready) :=
  match hr : producer ready with
  | .ok (.Ok packet, after) => by
    have post := interpret_post
      (ready.owns.run_judgment _ _ (admitted_scoped (first checked inputs).admitted) ready.firstRoom)
      (cursorRule (first checked inputs) origin.state) hr
    have erased := interpret_erases
      (ready.owns.run_judgment _ _ (admitted_scoped (first checked inputs).admitted) ready.firstRoom)
      (cursorRule (first checked inputs) origin.state)
    change restore (State.mapValue Sigma.fst (producer ready)) = _ at erased
    rw [hr] at erased
    refine ⟨(post.returned_owns packet.1.returned).1, ?_⟩
    rw [selected_eq_next]
    exact ready.nextRoom packet.1.outcome packet.1.raw.2 after packet.1.returned erased.symm post packet.1.tag
  | .ok (.Err _, _) => ()
  | .fail _ => ()
  | .div => ()

def execute {source : owned.Source} {checked : Checked source} {inputs : Inputs checked.program}
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) : Computation (Sigma Cursor) :=
  State.extendTail (T := Tail checked inputs frame) (B := fun _ _ => Sigma Cursor)
    continueWith (producer ready) (provider ready)

theorem stopped_tail {source : owned.Source} (checked : Checked source) (inputs : Inputs checked.program)
    (frame : List Claim) (stop : Stop) (after : desc.Store) :
    State.extendTail (T := Tail checked inputs frame) (B := fun _ _ => Sigma Cursor)
      continueWith (ok (.Err stop, after)) () = ok (.Err stop, after) := rfl

/-- Both checked source invocations erase to their actual generated store calls. -/
theorem execute_erases {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) :
    restore (State.mapValue Sigma.fst (execute ready)) = run checked inputs before origin.handle := by
  exact interpret_extend_erases
    (ready.owns.run_judgment _ _ (admitted_scoped (first checked inputs).admitted) ready.firstRoom)
    (cursorRule (first checked inputs) origin.state)
    (T := Tail checked inputs frame) (B := fun _ _ => Sigma Cursor)
    continueWith (fun _ _ => Sigma.fst) (next checked inputs) continuation_erases (provider ready)

theorem execute_return {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) (packet : Sigma Cursor)
    (returned : execute ready = ok (.Ok packet, after)) :
    Owns after (packet.1.claim :: frame) ∧
    resourceId packet.1.claim.handle = resourceId origin.handle ∧
    packet.2.index.val = packet.1.claim.state.prefix.val.length ∧
    ∃ events, after.trace.val = before.trace.val ++ events ∧
      packet.1.claim.state.prefix.val = origin.state.prefix.val ++ writeBits events ∧
      SequencePath (first checked inputs).program (first checked inputs).env origin.state
        (next checked inputs) packet.1.outcome events := by
  have erased := execute_erases ready
  rw [returned] at erased
  obtain ⟨events, ownership, _, trace, path⟩ := (source_sequence ready).accepted erased.symm
  have owns : Owns after (packet.1.claim :: frame) ∧
      resourceId packet.1.claim.handle = resourceId origin.handle := by
    simpa [RunOwns, Success.raw, packet.1.resource] using ownership
  exact ⟨owns.1, owns.2, packet.2.terminal, events, trace,
    (path.returned_replay packet.1.resource).prefix_eq, path⟩

/-- Bounded admitted execution returns a classified outcome and preserves the frame. -/
theorem execute_total {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) :
    ∃ result after events, execute ready = ok (result, after) ∧ Owns after frame ∧
      after.trace.val = before.trace.val ++ events := by
  obtain ⟨result, after, events, raw, owns, trace⟩ :=
    (source_sequence ready).observation ready.owns.tail
  have erased := execute_erases ready
  rw [raw] at erased
  cases hr : execute ready with
  | fail _ => rw [hr] at erased; cases erased
  | div => rw [hr] at erased; cases erased
  | ok pair =>
    rcases pair with ⟨classified, actual⟩
    have same : actual = after := by
      rw [hr] at erased
      cases classified with
      | Ok _ => exact congrArg Prod.snd (Result.ok.inj erased)
      | Err stop =>
        cases stop <;> exact congrArg Prod.snd (Result.ok.inj erased)
    subst actual
    exact ⟨classified, after, events, rfl, owns, trace⟩

theorem execute_protocol_stop {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (returned : execute ready = ok (.Err (.protocol outcome renewed tag), after)) :
    ∃ events, RunOwns after origin.handle outcome renewed frame ∧ OutcomeShape outcome ∧
      after.trace.val = before.trace.val ++ events ∧
      SequencePath (first checked inputs).program (first checked inputs).env origin.state
        (next checked inputs) outcome events := by
  have erased := execute_erases ready
  rw [returned] at erased
  exact (source_sequence ready).accepted erased.symm

/-- A protocol refusal returns the current owner, including writes before the refusal. -/
theorem execute_refusal {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (tag : outcome.tag = .Refusal)
    (returned : execute ready = ok (.Err (.protocol outcome renewed (Or.inl tag)), after)) :
    ∃ claim events, outcome.resource = some claim.state ∧ renewed = some claim.handle ∧
      Owns after (claim :: frame) ∧ resourceId claim.handle = resourceId origin.handle ∧
      after.trace.val = before.trace.val ++ events ∧
      claim.state.prefix.val = origin.state.prefix.val ++ writeBits events := by
  obtain ⟨events, owns, shape, trace, path⟩ := execute_protocol_stop ready outcome renewed (Or.inl tag) returned
  cases hr : outcome.resource with
  | none => simp [OutcomeShape, tag, hr] at shape
  | some state =>
    cases hh : renewed with
    | none => simp [RunOwns, hr, hh] at owns
    | some handle =>
      have owner : Owns after ({ handle, state } :: frame) ∧ resourceId handle = resourceId origin.handle := by
        simpa [RunOwns, hr, hh] using owns
      exact ⟨⟨handle, state⟩, events, rfl, rfl, owner.1, owner.2, trace, (path.returned_replay hr).prefix_eq⟩

/-- A fault preserves the complete trace and frame but returns no active owner. -/
theorem execute_fault {source : owned.Source} {checked : Checked source}
    {inputs : Inputs checked.program} {before after : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked inputs before origin frame) (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (tag : outcome.tag = .Fault)
    (returned : execute ready = ok (.Err (.protocol outcome renewed (Or.inr tag)), after)) :
    outcome.resource = none ∧ renewed = none ∧ Owns after frame ∧
      ∃ events, after.trace.val = before.trace.val ++ events ∧
        SequencePath (first checked inputs).program (first checked inputs).env origin.state
          (next checked inputs) outcome events := by
  obtain ⟨events, owns, shape, trace, path⟩ := execute_protocol_stop ready outcome renewed (Or.inr tag) returned
  have resource : outcome.resource = none := by simpa [OutcomeShape, tag] using shape
  cases hh : renewed with
  | none => exact ⟨resource, rfl, by simpa [RunOwns, resource, hh] using owns, events, trace, path⟩
  | some _ => simp [RunOwns, resource, hh] at owns

end Desc.SourceDependent

/-- info: 'Desc.SourceDependent.cursorRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.cursorRule

/-- info: 'Desc.SourceDependent.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.selected

/-- info: 'Desc.SourceDependent.selected_eq_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.selected_eq_next

/-- info: 'Desc.SourceDependent.Input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.Input

/-- info: 'Desc.SourceDependent.Tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.Tail

/-- info: 'Desc.SourceDependent.continueWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.continueWith

/-- info: 'Desc.SourceDependent.continuation_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.continuation_erases

/-- info: 'Desc.SourceDependent.producer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.producer

/-- info: 'Desc.SourceDependent.provider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.provider

/-- info: 'Desc.SourceDependent.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute

/-- info: 'Desc.SourceDependent.stopped_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.stopped_tail

/-- info: 'Desc.SourceDependent.execute_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_erases

/-- info: 'Desc.SourceDependent.execute_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_return

/-- info: 'Desc.SourceDependent.execute_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_total

/-- info: 'Desc.SourceDependent.execute_protocol_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_protocol_stop

/-- info: 'Desc.SourceDependent.execute_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_refusal

/-- info: 'Desc.SourceDependent.execute_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.SourceDependent.execute_fault
