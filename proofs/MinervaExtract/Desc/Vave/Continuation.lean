import Desc.Vave.RecordSubstitution
import Vav.OwnedContinuation

/-! The prepared dispatcher retains the actual producer beside every tail outcome. -/

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.Continuation

open Vav.Indexed

def prepare (source : owned.continuation.Captured) (bit : Bool) : vave.continuation.Prepared :=
  ⟨source, Source.primitive source.program.first bit,
    Source.primitive source.program.«then» false, Source.primitive source.program.«then» true⟩

theorem prepare_eq (source : owned.continuation.Captured) (bit : Bool)
    (first : first_captured_record source = ok (source.program.first, bit)) :
    vave.continuation.Prepared.new source = ok (prepare source bit) := by
  change owned.continuation.Captured.first source = _ at first
  simp [vave.continuation.Prepared.new, vav.owned.continuation.Captured.first,
    vav.owned.continuation.Captured.program, vav.owned.continuation.Program.then,
    owned.continuation.Captured.impl.program, owned.continuation.Program.impl.then,
    first, primitive_eq, prepare, uncurry]

structure Checked (source : owned.continuation.Captured) where
  record : Record.Checked source.program.template source.program.consumer
  values : Env record.declaration.«parameters».val
  agree : Vav.Evaluation.Captures values (alloc.vec.Vec.deref source.captures)
  captured : capture_owned_record source.program source.captures = ok (.Ok source)
  scope : Vav.Owned.PureScoped source.program.template.assignment.«parameters».val source.program.argument

theorem Checked.count {source : owned.continuation.Captured} (checked : Checked source) :
    source.captures.val.length = source.program.template.assignment.«parameters».val :=
  ((Vav.OwnedContinuation.capture_iff _ _ _).mp checked.captured).1

def Checked.binding {source : owned.continuation.Captured} (checked : Checked source)
    (endpoint : vave.Endpoint) :
    Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures) :=
  checked.record.bind endpoint checked.values _ checked.agree

theorem binding_eq (source : owned.continuation.Captured) (endpoint : vave.Endpoint)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures)) :
    vav.owned.continuation.Captured.bind source endpoint (cursorReadout endpoint) = ok binding.record := by
  exact Vav.OwnedContinuation.bind_of_return source endpoint (cursorReadout endpoint) count
    binding.record ((Record.bind_eq _ _ _).symm.trans binding.bound)

theorem selection_eq (source : owned.continuation.Captured) (endpoint : vave.Endpoint)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures)) :
    vav.owned.continuation.Captured.select source endpoint (cursorReadout endpoint) = ok binding.bit :=
  Vav.OwnedContinuation.select_of_binding source endpoint (cursorReadout endpoint)
    binding.record binding.bit (binding_eq source endpoint count binding) binding.selected

theorem retained_record (source : owned.continuation.Captured) (endpoint : vave.Endpoint)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures))
    (tail : core.result.Result vave.Invocation desc.Refusal) :
    vave.continuation.Execution.retained ⟨source, .Continued endpoint tail⟩ =
      ok (some ⟨source, endpoint⟩) ∧
    vave.continuation.Retained.record ⟨source, endpoint⟩ = ok binding.record := by
  constructor
  · rfl
  · simp only [vave.continuation.Retained.record, cursor_readout, bind_tc_ok]
    exact binding_eq source endpoint count binding

theorem run_continued (source : owned.continuation.Captured) (bit : Bool)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (endpoint : vave.Endpoint)
    (binding : Record.Binding source.program.template source.program.consumer endpoint
      (alloc.vec.Vec.deref source.captures))
    (before middle after : desc.Store) (owner : desc.Handle)
    (tail : core.result.Result vave.Invocation desc.Refusal)
    (firstCall : vave.invoke before (Source.primitive source.program.first bit) owner =
      ok (.Ok (.Returned endpoint), middle))
    (tailCall : vave.invoke middle (Source.primitive source.program.«then» binding.bit) endpoint.owner =
      ok (tail, after)) :
    vave.continuation.Prepared.run (prepare source bit) before owner =
      ok (⟨source, .Continued endpoint tail⟩, after) := by
  simp only [vave.continuation.Prepared.run, vave.continuation.Prepared.run_state,
    prepare, firstCall, bind_tc_ok, uncurry, cursor_readout,
    selection_eq source endpoint count binding, vave.Endpoint.impl.owner]
  cases selected : binding.bit <;> simp_all [uncurry]

structure Ready {source : owned.continuation.Captured} (checked : Checked source) (bit : Bool)
    (before : desc.Store) (origin : Claim) (frame : List Claim) : Prop where
  first : first_captured_record source = ok (source.program.first, bit)
  owns : Owns before (origin :: frame)
  firstRoom : StoreRunRoom before (Source.request source.program.first bit).program origin.state
  nextRoom : ∀ (endpoint : vave.Endpoint) (middle : desc.Store),
    desc.Store.run before (Source.request source.program.first bit).program origin.handle (Slice.new Bool) =
      ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), middle) →
    RunPost (Source.request source.program.first bit).program (Slice.new Bool) origin frame before middle
      (endpointOutcome endpoint .Ok) (some endpoint.owner) →
    StoreRunRoom middle (Source.request source.program.«then» (checked.binding endpoint).bit).program
      endpoint.state

inductive Derivation {source : owned.continuation.Captured} (checked : Checked source) (bit : Bool)
    (before : desc.Store) (origin : Claim) (frame : List Claim) :
    vave.continuation.Execution → desc.Store → Prop
  | notStarted (reason : desc.Refusal)
      (call : desc.Store.run before (Source.request source.program.first bit).program origin.handle
        (Slice.new Bool) = ok (.Err reason, before)) :
      Derivation checked bit before origin frame ⟨source, .NotStarted reason origin.handle⟩ before
  | refused (endpoint : vave.Endpoint) (after : desc.Store)
      (call : desc.Store.run before (Source.request source.program.first bit).program origin.handle
        (Slice.new Bool) = ok (.Ok (endpointOutcome endpoint .Refusal, some endpoint.owner), after))
      (post : RunPost (Source.request source.program.first bit).program (Slice.new Bool) origin frame
        before after (endpointOutcome endpoint .Refusal) (some endpoint.owner)) :
      Derivation checked bit before origin frame ⟨source, .Refused endpoint⟩ after
  | faulted (observation : vave.Observation) (after : desc.Store)
      (call : desc.Store.run before (Source.request source.program.first bit).program origin.handle
        (Slice.new Bool) = ok (.Ok (faultOutcome observation, none), after))
      (post : RunPost (Source.request source.program.first bit).program (Slice.new Bool) origin frame
        before after (faultOutcome observation) none) :
      Derivation checked bit before origin frame ⟨source, .Faulted observation⟩ after
  | continued (endpoint : vave.Endpoint) (middle : desc.Store)
      (tail : core.result.Result vave.Invocation desc.Refusal) (after : desc.Store)
      (firstCall : desc.Store.run before (Source.request source.program.first bit).program origin.handle
        (Slice.new Bool) = ok (.Ok (endpointOutcome endpoint .Ok, some endpoint.owner), middle))
      (firstPost : RunPost (Source.request source.program.first bit).program (Slice.new Bool) origin frame
        before middle (endpointOutcome endpoint .Ok) (some endpoint.owner))
      (tailCall : desc.Store.run middle
        (Source.request source.program.«then» (checked.binding endpoint).bit).program endpoint.owner
        (Slice.new Bool) = ok (invocationResultRaw tail, after))
      (tailPost : RunJudgment
        (Source.request source.program.«then» (checked.binding endpoint).bit).program (Slice.new Bool)
        (claim endpoint) frame middle (ok (invocationResultRaw tail, after))) :
      Derivation checked bit before origin frame ⟨source, .Continued endpoint tail⟩ after

theorem run_spec {source : owned.continuation.Captured} (checked : Checked source) (bit : Bool)
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) :
    ∃ execution after, vave.continuation.Prepared.run (prepare source bit) before origin.handle =
      ok (execution, after) ∧ Derivation checked bit before origin frame execution after := by
  obtain ⟨result, middle, call, raw, post⟩ := invoke_spec
    (ready.owns.run_judgment _ (Slice.new Bool)
      (admitted_scoped (Source.request source.program.first bit).admitted) ready.firstRoom)
  change vave.invoke before (Source.primitive source.program.first bit) origin.handle = _ at call
  cases result with
  | Err reason =>
    have same : middle = before := post
    subst middle
    exact ⟨_, before, by simp [vave.continuation.Prepared.run, vave.continuation.Prepared.run_state,
      prepare, call, uncurry], .notStarted reason raw⟩
  | Ok result =>
    cases result with
    | Refused endpoint =>
      exact ⟨_, middle, by simp [vave.continuation.Prepared.run, vave.continuation.Prepared.run_state,
        prepare, call, uncurry], .refused endpoint middle raw post⟩
    | Faulted observation =>
      exact ⟨_, middle, by simp [vave.continuation.Prepared.run, vave.continuation.Prepared.run_state,
        prepare, call, uncurry], .faulted observation middle raw post⟩
    | Returned endpoint =>
      change RunPost _ _ _ _ _ _ (endpointOutcome endpoint .Ok) (some endpoint.owner) at post
      have owns := (post.returned_owns (returned endpoint .Ok)).1
      obtain ⟨tail, after, tailCall, tailRaw, tailPost⟩ := invoke_spec
        (owns.run_judgment _ (Slice.new Bool)
          (admitted_scoped (Source.request source.program.«then» (checked.binding endpoint).bit).admitted)
          (ready.nextRoom endpoint middle raw post))
      exact ⟨_, after, run_continued source bit checked.count endpoint (checked.binding endpoint)
        before middle after origin.handle tail call tailCall,
        .continued endpoint middle tail after raw post tailRaw tailPost⟩

theorem prepare_run {source : owned.continuation.Captured} (checked : Checked source) (bit : Bool)
    {before : desc.Store} {origin : Claim} {frame : List Claim}
    (ready : Ready checked bit before origin frame) :
    ∃ prepared execution after,
      vave.continuation.Prepared.new source = ok prepared ∧
      vave.continuation.Prepared.run prepared before origin.handle = ok (execution, after) ∧
      Derivation checked bit before origin frame execution after := by
  obtain ⟨execution, after, call, derivation⟩ := run_spec checked bit ready
  exact ⟨_, execution, after, prepare_eq source bit ready.first, call, derivation⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.prepare

/-- info: 'Desc.Vave.Continuation.prepare_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.prepare_eq

/-- info: 'Desc.Vave.Continuation.Checked.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.count

/-- info: 'Desc.Vave.Continuation.Checked.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.Checked.binding

/-- info: 'Desc.Vave.Continuation.binding_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.binding_eq

/-- info: 'Desc.Vave.Continuation.selection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.selection_eq

/-- info: 'Desc.Vave.Continuation.retained_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.retained_record

/-- info: 'Desc.Vave.Continuation.run_continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_continued

/-- info: 'Desc.Vave.Continuation.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.run_spec

/-- info: 'Desc.Vave.Continuation.prepare_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.prepare_run
