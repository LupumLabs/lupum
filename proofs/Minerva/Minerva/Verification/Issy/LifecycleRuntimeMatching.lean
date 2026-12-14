import Minerva.Transition.Matching
import Minerva.Verification.Issy.LifecycleRuntimePath
import Minerva.Verification.Issy.LifecycleInterpretation

/-! Completed generated body calls match independently specified lifecycle rules.
The final returning call retains its exact restoration function. Failure and
divergence supply no returned edge or owner; native effects and progress remain
outside this generated-model interface. -/

namespace Minerva.Verification.Issy.LifecycleRuntimeMatching

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Transition MinervaOrder.Spine
open LifecycleRuntimePath

abbrev Endpoint (S X : Type) := ControlFlow (Input S X) (Output S X)

/-- Cursor admission is separate from reservation matching, which may normally refuse. -/
def Admitted {S X : Type} (replacements : Slice U32) (input : Input S X) : Prop :=
  (cursor input).val ≤ replacements.val.length

/-- Independent normal-return rules retain the actual reservation and whole callback.
The provider's overwritten intermediate resource is only a legality witness. -/
inductive NormalBody {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) : Input S X → Endpoint S X → Prop where
  | retry {back : U32 → U32} {owner : U32} {state : S} {resource changed : U32}
      {capability remaining : X} {queued : Option protocol.Event} {next next' : Usize}
      (inside : next.val < replacements.val.length)
      (attempted : operation.try_release capability resource = .ok (.Retryable remaining, changed))
      (increment : (next + 1#usize : Result Usize) = .ok next')
      (advance : next'.val = next.val + 1) :
      NormalBody operation replacements
        (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
        (.cont (back, owner, state, replacements.val[next.val], remaining, (),
          ⟨.Retiring owner, queued, ()⟩, next'))
  | released {back : U32 → U32} {owner : U32} {state : S} {resource changed : U32}
      {capability : X} {queued : Option protocol.Event} {next : Usize}
      (attempted : operation.try_release capability resource = .ok (.Released, changed)) :
      NormalBody operation replacements
        (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
        (.done (.Released state,
          ⟨match U32.checked_add owner 1#u32 with | none => .Exhausted | some successor => .Free successor,
            queued, ()⟩, fun _ => back changed))
  | exhaustedRetry {back : U32 → U32} {owner : U32} {state : S} {resource changed : U32}
      {capability remaining : X} {queued : Option protocol.Event} {next : Usize}
      (attempted : operation.try_release capability resource = .ok (.Retryable remaining, changed))
      (exhausted : next = Slice.len replacements) :
      NormalBody operation replacements
        (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
        (.done (.Retryable ⟨owner, state, ⟨changed, remaining⟩, ()⟩,
          ⟨.Retiring owner, queued, ()⟩, fun final => back (match final with
            | .Retryable pending => pending.release.resource | _ => resource)))
  | uncertain {back : U32 → U32} {owner : U32} {state : S} {resource changed : U32}
      {capability remaining : X} {queued : Option protocol.Event} {next : Usize}
      (attempted : operation.try_release capability resource = .ok (.Uncertain remaining, changed)) :
      NormalBody operation replacements
        (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
        (.done (.Uncertain ⟨owner, state, ⟨changed, remaining⟩, ()⟩,
          ⟨.Retiring owner, queued, ()⟩, fun final => back (match final with
            | .Uncertain pending => pending.release.resource | _ => resource)))
  | mismatch {back : U32 → U32} {owner : U32} {state : S} {resource : U32}
      {capability : X} {slot : protocol.Slot} {queued : Option protocol.Event} {next : Usize}
      (different : slot ≠ .Retiring owner) :
      NormalBody operation replacements
        (back, owner, state, resource, capability, (), ⟨slot, queued, ()⟩, next)
        (.done (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩,
          ⟨slot, queued, ()⟩, fun final => back (match final with
            | .ReservationMismatch pending => pending.release.resource | _ => resource)))

attribute [local irreducible]
  runtime.RetiringIdSBorrowed.try_finish_resource
  runtime.Retiring0SBorrowed.resource_mut

/-- Each independent rule is realized by the exact generated body, including every callback argument. -/
theorem NormalBody.generated {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X} {after : Endpoint S X}
    (normal : NormalBody operation replacements input after) :
    body operation replacements input = .ok after := by
  cases normal with
  | @retry back owner state resource changed capability remaining queued next next'
      inside attempted increment advance =>
    exact (continue_iff operation replacements back owner state resource capability queued next
      (by omega) _).mpr ⟨remaining, changed, next', inside, attempted, increment, advance, rfl⟩
  | @released back owner state resource changed capability queued next attempted =>
    simp [body, scheduled_retry.finish_scheduled_loop.body,
      LifecycleRuntime.released operation owner state resource changed capability queued attempted]
    rfl
  | @exhaustedRetry back owner state resource changed capability remaining queued next attempted exhausted =>
    simp [body, scheduled_retry.finish_scheduled_loop.body, exhausted,
      LifecycleRuntime.retry operation owner state resource changed capability remaining queued attempted]
    funext final
    cases final <;> rfl
  | @uncertain back owner state resource changed capability remaining queued next attempted =>
    simp [body, scheduled_retry.finish_scheduled_loop.body,
      LifecycleRuntime.uncertain operation owner state resource changed capability remaining queued attempted]
    funext final
    cases final <;> rfl
  | @mismatch back owner state resource capability slot queued next different =>
    exact mismatch_stop operation replacements back owner state resource capability slot queued next different

/-- Cursor admission makes the independent rules complete for actual normal body outcomes. -/
theorem normalBody_iff {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (input : Input S X) (after : Endpoint S X)
    (admitted : Admitted replacements input) :
    NormalBody operation replacements input after ↔ body operation replacements input = .ok after := by
  constructor
  · exact NormalBody.generated
  · intro returned
    rcases input with ⟨back, owner, state, resource, capability, ⟨⟩, ⟨slot, queued, ⟨⟩⟩, next⟩
    change next.val ≤ replacements.val.length at admitted
    by_cases matched : slot = .Retiring owner
    · subst slot
      cases attempted : operation.try_release capability resource with
      | fail error =>
        simp [body, scheduled_retry.finish_scheduled_loop.body,
          LifecycleRuntime.backend_failure operation owner state resource capability queued error attempted] at returned
      | div =>
        simp [body, scheduled_retry.finish_scheduled_loop.body,
          LifecycleRuntime.divergence operation owner state resource capability queued attempted] at returned
      | ok pair =>
        obtain ⟨attempt, changed⟩ := pair
        cases attempt with
        | Released =>
          have normal : NormalBody operation replacements
              (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
              (.done (.Released state,
                ⟨match U32.checked_add owner 1#u32 with | none => .Exhausted | some successor => .Free successor,
                  queued, ()⟩, fun _ => back changed)) := .released attempted
          exact Result.ok.inj (normal.generated.symm.trans returned) ▸ normal
        | Uncertain remaining =>
          have normal : NormalBody operation replacements
              (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
              (.done (.Uncertain ⟨owner, state, ⟨changed, remaining⟩, ()⟩,
                ⟨.Retiring owner, queued, ()⟩, fun final => back (match final with
                  | .Uncertain pending => pending.release.resource | _ => resource))) := .uncertain attempted
          exact Result.ok.inj (normal.generated.symm.trans returned) ▸ normal
        | Retryable remaining =>
          by_cases exhausted : next = Slice.len replacements
          · have normal : NormalBody operation replacements
                (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
                (.done (.Retryable ⟨owner, state, ⟨changed, remaining⟩, ()⟩,
                  ⟨.Retiring owner, queued, ()⟩, fun final => back (match final with
                    | .Retryable pending => pending.release.resource | _ => resource))) :=
              .exhaustedRetry attempted exhausted
            exact Result.ok.inj (normal.generated.symm.trans returned) ▸ normal
          · have inside : next.val < replacements.val.length := by scalar_tac
            obtain ⟨next', increment, value⟩ := WP.spec_imp_exists
              (Usize.add_spec (x := next) (y := 1#usize)
                (by have := replacements.property; scalar_tac))
            have advance : next'.val = next.val + 1 := by simpa using value
            have normal : NormalBody operation replacements
                (back, owner, state, resource, capability, (), ⟨.Retiring owner, queued, ()⟩, next)
                (.cont (back, owner, state, replacements.val[next.val], remaining, (),
                  ⟨.Retiring owner, queued, ()⟩, next')) := .retry inside attempted increment advance
            exact Result.ok.inj (normal.generated.symm.trans returned) ▸ normal
    · have normal : NormalBody operation replacements
          (back, owner, state, resource, capability, (), ⟨slot, queued, ()⟩, next)
          (.done (.ReservationMismatch ⟨owner, state, ⟨resource, capability⟩, ()⟩,
            ⟨slot, queued, ()⟩, fun final => back (match final with
              | .ReservationMismatch pending => pending.release.resource | _ => resource))) := .mismatch matched
      exact Result.ok.inj (normal.generated.symm.trans returned) ▸ normal

/-- A legal continuing call advances within the schedule at its actual replacement. -/
theorem NormalBody.continued_admitted {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input after : Input S X}
    (normal : NormalBody operation replacements input (.cont after)) : Admitted replacements after := by
  cases normal with
  | retry inside _ _ advance =>
    simp only [Admitted, cursor]
    omega

/-- Data for one completed call, including a final normal return and its callback. -/
inductive Event (S X : Type) where
  | continued (before after : Input S X)
  | returned (before : Input S X) (output : Output S X)

def Event.before {S X : Type} : Event S X → Input S X
  | .continued before _ | .returned before _ => before

def Event.after {S X : Type} : Event S X → Endpoint S X
  | .continued _ after => .cont after
  | .returned _ output => .done output

/-- Selection reads only the current recorded input and actual completed endpoint. -/
def Event.record {S X : Type} (input : Input S X) : Endpoint S X → Event S X
  | .cont after => .continued input after
  | .done output => .returned input output

theorem Event.before_record {S X : Type} (input : Input S X) (after : Endpoint S X) :
    (Event.record input after).before = input := by cases after <;> rfl

theorem Event.after_record {S X : Type} (input : Input S X) (after : Endpoint S X) :
    (Event.record input after).after = after := by cases after <;> rfl

/-- Abstract legality uses the independent lifecycle rules, not the generated body equation. -/
def abstractSystem {S X : Type} (operation : ReleaseResource X U32) (replacements : Slice U32) :
    LTS (Endpoint S X) (Event S X) where
  step before event after := before = .cont event.before ∧ after = event.after ∧
    NormalBody operation replacements event.before event.after

def endpointAdmitted {S X : Type} (replacements : Slice U32) : Endpoint S X → Prop
  | .cont input => Admitted replacements input
  | .done _ => True

/-- The selected endpoint is the whole actual endpoint; current cursor admission persists. -/
def related {S X : Type} (replacements : Slice U32)
    (concrete abstract : Endpoint S X) (_memory : Unit) : Prop :=
  concrete = abstract ∧ endpointAdmitted replacements concrete

/-- Every completed body contributes one event; memory and future calls do not select it. -/
def selector {S X : Type} : Selector (Endpoint S X) (Input S X) (Endpoint S X) (Event S X) Unit where
  reply _ _ _ input after := ⟨[Event.record input after], after, ()⟩

theorem NormalBody.endpoint_admitted {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X} {after : Endpoint S X}
    (normal : NormalBody operation replacements input after) : endpointAdmitted replacements after := by
  cases after with
  | cont after => exact normal.continued_admitted
  | done _ => trivial

/-- Local generated equations certify the fixed selected event and its input occurrence. -/
theorem selector_correct {S X : Type} (operation : ReleaseResource X U32) (replacements : Slice U32) :
    (selector (S := S) (X := X)).Correct (AeneasLoop.callSystem (body operation replacements))
      (abstractSystem operation replacements) (related replacements)
      (fun input => [input]) (fun event => [event.before]) := by
  constructor
  rintro first last state memory ⟨same, admitted⟩ input ⟨initial, returned⟩
  subst state
  subst first
  have normal := (normalBody_iff operation replacements input last admitted).mpr returned
  have selected : (abstractSystem operation replacements).step (.cont input)
      (Event.record input last) last := by
    exact ⟨congrArg ControlFlow.cont (Event.before_record input last).symm,
      (Event.after_record input last).symm,
      by simpa only [Event.before_record, Event.after_record] using normal⟩
  refine ⟨LTS.Path.cons selected (.nil _), ⟨rfl, normal.endpoint_admitted⟩, ?_⟩
  simp only [selector, List.flatMap_cons, List.flatMap_nil, List.append_nil, Event.before_record]

/-- One fold retains all completed input occurrences in order, including the final call. -/
theorem matching_run {S X : Type} (operation : ReleaseResource X U32) (replacements : Slice U32)
    {first last : Endpoint S X}
    (execution : Execution (AeneasLoop.callSystem (body operation replacements)) first last)
    {state : Endpoint S X} {memory : Unit} (initial : related replacements first state memory) :
    let reply := selector.run execution state memory
    (abstractSystem operation replacements).Path reply.word state reply.state ∧
      related replacements last reply.state reply.memory ∧
      execution.word = reply.word.map Event.before := by
  have checked := (selector_correct operation replacements).run execution initial
  simpa only [List.flatMap_singleton', ← List.map_eq_flatMap] using checked

/-- An actual suffix resumes the same selected endpoint and keeps the complete selected prefix. -/
theorem matching_append {S X : Type} {operation : ReleaseResource X U32} {replacements : Slice U32}
    {first middle last : Endpoint S X}
    (earlier : Execution (AeneasLoop.callSystem (body operation replacements)) first middle)
    (suffix : Execution (AeneasLoop.callSystem (body operation replacements)) middle last)
    (state : Endpoint S X) (memory : Unit) :
    selector.run (earlier.append suffix) state memory =
      (selector.run earlier state memory).append
        (selector.run suffix (selector.run earlier state memory).state
          (selector.run earlier state memory).memory) :=
  selector.run_append earlier suffix state memory

theorem matching_word_prefix {S X : Type} {operation : ReleaseResource X U32} {replacements : Slice U32}
    {first middle last : Endpoint S X}
    (earlier : Execution (AeneasLoop.callSystem (body operation replacements)) first middle)
    (suffix : Execution (AeneasLoop.callSystem (body operation replacements)) middle last)
    (state : Endpoint S X) (memory : Unit) :
    ∃ tail, (selector.run (earlier.append suffix) state memory).word =
      (selector.run earlier state memory).word ++ tail :=
  selector.word_prefix earlier suffix state memory

theorem returned_terminal {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (output : Output S X) :
    (abstractSystem operation replacements).Terminal (.done output) := by
  rintro event after ⟨incompatible, _, _⟩
  cases incompatible

theorem failure_terminal {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X} {error : Error}
    (failed : body operation replacements input = .fail error) :
    (abstractSystem operation replacements).Terminal (.cont input) := by
  rintro event after ⟨same, _, normal⟩
  have inputSame := ControlFlow.cont.inj same
  have returned := normal.generated
  rw [← inputSame, failed] at returned
  cases returned

theorem divergence_terminal {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X}
    (diverged : body operation replacements input = .div) :
    (abstractSystem operation replacements).Terminal (.cont input) := by
  rintro event after ⟨same, _, normal⟩
  have inputSame := ControlFlow.cont.inj same
  have returned := normal.generated
  rw [← inputSame, diverged] at returned
  cases returned

/-- Failure at the reached input admits no completed-call trajectory to any returned output. -/
theorem no_return_after_failure {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X} {error : Error}
    (failed : body operation replacements input = .fail error) (output : Output S X) :
    ¬Nonempty (Execution (AeneasLoop.callSystem (body operation replacements))
      (.cont input) (.done output)) := by
  rintro ⟨execution⟩
  cases execution with
  | cons event legal _ => exact AeneasLoop.failure_terminal failed event _ legal

/-- Model nonreturn likewise supplies no completed returning call or owner. -/
theorem no_return_after_divergence {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X}
    (diverged : body operation replacements input = .div) (output : Output S X) :
    ¬Nonempty (Execution (AeneasLoop.callSystem (body operation replacements))
      (.cont input) (.done output)) := by
  rintro ⟨execution⟩
  cases execution with
  | cons event legal _ => exact AeneasLoop.divergence_terminal diverged event _ legal

/-- The recorded final call reuses the established caller erasure and original entry frame. -/
theorem caller_erasure {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (owner : U32) (state : S) (resource : U32)
    (capability : X) (live : runtime.Runtime) {output : Output S X}
    (execution : Execution (AeneasLoop.callSystem (body operation replacements))
      (.cont ((fun value => value), owner, state, resource, capability, (), live, 0#usize))
      (.done output)) :
    scheduled_retry.finish_scheduled operation
      ⟨owner, state, ⟨resource, capability⟩, ()⟩ live replacements =
      .ok (output.1,
        fun final => runtime.Retiring.mk owner state ⟨output.2.2 final, capability⟩ (),
        output.2.1) :=
  LifecycleInterpretation.calls_schedule_erasure operation replacements owner state resource capability live execution.path

end Minerva.Verification.Issy.LifecycleRuntimeMatching

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Endpoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Endpoint

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Admitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Admitted

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody.generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody.generated

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.normalBody_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.normalBody_iff

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody.continued_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody.continued_admitted

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Event

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.before' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.before

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.after' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.after

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.record' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.record

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.before_record' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.before_record

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.after_record' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.Event.after_record

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.abstractSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.abstractSystem

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.endpointAdmitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.endpointAdmitted

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.related' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.related

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.selector' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.selector

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody.endpoint_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.NormalBody.endpoint_admitted

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.selector_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.selector_correct

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.matching_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.matching_run

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.matching_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.matching_append

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.matching_word_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.matching_word_prefix

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.returned_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.returned_terminal

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.failure_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.failure_terminal

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.divergence_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.divergence_terminal

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.no_return_after_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.no_return_after_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.no_return_after_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.no_return_after_divergence

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeMatching.caller_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeMatching.caller_erasure
