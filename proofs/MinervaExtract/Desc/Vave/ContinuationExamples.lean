import Desc.Vave.ContinuationResult
import Desc.Vave.Examples

/-! Lease exhaustion stops the tail after a successful producer without losing its record. -/

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.Continuation

theorem exhausted_continuation_retains_record {source : owned.continuation.Captured}
    (checked : Checked source) (bit : Bool) (identity : U32)
    (operation : source.program.first = .Append)
    (producer : first_captured_record source = ok (source.program.first, bit)) :
    vave.continuation.Prepared.new source = ok (prepare source bit) ∧
    ∃ endpoint after,
      vave.continuation.Prepared.run (prepare source bit) (Examples.nearLimit identity)
        (Examples.origin identity).handle =
        ok (⟨source, .Continued endpoint (.Err .Exhausted)⟩, after) ∧
      vave.continuation.Retained.record ⟨source, endpoint⟩ = ok (checked.binding endpoint).record ∧
      Owns after [claim endpoint] ∧ endpoint.owner.lease.val = U64.max ∧
      endpoint.state.prefix.val.length = 1 ∧
      after.trace.val = endpoint.observation.trace.val ∧ after.trace.val.length = 1 := by
  obtain ⟨endpoint, after, oldCall, owns, exhausted, length, trace, traceLength⟩ :=
    Examples.exhausted_continuation_retains_write bit identity
  have firstCall := (run_derivation (Examples.nearLimit_ready bit identity) oldCall).interrupted.1
  change desc.Store.run (Examples.nearLimit identity) (Source.primitive .Append bit)
    (Examples.origin identity).handle (Slice.new Bool) = _ at firstCall
  rw [← operation] at firstCall
  have tailCall := invoke_startup (run_exhausted owns.head
    (program := Source.primitive source.program.«then» (checked.binding endpoint).bit)
    (env := Slice.new Bool) rfl exhausted)
  exact ⟨prepare_eq source bit producer, endpoint, after,
    run_continued source bit checked.count endpoint (checked.binding endpoint)
      (Examples.nearLimit identity) after after (Examples.origin identity).handle (.Err .Exhausted)
      (invoke_returned endpoint firstCall) tailCall,
    (retained_record source endpoint checked.count (checked.binding endpoint) (.Err .Exhausted)).2,
    owns, exhausted, length, trace, traceLength⟩

end Desc.Vave.Continuation

/-- info: 'Desc.Vave.Continuation.exhausted_continuation_retains_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Continuation.exhausted_continuation_retains_record
