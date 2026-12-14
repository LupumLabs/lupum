import Kripke.Funs

/-!
# Generated Petri application outcomes

Provider equations distinguish ordinary refusal from outer failure and divergence.
Successful application publishes the candidate and returns the retired local value.
These are equations over generated values, not certificates of native effects.
-/

namespace Minerva.Verification.PetriApplication

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.petri

theorem apply_refused {X E F : Type}
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (firing : execution.PetriFiring X) (update : F) (error : E)
    (refused : provider.call_once update
      (alloc.vec.Vec.deref firing.state.marking, firing.state.«local», firing.action) =
        ok (.Err error)) :
    execution.PetriFiring.apply provider firing update = ok (.Err error, firing) := by
  simp [execution.PetriFiring.apply, refused]

theorem apply_failure {X E F : Type}
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (firing : execution.PetriFiring X) (update : F) (error : Error)
    (failed : provider.call_once update
      (alloc.vec.Vec.deref firing.state.marking, firing.state.«local», firing.action) =
        fail error) :
    execution.PetriFiring.apply provider firing update = fail error := by
  simp [execution.PetriFiring.apply, failed]

theorem apply_diverges {X E F : Type}
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (firing : execution.PetriFiring X) (update : F)
    (diverged : provider.call_once update
      (alloc.vec.Vec.deref firing.state.marking, firing.state.«local», firing.action) = div) :
    execution.PetriFiring.apply provider firing update = div := by
  simp [execution.PetriFiring.apply, diverged]

/-- Publication swaps the actual candidate and charges exactly one firing. -/
theorem apply_success {X E F : Type}
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E))
    (firing : execution.PetriFiring X) (update : F) (next : X)
    (accepted : provider.call_once update
      (alloc.vec.Vec.deref firing.state.marking, firing.state.«local», firing.action) =
        ok (.Ok next))
    (budget : firing.state.remaining ≠ 0#u64) :
    ∃ remaining : Std.U64, remaining.val + 1 = firing.state.remaining.val ∧
      execution.PetriFiring.apply provider firing update =
        ok (.Ok firing.state.«local», { firing with state :=
          { marking := firing.state.candidate, candidate := firing.state.marking,
            «local» := next, remaining } }) := by
  have positive : 1 ≤ firing.state.remaining.val := by scalar_tac
  obtain ⟨remaining, decremented, amount⟩ := spec_imp_exists
    (U64.sub_spec (x := firing.state.remaining) (y := 1#u64) (by simpa using positive))
  refine ⟨remaining, by scalar_tac, ?_⟩
  simp [execution.PetriFiring.apply, accepted, execution.ExecutionState.commit_firing,
    core.mem.replace, core.mem.swap, decremented]

end Minerva.Verification.PetriApplication

/-- info: 'Minerva.Verification.PetriApplication.apply_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriApplication.apply_refused

/-- info: 'Minerva.Verification.PetriApplication.apply_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriApplication.apply_success

/-- info: 'Minerva.Verification.PetriApplication.apply_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriApplication.apply_failure

/-- info: 'Minerva.Verification.PetriApplication.apply_diverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriApplication.apply_diverges
