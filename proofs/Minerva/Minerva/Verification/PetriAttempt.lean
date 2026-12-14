import Kripke.Funs
import MinervaOrder.Spine

/-!
# Returned generated attempts

Each edge retains the actual preparation callback and applies it to the actual
returned firing. This is a relation on generated calls, not an extracted caller
or a native effect trace. Outer failure and divergence supply no returned owner.
-/

namespace Minerva.Verification.PetriAttempt

open Aeneas Aeneas.Std Result
open minerva.metis.petri

inductive Reply (X E : Type)
  | selection (error : execution.PetriSelectionError)
  | application (result : core.result.Result X E)

structure Event (X E F : Type) where
  index : Std.Usize
  update : F
  reply : Reply X E

variable {X E F : Type}

inductive Step
    (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
      (core.result.Result X E)) :
    execution.PetriExecution X → Event X E F → execution.PetriExecution X → Prop
  | selection (source : execution.PetriExecution X) (index : Std.Usize) (update : F)
      (error : execution.PetriSelectionError) (back)
      (prepared : execution.PetriExecution.prepare source index = ok (.Err error, back)) :
      Step provider source ⟨index, update, .selection error⟩ (back (.Err error))
  | application (source : execution.PetriExecution X) (index : Std.Usize) (update : F)
      (firing returned : execution.PetriFiring X) (back) (result : core.result.Result X E)
      (prepared : execution.PetriExecution.prepare source index = ok (.Ok firing, back))
      (applied : execution.PetriFiring.apply provider firing update = ok (result, returned)) :
      Step provider source ⟨index, update, .application result⟩ (back (.Ok returned))

variable (provider : core.ops.function.FnOnce F ((Slice Std.U64) × X × Std.Usize)
  (core.result.Result X E))

def system : MinervaOrder.Spine.LTS (execution.PetriExecution X) (Event X E F) :=
  ⟨Step provider⟩

theorem Step.deterministic {source left right : execution.PetriExecution X}
    {first second : Event X E F}
    (one : Step provider source first left) (two : Step provider source second right)
    (index : first.index = second.index) (update : first.update = second.update) :
    first.reply = second.reply ∧ left = right := by
  cases one with
  | selection action call error back prepared =>
      cases two with
      | selection _ _ other otherBack otherPrepared =>
          simp only at index update
          subst index
          have same := prepared.symm.trans otherPrepared
          cases Result.ok.inj same
          exact ⟨rfl, rfl⟩
      | application _ _ firing returned otherBack result otherPrepared applied =>
          simp only at index update
          subst index
          simp [prepared] at otherPrepared
  | application action call firing returned back result prepared applied =>
      cases two with
      | selection _ _ error otherBack otherPrepared =>
          simp only at index update
          subst index
          simp [prepared] at otherPrepared
      | application _ _ otherFiring otherReturned otherBack otherResult otherPrepared otherApplied =>
          simp only at index update
          subst index
          subst update
          have same := prepared.symm.trans otherPrepared
          cases Result.ok.inj same
          have answer := applied.symm.trans otherApplied
          cases Result.ok.inj answer
          exact ⟨rfl, rfl⟩

theorem no_return_of_prepare_failure {source : execution.PetriExecution X}
    {event : Event X E F} (error : Error)
    (failed : execution.PetriExecution.prepare source event.index = fail error) :
    ∀ next, ¬Step provider source event next := by
  intro next step
  cases step <;> simp_all

theorem no_return_of_prepare_divergence {source : execution.PetriExecution X}
    {event : Event X E F}
    (diverged : execution.PetriExecution.prepare source event.index = div) :
    ∀ next, ¬Step provider source event next := by
  intro next step
  cases step <;> simp_all

theorem no_return_of_apply_failure {source : execution.PetriExecution X}
    {event : Event X E F} (firing : execution.PetriFiring X) (back) (error : Error)
    (prepared : execution.PetriExecution.prepare source event.index = ok (.Ok firing, back))
    (failed : execution.PetriFiring.apply provider firing event.update = fail error) :
    ∀ next, ¬Step provider source event next := by
  intro next step
  cases step with
  | selection _ _ _ _ actual => simp_all
  | application _ _ other returned otherBack result actual applied =>
      have same := prepared.symm.trans actual
      cases Result.ok.inj same
      simp_all

theorem no_return_of_apply_divergence {source : execution.PetriExecution X}
    {event : Event X E F} (firing : execution.PetriFiring X) (back)
    (prepared : execution.PetriExecution.prepare source event.index = ok (.Ok firing, back))
    (diverged : execution.PetriFiring.apply provider firing event.update = div) :
    ∀ next, ¬Step provider source event next := by
  intro next step
  cases step with
  | selection _ _ _ _ actual => simp_all
  | application _ _ other returned otherBack result actual applied =>
      have same := prepared.symm.trans actual
      cases Result.ok.inj same
      simp_all

end Minerva.Verification.PetriAttempt

/-- info: 'Minerva.Verification.PetriAttempt.Step.deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAttempt.Step.deterministic

/-- info: 'Minerva.Verification.PetriAttempt.no_return_of_prepare_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAttempt.no_return_of_prepare_failure

/-- info: 'Minerva.Verification.PetriAttempt.no_return_of_prepare_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAttempt.no_return_of_prepare_divergence

/-- info: 'Minerva.Verification.PetriAttempt.no_return_of_apply_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAttempt.no_return_of_apply_failure

/-- info: 'Minerva.Verification.PetriAttempt.no_return_of_apply_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAttempt.no_return_of_apply_divergence
