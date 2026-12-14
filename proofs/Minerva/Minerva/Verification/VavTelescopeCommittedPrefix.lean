import Minerva.Verification.VavTelescopeIteration

/-! Ordered two-call context prefixes over the actual generated Vav helper.
The retry policy supplies authority externally. This wrapper carries the Vav
map and copy balance, with outer nonreturns propagated by `Result`. Allocation
and store custody are independent from these returned-value laws. -/

namespace Minerva.Verification.VavTelescopeCommittedPrefix

open Aeneas Aeneas.Std Result vav_core Vav.TelescopeSubstitution
open Minerva.Verification.VavTelescopeCharging
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeIteration

structure Operation where
  generator : Substitution
  position : Usize
  arrow : Usize

abbrev Cut := Configuration

structure Refusal where
  retained : Cut
  pending : Operation
  error : ContextualError

def step (operation : Operation) (before : Cut) : Result (core.result.Result Cut Refusal) :=
  match advance_telescope_substitution operation.generator before.obj before.value
      operation.position operation.arrow with
  | ok (current, .Ok remaining) => ok (.Ok ⟨current, remaining⟩)
  | ok (current, .Err error) => ok (.Err ⟨⟨current, before.value⟩, operation, error⟩)
  | fail error => fail error
  | div => div

def runTwo (first second : Operation) (before : Cut) : Result (core.result.Result Cut Refusal) :=
  match step first before with
  | ok (.Ok middle) => step second middle
  | returned => returned

theorem step_success_iff (operation : Operation) (before after : Cut) :
    step operation before = ok (.Ok after) ↔
      advance_telescope_substitution operation.generator before.obj before.value
        operation.position operation.arrow = ok (after.obj, .Ok after.value) := by
  cases after with
  | mk map balance =>
    cases generated : advance_telescope_substitution operation.generator before.obj before.value
      operation.position operation.arrow with
    | ok returned =>
      obtain ⟨current, checked⟩ := returned
      cases checked <;> simp [step, generated]
    | fail error => simp [step, generated]
    | div => simp [step, generated]

theorem step_refusal_iff (operation : Operation) (before : Cut) (refusal : Refusal) :
    step operation before = ok (.Err refusal) ↔
      refusal.pending = operation ∧ refusal.retained.value = before.value ∧
        advance_telescope_substitution operation.generator before.obj before.value
          operation.position operation.arrow = ok (refusal.retained.obj, .Err refusal.error) := by
  obtain ⟨⟨map, balance⟩, pending, error⟩ := refusal
  cases generated : advance_telescope_substitution operation.generator before.obj before.value
    operation.position operation.arrow with
  | ok returned =>
    obtain ⟨current, checked⟩ := returned
    cases checked <;> simp [step, generated, eq_comm, and_comm, and_assoc, and_left_comm]
  | fail error => simp [step, generated]
  | div => simp [step, generated]

theorem step_outer_channels (operation : Operation) (before : Cut) :
    (∀ error, step operation before = fail error ↔
      advance_telescope_substitution operation.generator before.obj before.value
        operation.position operation.arrow = fail error) ∧
    (step operation before = div ↔
      advance_telescope_substitution operation.generator before.obj before.value
        operation.position operation.arrow = div) := by
  cases generated : advance_telescope_substitution operation.generator before.obj before.value
    operation.position operation.arrow with
  | ok returned =>
    obtain ⟨_, checked⟩ := returned
    cases checked <;> simp [step, generated]
  | fail error => simp [step, generated]
  | div => simp [step, generated]

theorem step_context_refusal (operation : Operation) (before : Cut)
    (different : operation.generator.source ≠ before.obj.target) :
    step operation before = ok (.Err ⟨before, operation, .Composition operation.position operation.arrow .Context⟩) :=
  (step_refusal_iff _ _ _).mpr ⟨rfl, rfl,
    advance_context_refusal operation.generator before.obj before.value operation.position operation.arrow different⟩

theorem step_refusal_preserves (operation : Operation) (before : Cut) (refusal : Refusal)
    (generatorAdmitted : Model.Admitted operation.generator)
    (beforeAdmitted : Model.Admitted before.obj)
    (sameContext : operation.generator.source = before.obj.target)
    (returned : step operation before = ok (.Err refusal)) :
    refusal.retained = before ∧ refusal.pending = operation := by
  obtain ⟨pending, balance, actual⟩ := (step_refusal_iff operation before refusal).mp returned
  obtain ⟨_, map, _, _⟩ := (admitted_refusal_iff operation.generator before.obj refusal.retained.obj
    generatorAdmitted beforeAdmitted sameContext before.value operation.position operation.arrow
    refusal.error).mp actual
  refine ⟨?_, pending⟩
  cases before
  cases kept : refusal.retained
  simpa [kept] using And.intro map balance

/-- A denied composition determines a typed candidate and the least unaffordable field.
The candidate in the conclusion is a specification witness for the preflight. -/
theorem step_first_failure (operation : Operation) (before : Cut) (refusal : Refusal)
    (generatorAdmitted : Model.Admitted operation.generator)
    (beforeAdmitted : Model.Admitted before.obj)
    (sameContext : operation.generator.source = before.obj.target)
    (returned : step operation before = ok (.Err refusal)) :
    ∃ (candidate : Substitution) (field required forecast : Usize),
      candidate.source = before.obj.source ∧ candidate.target = operation.generator.target ∧
      Model.Composes operation.generator.terms before.obj.terms candidate.terms ∧
      Model.Admitted candidate ∧
      refusal.error = .Composition operation.position operation.arrow (.Entries field required forecast) ∧
      ∃ inside : field.val < candidate.terms.val.length,
        Model.prefixCost candidate.terms.val Model.literalCost field.val + forecast.val = before.value.val ∧
        required = Model.literalCost candidate.terms.val[field.val] ∧
        before.value.val < Model.prefixCost candidate.terms.val Model.literalCost (field.val + 1) ∧
        ∀ position ≤ field.val,
          Model.prefixCost candidate.terms.val Model.literalCost position ≤ before.value.val := by
  have actual := ((step_refusal_iff operation before refusal).mp returned).2.2
  obtain ⟨cause, _, refused, contextual⟩ := (admitted_refusal_iff operation.generator before.obj
    refusal.retained.obj generatorAdmitted beforeAdmitted sameContext before.value operation.position
    operation.arrow refusal.error).mp actual
  obtain ⟨terms, checked, composition, composed, admitted, spent⟩ := composition_spec
    operation.generator before.obj generatorAdmitted beforeAdmitted sameContext before.value
  have same : checked = .Err cause := by
    have result := Result.ok.inj (composition.symm.trans refused)
    cases checked <;> simp_all [Model.finish]
  rw [same] at spent
  cases cause with
  | Context => exact False.elim spent
  | Entries field required forecast =>
    have scan := (charge_literal_entries_iff (alloc.vec.Vec.deref terms) before.value
      (.Err (.Entries field required forecast))).mpr spent
    obtain ⟨inside, conserved, demand, _, exceeds, earlier⟩ :=
      charge_literal_entries_first_failure (alloc.vec.Vec.deref terms) before.value
        field required forecast scan
    exact ⟨⟨before.obj.source, operation.generator.target, terms⟩, field, required, forecast,
      rfl, rfl, composed, admitted, contextual, inside, conserved, demand, exceeds, earlier⟩

theorem runTwo_success_iff (first second : Operation) (before after : Cut) :
    runTwo first second before = ok (.Ok after) ↔
      ∃ middle : Cut, step first before = ok (.Ok middle) ∧
        step second middle = ok (.Ok after) := by
  cases firstReturn : step first before with
  | ok checked => cases checked <;> simp [runTwo, firstReturn]
  | fail error => simp [runTwo, firstReturn]
  | div => simp [runTwo, firstReturn]

/-- Two accepted steps retain their intermediate contact and debit both actual outputs. -/
theorem runTwo_accounting (first second : Operation) (before after : Cut)
    (returned : runTwo first second before = ok (.Ok after)) :
    ∃ middle : Cut,
      successful (.compose first.generator : Joint before.obj middle.obj) before.value middle.value ∧
      successful (.compose second.generator : Joint middle.obj after.obj) middle.value after.value ∧
      outputCost middle.obj + middle.value.val = before.value.val ∧
      outputCost after.obj + after.value.val = middle.value.val ∧
      outputCost middle.obj + outputCost after.obj + after.value.val = before.value.val := by
  obtain ⟨middle, firstStep, secondStep⟩ := (runTwo_success_iff first second before after).mp returned
  have firstReturn := (step_success_iff first before middle).mp firstStep
  have secondReturn := (step_success_iff second middle after).mp secondStep
  have firstDebit := (advance_accounting first.generator before.obj middle.obj before.value
    first.position first.arrow middle.value firstReturn).1
  have secondDebit := (advance_accounting second.generator middle.obj after.obj middle.value
    second.position second.arrow after.value secondReturn).1
  exact ⟨middle, (advance_success_iff first.generator before.obj middle.obj before.value
    first.position first.arrow middle.value).mp firstReturn,
    (advance_success_iff second.generator middle.obj after.obj middle.value second.position
      second.arrow after.value).mp secondReturn, firstDebit, secondDebit, by omega⟩

theorem runTwo_second_cut (first second : Operation) (before middle : Cut) (refusal : Refusal)
    (firstReturn : step first before = ok (.Ok middle))
    (generatorAdmitted : Model.Admitted second.generator)
    (middleAdmitted : Model.Admitted middle.obj)
    (sameContext : second.generator.source = middle.obj.target)
    (returned : runTwo first second before = ok (.Err refusal)) :
    refusal.retained = middle ∧ refusal.pending = second := by
  exact step_refusal_preserves second middle refusal generatorAdmitted middleAdmitted sameContext
    (by simpa [runTwo, firstReturn] using returned)

/-- The ambient protocol authenticates the cut and authorizes any added amount.
It controls single use separately from this choice of copy balance. -/
inductive RetryBalance (authorized : Refusal → Usize → Prop) (refusal : Refusal) : Usize → Prop where
  | unchanged : RetryBalance authorized refusal refusal.retained.value
  | credit (amount : Usize) {balance : Usize} (permit : authorized refusal amount)
      (added : refusal.retained.value + amount = ok balance) : RetryBalance authorized refusal balance

def retry (refusal : Refusal) (balance : Usize) {authorized : Refusal → Usize → Prop}
    (_permission : RetryBalance authorized refusal balance) : Result (core.result.Result Cut Refusal) :=
  step refusal.pending ⟨refusal.retained.obj, balance⟩

/-- Retry invokes the saved second operation directly from the committed middle cut. -/
theorem retry_runs_second_only (first second : Operation) (before middle : Cut) (refusal : Refusal)
    (firstReturn : step first before = ok (.Ok middle))
    (generatorAdmitted : Model.Admitted second.generator)
    (middleAdmitted : Model.Admitted middle.obj)
    (sameContext : second.generator.source = middle.obj.target)
    (returned : runTwo first second before = ok (.Err refusal))
    {authorized : Refusal → Usize → Prop} {balance : Usize}
    (permission : RetryBalance authorized refusal balance) :
    retry refusal balance permission = step second ⟨middle.obj, balance⟩ := by
  obtain ⟨retained, pending⟩ := runTwo_second_cut first second before middle refusal firstReturn
    generatorAdmitted middleAdmitted sameContext returned
  simp [retry, retained, pending]

theorem retry_same_refusal (operation : Operation) (before : Cut) (refusal : Refusal)
    (authorized : Refusal → Usize → Prop)
    (generatorAdmitted : Model.Admitted operation.generator)
    (beforeAdmitted : Model.Admitted before.obj)
    (sameContext : operation.generator.source = before.obj.target)
    (returned : step operation before = ok (.Err refusal)) :
    retry refusal refusal.retained.value (.unchanged (authorized := authorized)) = ok (.Err refusal) := by
  obtain ⟨retained, pending⟩ := step_refusal_preserves operation before refusal generatorAdmitted
    beforeAdmitted sameContext returned
  cases before
  simpa [retry, retained, pending] using returned

theorem retry_credit_accounting (refusal : Refusal) (amount balance : Usize)
    (authorized : Refusal → Usize → Prop) (permit : authorized refusal amount)
    (added : refusal.retained.value + amount = ok balance) (after : Cut)
    (returned : retry refusal balance (.credit amount permit added) = ok (.Ok after)) :
    outputCost after.obj + after.value.val = refusal.retained.value.val + amount.val := by
  have actual := (step_success_iff refusal.pending ⟨refusal.retained.obj, balance⟩ after).mp returned
  have conserved := (advance_accounting refusal.pending.generator refusal.retained.obj after.obj
    balance refusal.pending.position refusal.pending.arrow after.value actual).1
  have checked := UScalar.add_equiv refusal.retained.value amount
  rw [added] at checked
  exact conserved.trans checked.2.1

end Minerva.Verification.VavTelescopeCommittedPrefix

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.step_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.step_success_iff

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.step_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.step_refusal_iff

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.step_outer_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.step_outer_channels

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.step_context_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.step_context_refusal

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.step_refusal_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.step_refusal_preserves

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.step_first_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.step_first_failure

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.runTwo_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.runTwo_success_iff

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.runTwo_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.runTwo_accounting

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.runTwo_second_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.runTwo_second_cut

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.retry_runs_second_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.retry_runs_second_only

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.retry_same_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.retry_same_refusal

/-- info: 'Minerva.Verification.VavTelescopeCommittedPrefix.retry_credit_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeCommittedPrefix.retry_credit_accounting
