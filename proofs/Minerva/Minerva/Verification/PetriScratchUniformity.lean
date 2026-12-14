import Petri.Firing

/-! Generated dense preparation ignores old scratch in its typed outcome and
fully overwrites it on success. Refusals may retain distinct scratch values.
This is a result about generated calls, not native storage or LLBC adequacy. -/

namespace Minerva.Verification.PetriScratchUniformity

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Petri

private theorem written_unique
    {marking pre post scratch₁ scratch₂ next₁ next₂ : Slice Std.U64}
    (left : WrittenPrefix marking pre post scratch₁ next₁ marking.val.length)
    (right : WrittenPrefix marking pre post scratch₂ next₂ marking.val.length) :
    next₁ = next₂ := by
  apply (Slice.eq_iff _ _).mpr
  apply List.ext_getElem (left.width.trans right.width.symm)
  intro i hi hj
  apply UScalar.eq_of_val_eq
  have width := left.width
  have bound : i < marking.val.length := by omega
  have same := (left.before i bound).trans (right.before i bound).symm
  simpa only [count, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] using same

private theorem inner_unique
    {marking pre post scratch₁ scratch₂ : Slice Std.U64}
    {left right : core.result.Result Unit execution.PetriSelectionError × Slice Std.U64}
    (leftSpec : FiringResult marking pre post scratch₁ left)
    (rightSpec : FiringResult marking pre post scratch₂ right) : left.1 = right.1 := by
  rcases left with ⟨result₁, next₁⟩
  rcases right with ⟨result₂, next₂⟩
  cases result₁ with
  | Ok value =>
    cases value
    simp only [FiringResult] at leftSpec
    cases result₂ with
    | Ok value => cases value; rfl
    | Err error =>
      cases error <;> simp only [FiringResult] at rightSpec
      case Overflow place =>
        have fits := leftSpec.representable place.val rightSpec.1
        omega
  | Err error =>
    cases error <;> simp only [FiringResult] at leftSpec
    case Overflow place₁ =>
      cases result₂ with
      | Ok value =>
        simp only [FiringResult] at rightSpec
        have fits := rightSpec.representable place₁.val leftSpec.1
        omega
      | Err error =>
        cases error <;> simp only [FiringResult] at rightSpec
        case Overflow place₂ =>
          have same : place₁.val = place₂.val := by
            by_contra unequal
            rcases lt_or_gt_of_ne unequal with before | after
            · have fits := rightSpec.2.2.representable place₁.val before
              omega
            · have fits := leftSpec.2.2.representable place₂.val after
              omega
          have scalar := UScalar.eq_of_val_eq same
          simp only [scalar]

/-- Outcomes ignore old scratch; only successful complete outputs are equated. -/
theorem prepare_scratch_uniform
    (marking pre post scratch₁ scratch₂ : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth₁ : scratch₁.val.length = marking.val.length)
    (scratchWidth₂ : scratch₂.val.length = marking.val.length) :
    ∃ result next₁ next₂,
      firing.prepare marking pre post remaining scratch₁ = ok (result, next₁) ∧
      firing.prepare marking pre post remaining scratch₂ = ok (result, next₂) ∧
      (result = .Ok () → next₁ = next₂) := by
  obtain ⟨⟨result₁, next₁⟩, returned₁, disabled₁, exhausted₁, active₁⟩ :=
    prepare_spec marking pre post scratch₁ remaining preWidth postWidth scratchWidth₁
  obtain ⟨⟨result₂, next₂⟩, returned₂, disabled₂, exhausted₂, active₂⟩ :=
    prepare_spec marking pre post scratch₂ remaining preWidth postWidth scratchWidth₂
  by_cases available : Available marking pre
  · by_cases budget : remaining = 0#u64
    · have left := exhausted₁ available budget
      have right := exhausted₂ available budget
      cases left
      cases right
      exact ⟨.Err .Budget, scratch₁, scratch₂, returned₁, returned₂, by simp⟩
    · have left := active₁ available budget
      have right := active₂ available budget
      have same := inner_unique left right
      dsimp only at same
      subst result₂
      refine ⟨result₁, next₁, next₂, returned₁, returned₂, ?_⟩
      intro success
      subst result₁
      simp only [FiringResult] at left right
      exact written_unique left right
  · have left := disabled₁ available
    have right := disabled₂ available
    cases left
    cases right
    exact ⟨.Err .Disabled, scratch₁, scratch₂, returned₁, returned₂, by simp⟩

/-- Equal markings with different allowances need not have the same typed outcome. -/
theorem budget_changes_outcome
    (marking pre post scratch : Slice Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    (available : Available marking pre)
    (fits : ∀ i, i < marking.val.length → balance marking pre post i ≤ U64.max) :
    firing.prepare marking pre post 0#u64 scratch = ok (.Err .Budget, scratch) ∧
      ∃ next, firing.prepare marking pre post 1#u64 scratch = ok (.Ok (), next) := by
  obtain ⟨result, returned, _, exhausted, _⟩ :=
    prepare_spec marking pre post scratch 0#u64 preWidth postWidth scratchWidth
  have zero := exhausted available rfl
  subst result
  obtain ⟨next, positive, _⟩ := prepare_success marking pre post scratch 1#u64
    preWidth postWidth scratchWidth available (by decide) fits
  exact ⟨returned, next, positive⟩

/-- Disabled selection wins even when the allowance is exhausted. -/
theorem disabled_precedes_budget
    (marking pre post scratch : Slice Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    (disabled : ¬Available marking pre) :
    firing.prepare marking pre post 0#u64 scratch = ok (.Err .Disabled, scratch) := by
  obtain ⟨result, returned, refused, _⟩ :=
    prepare_spec marking pre post scratch 0#u64 preWidth postWidth scratchWidth
  have exactScratch := refused disabled
  subst result
  exact returned

/-- Equality of typed refusals does not imply equality of returned scratch. -/
theorem disabled_scratch_not_erased
    (marking pre post scratch₁ scratch₂ : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth₁ : scratch₁.val.length = marking.val.length)
    (scratchWidth₂ : scratch₂.val.length = marking.val.length)
    (disabled : ¬Available marking pre) (different : scratch₁ ≠ scratch₂) :
    firing.prepare marking pre post remaining scratch₁ = ok (.Err .Disabled, scratch₁) ∧
      firing.prepare marking pre post remaining scratch₂ = ok (.Err .Disabled, scratch₂) ∧
      firing.prepare marking pre post remaining scratch₁ ≠
        firing.prepare marking pre post remaining scratch₂ := by
  obtain ⟨left, returned₁, refused₁, _⟩ :=
    prepare_spec marking pre post scratch₁ remaining preWidth postWidth scratchWidth₁
  obtain ⟨right, returned₂, refused₂, _⟩ :=
    prepare_spec marking pre post scratch₂ remaining preWidth postWidth scratchWidth₂
  have exactLeft := refused₁ disabled
  have exactRight := refused₂ disabled
  subst left
  subst right
  refine ⟨returned₁, returned₂, ?_⟩
  rw [returned₁, returned₂]
  simpa using different

end Minerva.Verification.PetriScratchUniformity

/-- info: 'Minerva.Verification.PetriScratchUniformity.prepare_scratch_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriScratchUniformity.prepare_scratch_uniform

/-- info: 'Minerva.Verification.PetriScratchUniformity.budget_changes_outcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriScratchUniformity.budget_changes_outcome

/-- info: 'Minerva.Verification.PetriScratchUniformity.disabled_precedes_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriScratchUniformity.disabled_precedes_budget

/-- info: 'Minerva.Verification.PetriScratchUniformity.disabled_scratch_not_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriScratchUniformity.disabled_scratch_not_erased
