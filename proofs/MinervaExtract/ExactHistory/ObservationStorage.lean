import ExactHistory.ObservationRefinement
import ResultModel.State

namespace ExactHistory.Observation

open Aeneas Aeneas.Std Result WP exact_history observation
open MinervaExtract.ResultModel

theorem append_none (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget rest : Std.Usize)
    (recorded : Observer.record observer boundary opportunity budget = ok (.Ok (none, rest))) :
    Observer.append observer boundary opportunity storage used budget =
      ok (.Ok (used, rest), storage) := by
  simp [Observer.append, recorded, core.result.Result.Insts.CoreOpsTry.branch]

theorem append_refusal (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize) (error : ObservationError)
    (recorded : Observer.record observer boundary opportunity budget = ok (.Err error)) :
    Observer.append observer boundary opportunity storage used budget =
      ok (.Err error, storage) := by
  simp [Observer.append, recorded, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem append_fail (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize) (error : Error)
    (recorded : Observer.record observer boundary opportunity budget = fail error) :
    Observer.append observer boundary opportunity storage used budget = fail error := by
  simp [Observer.append, recorded]

theorem append_div (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize)
    (recorded : Observer.record observer boundary opportunity budget = div) :
    Observer.append observer boundary opportunity storage used budget = div := by
  simp [Observer.append, recorded]

theorem append_capacity (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget rest : Std.Usize) (fact : Fact)
    (recorded : Observer.record observer boundary opportunity budget = ok (.Ok (some fact, rest)))
    (full : used = Slice.len storage) :
    Observer.append observer boundary opportunity storage used budget =
      ok (.Err .OutputCapacity, storage) := by
  simp [Observer.append, recorded, full, core.result.Result.Insts.CoreOpsTry.branch]

theorem append_some (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget rest : Std.Usize) (fact : Fact)
    (recorded : Observer.record observer boundary opportunity budget = ok (.Ok (some fact, rest)))
    (inside : used.val < storage.val.length) :
    ∃ next, Observer.append observer boundary opportunity storage used budget =
      ok (.Ok (next, rest), storage.set used fact) ∧ next.val = used.val + 1 := by
  have not_full : used ≠ Slice.len storage := by
    intro h
    have := congrArg (fun x : Std.Usize => x.val) h
    simp [Slice.len] at this
    omega
  obtain ⟨updated, hupdate, updated_eq⟩ := spec_imp_exists (Slice.update_spec storage used fact inside)
  obtain ⟨next, hnext, next_eq⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := used) (y := 1#usize) (by
      have := storage.length_ineq
      scalar_tac))
  subst updated
  exact ⟨next, by simp [Observer.append, recorded, not_full, hupdate, hnext,
    core.result.Result.Insts.CoreOpsTry.branch], by simpa using next_eq⟩

abbrev AppendOutput := (Std.Usize × Std.Usize) × Slice Fact

def AppendStep (storage : Slice Fact) (used : Std.Usize) (fact : Option Fact)
    (rest : Std.Usize) (out : AppendOutput) : Prop :=
  out.1.2 = rest ∧ match fact with
    | none => out.1.1 = used ∧ out.2 = storage
    | some fact => used.val < storage.val.length ∧ out.1.1.val = used.val + 1 ∧
        out.2 = storage.set used fact

theorem append_success_step (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length)
    (out : AppendOutput)
    (accepted : Observer.append observer boundary opportunity storage used budget =
      ok (.Ok out.1, out.2)) :
    match Observer.record observer boundary opportunity budget with
    | .ok (.Ok (fact, rest)) => AppendStep storage used fact rest out
    | _ => False := by
  cases recorded : Observer.record observer boundary opportunity budget with
  | fail error =>
      rw [append_fail observer boundary opportunity storage used budget error recorded] at accepted
      cases accepted
  | div =>
      rw [append_div observer boundary opportunity storage used budget recorded] at accepted
      cases accepted
  | ok result =>
      cases result with
      | Err error =>
          rw [append_refusal observer boundary opportunity storage used budget error recorded] at accepted
          cases accepted
      | Ok result =>
          rcases result with ⟨fact, rest⟩
          cases fact with
          | none =>
              rw [append_none observer boundary opportunity storage used budget rest recorded] at accepted
              have same := Result.ok.inj accepted
              have counters := core.result.Result.Ok.inj (congrArg Prod.fst same)
              exact ⟨(congrArg Prod.snd counters).symm,
                (congrArg Prod.fst counters).symm, (congrArg Prod.snd same).symm⟩
          | some fact =>
              by_cases full : used = Slice.len storage
              · rw [append_capacity observer boundary opportunity storage used budget rest fact recorded full]
                  at accepted
                cases accepted
              · have inside : used.val < storage.val.length := by
                  have not_equal : used.val ≠ storage.val.length := by
                    intro equal
                    apply full
                    apply UScalar.eq_of_val_eq
                    simpa [Slice.len] using equal
                  omega
                obtain ⟨next, run, next_eq⟩ :=
                  append_some observer boundary opportunity storage used budget rest fact recorded inside
                have same := Result.ok.inj (run.symm.trans accepted)
                have counters := core.result.Result.Ok.inj (congrArg Prod.fst same)
                exact ⟨(congrArg Prod.snd counters).symm, inside,
                  by rw [← congrArg Prod.fst counters]; exact next_eq,
                  (congrArg Prod.snd same).symm⟩

/-- The record witness is data from this call, indexed by its actual returned buffer. -/
structure AppendEvidence (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize) (out : AppendOutput) where
  fact : Option Fact
  remaining : Std.Usize
  recorded : Observer.record observer boundary opportunity budget = ok (.Ok (fact, remaining))
  step : AppendStep storage used fact remaining out

theorem AppendEvidence.returned {observer : Observer} {boundary : Boundary} {opportunity : Opportunity}
    {storage : Slice Fact} {used budget : Std.Usize} {out : AppendOutput}
    (evidence : AppendEvidence observer boundary opportunity storage used budget out) :
    Observer.append observer boundary opportunity storage used budget = ok (.Ok out.1, out.2) := by
  have step := evidence.step
  change Observer.append observer boundary opportunity storage used budget =
    ok (.Ok (out.1.1, out.1.2), out.2)
  cases fact : evidence.fact with
  | none =>
      simp only [AppendStep, fact] at step
      rw [step.1, step.2.1, step.2.2]
      exact append_none observer boundary opportunity storage used budget evidence.remaining
        (by simpa only [fact] using evidence.recorded)
  | some value =>
      simp only [AppendStep, fact] at step
      obtain ⟨next, run, next_eq⟩ :=
        append_some observer boundary opportunity storage used budget evidence.remaining value
          (by simpa only [fact] using evidence.recorded) step.2.1
      have same : next = out.1.1 := UScalar.eq_of_val_eq (next_eq.trans step.2.2.1.symm)
      rw [step.1, step.2.2.2, ← same]
      exact run

theorem AppendEvidence.bounds {observer : Observer} {boundary : Boundary} {opportunity : Opportunity}
    {storage : Slice Fact} {used budget : Std.Usize} {out : AppendOutput}
    (evidence : AppendEvidence observer boundary opportunity storage used budget out)
    (bound : used.val ≤ storage.val.length) :
    out.1.1.val ≤ out.2.val.length ∧ out.2.val.length = storage.val.length := by
  have step := evidence.step.2
  cases fact : evidence.fact with
  | none =>
      simp only [fact] at step
      rw [step.1, step.2]
      exact ⟨bound, rfl⟩
  | some value =>
      simp only [fact] at step
      rw [step.2.1, step.2.2]
      simp only [Slice.set, Slice.setAtNat, List.length_set]
      exact ⟨by omega, trivial⟩

theorem AppendEvidence.prefix {observer : Observer} {boundary : Boundary} {opportunity : Opportunity}
    {storage : Slice Fact} {used budget : Std.Usize} {out : AppendOutput}
    (evidence : AppendEvidence observer boundary opportunity storage used budget out) :
    out.2.val.take out.1.1.val = storage.val.take used.val ++ evidence.fact.toList := by
  have step := evidence.step.2
  cases fact : evidence.fact with
  | none =>
      simp only [fact] at step
      simp [step.1, step.2]
  | some value =>
      simp only [fact] at step
      rw [step.2.1, step.2.2]
      change (storage.val.set used.val value).take (used.val + 1) =
        storage.val.take used.val ++ [value]
      rw [List.take_succ_eq_append_getElem (by simpa using step.1),
        List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]

theorem AppendEvidence.frame {observer : Observer} {boundary : Boundary} {opportunity : Opportunity}
    {storage : Slice Fact} {used budget : Std.Usize} {out : AppendOutput}
    (evidence : AppendEvidence observer boundary opportunity storage used budget out)
    (index : ℕ) (other : used.val ≠ index) : out.2.val[index]? = storage.val[index]? := by
  have step := evidence.step.2
  cases fact : evidence.fact with
  | none => simp only [fact] at step; rw [step.2]
  | some value =>
      simp only [fact] at step
      rw [step.2.2]
      exact List.getElem?_set_ne other

def appendEvidence (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length)
    (out : AppendOutput)
    (accepted : State.normalize (Observer.append observer boundary opportunity storage used budget) =
      ok (.Ok out)) : AppendEvidence observer boundary opportunity storage used budget out := by
  have sound := append_success_step observer boundary opportunity storage used budget bound out
    ((State.normalize_success _ _ _).mp accepted)
  cases recorded : Observer.record observer boundary opportunity budget with
  | fail error => simp only [recorded] at sound
  | div => simp only [recorded] at sound
  | ok result =>
      cases result with
      | Err error => simp only [recorded] at sound
      | Ok result =>
          rcases result with ⟨fact, remaining⟩
          exact ⟨fact, remaining, recorded, by simpa only [recorded] using sound⟩

def appendWithEvidence (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length) :=
  Dependent.certifyType (AppendEvidence observer boundary opportunity storage used budget)
    (State.normalize (Observer.append observer boundary opportunity storage used budget))
    (appendEvidence observer boundary opportunity storage used budget bound)

theorem appendWithEvidence_erases (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length) :
    State.restore (Dependent.chain (appendWithEvidence observer boundary opportunity storage used budget bound)
      (fun p => ok (.Ok p.1))) =
        Observer.append observer boundary opportunity storage used budget :=
  State.certifyType_erases _ _ _

-- Evidence belongs to the returned storage, not an interchangeable buffer.
example (observer : Observer) (boundary : Boundary) (opportunity : Opportunity)
    (storage _other : Slice Fact) (used budget : Std.Usize) (out : AppendOutput)
    (_evidence : AppendEvidence observer boundary opportunity storage used budget out) : True := by
  fail_if_success
    have wrong : AppendEvidence observer boundary opportunity storage used budget (out.1, _other) := _evidence
  trivial

end ExactHistory.Observation

/-- info: 'ExactHistory.Observation.append_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.append_none

/-- info: 'ExactHistory.Observation.append_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.append_refusal

/-- info: 'ExactHistory.Observation.append_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.append_fail

/-- info: 'ExactHistory.Observation.append_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.append_div

/-- info: 'ExactHistory.Observation.append_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.append_capacity

/-- info: 'ExactHistory.Observation.append_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.append_some

/-- info: 'ExactHistory.Observation.append_success_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.append_success_step

/-- info: 'ExactHistory.Observation.AppendEvidence.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AppendEvidence.bounds

/-- info: 'ExactHistory.Observation.AppendEvidence.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AppendEvidence.prefix

/-- info: 'ExactHistory.Observation.AppendEvidence.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AppendEvidence.frame

/-- info: 'ExactHistory.Observation.appendWithEvidence_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.appendWithEvidence_erases

/-- info: 'ExactHistory.Observation.appendEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.appendEvidence

/-- info: 'ExactHistory.Observation.appendWithEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.appendWithEvidence

/-- info: 'ExactHistory.Observation.AppendEvidence.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AppendEvidence.returned
