import ExactHistory.ObservationStorage

namespace ExactHistory.Observation

open Aeneas Aeneas.Std Result WP exact_history observation
open MinervaExtract.ResultModel

abbrev PairsOutput := (core.result.Result (Std.Usize × Std.Usize) ObservationError) × Slice Fact

private abbrev pairsFrom (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget input : Std.Usize) :=
  Observer.pairs_loop observer.tables.outputs observer.tables.inputs observer.tables.events
    observer.tables.prerequisites observer.word boundary output storage used budget input

private theorem pairs_stop (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget input : Std.Usize)
    (stop : ¬input.val < observer.tables.inputs.val.length) :
    pairsFrom observer boundary output storage used budget input = ok (.Ok (used, budget), storage) := by
  have less : ¬input < Slice.len observer.tables.inputs := stop
  rw [pairsFrom, Observer.pairs_loop, loop]
  simp [Observer.pairs_loop.body, less]

private theorem pairs_step (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget input next : Std.Usize) (out : AppendOutput)
    (inside : input.val < observer.tables.inputs.val.length)
    (appended : Observer.append observer boundary (.Pair output input) storage used budget =
      ok (.Ok out.1, out.2))
    (advance : input + 1#usize = ok next) :
    pairsFrom observer boundary output storage used budget input =
      pairsFrom observer boundary output out.2 out.1.1 out.1.2 next := by
  have less : input < Slice.len observer.tables.inputs := inside
  rw [pairsFrom, Observer.pairs_loop, loop]
  simp only [Observer.pairs_loop.body, less, if_pos]
  simp [appended, core.result.Result.Insts.CoreOpsTry.branch, advance]
  rfl

private theorem pairs_refusal (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage after : Slice Fact) (used budget input : Std.Usize) (error : ObservationError)
    (inside : input.val < observer.tables.inputs.val.length)
    (refused : Observer.append observer boundary (.Pair output input) storage used budget =
      ok (.Err error, after)) :
    pairsFrom observer boundary output storage used budget input = ok (.Err error, after) := by
  have less : input < Slice.len observer.tables.inputs := inside
  rw [pairsFrom, Observer.pairs_loop, loop]
  simp only [Observer.pairs_loop.body, less, if_pos]
  simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

private theorem pairs_fail (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget input : Std.Usize) (error : Error)
    (inside : input.val < observer.tables.inputs.val.length)
    (failed : Observer.append observer boundary (.Pair output input) storage used budget = fail error) :
    pairsFrom observer boundary output storage used budget input = fail error := by
  have less : input < Slice.len observer.tables.inputs := inside
  rw [pairsFrom, Observer.pairs_loop, loop]
  simp [Observer.pairs_loop.body, less, failed]

private theorem pairs_div (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget input : Std.Usize)
    (inside : input.val < observer.tables.inputs.val.length)
    (diverged : Observer.append observer boundary (.Pair output input) storage used budget = div) :
    pairsFrom observer boundary output storage used budget input = div := by
  have less : input < Slice.len observer.tables.inputs := inside
  rw [pairsFrom, Observer.pairs_loop, loop]
  simp [Observer.pairs_loop.body, less, diverged]

private def nextInput (observer : Observer) (input : Std.Usize)
    (inside : input.val < observer.tables.inputs.val.length) : Std.Usize :=
  Std.Usize.ofNatCore (input.val + 1) (by
    have := observer.tables.inputs.length_ineq
    scalar_tac)

private theorem nextInput_val (observer : Observer) (input : Std.Usize)
    (inside : input.val < observer.tables.inputs.val.length) :
    (nextInput observer input inside).val = input.val + 1 := by
  simp [nextInput]

private theorem nextInput_add (observer : Observer) (input : Std.Usize)
    (inside : input.val < observer.tables.inputs.val.length) :
    input + 1#usize = ok (nextInput observer input inside) := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := input) (y := 1#usize) (by
      have := observer.tables.inputs.length_ineq
      scalar_tac))
  have equal : next = nextInput observer input inside := by
    apply UScalar.eq_of_val_eq
    simpa [nextInput_val] using value
  rwa [equal] at run

private theorem append_refusal_storage (observer : Observer) (boundary : Boundary)
    (opportunity : Opportunity) (storage after : Slice Fact) (used budget : Std.Usize)
    (error : ObservationError)
    (refused : Observer.append observer boundary opportunity storage used budget =
      ok (.Err error, after)) : after = storage := by
  cases recorded : Observer.record observer boundary opportunity budget with
  | fail e => rw [append_fail _ _ _ _ _ _ _ recorded] at refused; cases refused
  | div => rw [append_div _ _ _ _ _ _ recorded] at refused; cases refused
  | ok r =>
      cases r with
      | Err e =>
          rw [append_refusal _ _ _ _ _ _ _ recorded] at refused
          exact (congrArg Prod.snd (Result.ok.inj refused)).symm
      | Ok p =>
          rcases p with ⟨fact, rest⟩
          cases fact with
          | none => rw [append_none _ _ _ _ _ _ _ recorded] at refused; cases refused
          | some fact =>
              by_cases full : used = Slice.len storage
              · rw [append_capacity _ _ _ _ _ _ _ _ recorded full] at refused
                exact (congrArg Prod.snd (Result.ok.inj refused)).symm
              · simp only [Observer.append, recorded, bind_tc_ok,
                  core.result.Result.Insts.CoreOpsTry.branch, full, if_false] at refused
                cases updated : storage.update used fact <;>
                  simp [updated] at refused
                rename_i changed
                cases advanced : used + 1#usize <;> simp [advanced] at refused

/-- Every returned branch carries the exact successful append prefix and its stopping point. -/
inductive PairsEvidence (observer : Observer) (boundary : Boundary) (output : Std.Usize) :
    Slice Fact → Std.Usize → Std.Usize → Std.Usize → PairsOutput → Type
  | stop {storage used budget input} (finished : ¬input.val < observer.tables.inputs.val.length) :
      PairsEvidence observer boundary output storage used budget input (.Ok (used, budget), storage)
  | refused {storage used budget input} (error : ObservationError)
      (inside : input.val < observer.tables.inputs.val.length)
      (run : Observer.append observer boundary (.Pair output input) storage used budget =
        ok (.Err error, storage)) :
      PairsEvidence observer boundary output storage used budget input (.Err error, storage)
  | step {storage used budget input next middle out}
      (inside : input.val < observer.tables.inputs.val.length)
      (advance : next.val = input.val + 1)
      (appended : AppendEvidence observer boundary (.Pair output input) storage used budget middle)
      (tail : PairsEvidence observer boundary output middle.2 middle.1.1 middle.1.2 next out) :
      PairsEvidence observer boundary output storage used budget input out

def pairsLoopEvidence (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget input : Std.Usize) (bound : used.val ≤ storage.val.length)
    (out : PairsOutput)
    (returned : Observer.pairs_loop observer.tables.outputs observer.tables.inputs
      observer.tables.events observer.tables.prerequisites observer.word boundary output
      storage used budget input = ok out) :
    PairsEvidence observer boundary output storage used budget input out := by
  change pairsFrom observer boundary output storage used budget input = ok out at returned
  by_cases inside : input.val < observer.tables.inputs.val.length
  · cases appended : Observer.append observer boundary (.Pair output input) storage used budget with
    | fail error => rw [pairs_fail _ _ _ _ _ _ _ _ inside appended] at returned; cases returned
    | div => rw [pairs_div _ _ _ _ _ _ _ inside appended] at returned; cases returned
    | ok result =>
        rcases result with ⟨result, after⟩
        cases result with
        | Err error =>
            have same := append_refusal_storage _ _ _ _ _ _ _ _ appended
            subst after
            rw [pairs_refusal _ _ _ _ _ _ _ _ _ inside appended] at returned
            cases returned
            exact .refused error inside appended
        | Ok counters =>
            let evidence := appendEvidence observer boundary (.Pair output input) storage used budget bound
              (counters, after) ((State.normalize_success _ _ _).mpr appended)
            rw [pairs_step observer boundary output storage used budget input
              (nextInput observer input inside) (counters, after) inside appended
              (nextInput_add _ _ inside)] at returned
            exact .step inside (nextInput_val _ _ inside) evidence
              (pairsLoopEvidence observer boundary output after counters.1 counters.2
                (nextInput observer input inside) (evidence.bounds bound).1 out returned)
  · rw [pairs_stop _ _ _ _ _ _ _ inside] at returned
    cases returned
    exact .stop inside
termination_by observer.tables.inputs.val.length - input.val
decreasing_by rw [nextInput_val]; omega

theorem PairsEvidence.returned {observer : Observer} {boundary : Boundary} {output : Std.Usize}
    {storage : Slice Fact} {used budget input : Std.Usize} {out : PairsOutput}
    (evidence : PairsEvidence observer boundary output storage used budget input out) :
    Observer.pairs_loop observer.tables.outputs observer.tables.inputs observer.tables.events
      observer.tables.prerequisites observer.word boundary output storage used budget input = ok out := by
  induction evidence with
  | stop finished => exact pairs_stop _ _ _ _ _ _ _ finished
  | refused error inside run => exact pairs_refusal _ _ _ _ _ _ _ _ _ inside run
  | @step storage used budget input next middle out inside advance appended tail ih =>
      have next_eq : next = nextInput observer input inside :=
        UScalar.eq_of_val_eq (advance.trans (nextInput_val _ _ inside).symm)
      change pairsFrom observer boundary output storage used budget input = ok out
      rw [pairs_step observer boundary output storage used budget input next middle inside appended.returned
        (by rw [next_eq]; exact nextInput_add _ _ inside)]
      exact ih

namespace PairsEvidence

variable {observer : Observer} {boundary : Boundary} {output : Std.Usize}
  {storage : Slice Fact} {used budget input : Std.Usize} {out : PairsOutput}

def facts {storage : Slice Fact} {used budget input : Std.Usize} {out : PairsOutput} :
    PairsEvidence observer boundary output storage used budget input out → List Fact
  | .stop _ => []
  | .refused _ _ _ => []
  | .step _ _ appended tail => appended.fact.toList ++ tail.facts

/-- On refusal, this is the used count before the refusing append. -/
def finalUsed {storage : Slice Fact} {used budget input : Std.Usize} {out : PairsOutput} :
    PairsEvidence observer boundary output storage used budget input out → Std.Usize
  | .stop (used := used) _ => used
  | .refused (used := used) _ _ _ => used
  | .step _ _ _ tail => tail.finalUsed

/-- On refusal, this is the budget passed into the refusing append. -/
def finalBudget {storage : Slice Fact} {used budget input : Std.Usize} {out : PairsOutput} :
    PairsEvidence observer boundary output storage used budget input out → Std.Usize
  | .stop (budget := budget) _ => budget
  | .refused (budget := budget) _ _ _ => budget
  | .step _ _ _ tail => tail.finalBudget

def finalInput {storage : Slice Fact} {used budget input : Std.Usize} {out : PairsOutput} :
    PairsEvidence observer boundary output storage used budget input out → Std.Usize
  | .stop (input := input) _ => input
  | .refused (input := input) _ _ _ => input
  | .step _ _ _ tail => tail.finalInput

theorem emitted_prefix (evidence : PairsEvidence observer boundary output storage used budget input out) :
    out.2.val.take evidence.finalUsed.val = storage.val.take used.val ++ evidence.facts := by
  induction evidence with
  | stop _ => simp [finalUsed, facts]
  | refused _ _ _ => simp [finalUsed, facts]
  | step _ _ appended _ ih =>
      simpa [finalUsed, facts, appended.prefix, List.append_assoc] using ih

theorem bounds (evidence : PairsEvidence observer boundary output storage used budget input out)
    (bound : used.val ≤ storage.val.length) :
    evidence.finalUsed.val ≤ out.2.val.length ∧ out.2.val.length = storage.val.length := by
  induction evidence with
  | stop _ => exact ⟨bound, rfl⟩
  | refused _ _ _ => exact ⟨bound, rfl⟩
  | step _ _ appended _ ih =>
      have middle := appended.bounds bound
      have last := ih middle.1
      exact ⟨last.1, last.2.trans middle.2⟩

theorem stopping (evidence : PairsEvidence observer boundary output storage used budget input out) :
    match out.1 with
    | .Ok counters => counters = (evidence.finalUsed, evidence.finalBudget) ∧
        ¬evidence.finalInput.val < observer.tables.inputs.val.length
    | .Err error => evidence.finalInput.val < observer.tables.inputs.val.length ∧
        Observer.append observer boundary (.Pair output evidence.finalInput)
          out.2 evidence.finalUsed evidence.finalBudget = ok (.Err error, out.2) := by
  induction evidence with
  | stop finished => exact ⟨rfl, finished⟩
  | refused error inside run => exact ⟨inside, run⟩
  | step _ _ _ _ ih => exact ih

theorem used_count (evidence : PairsEvidence observer boundary output storage used budget input out) :
    evidence.finalUsed.val = used.val + evidence.facts.length := by
  induction evidence with
  | stop _ => simp [finalUsed, facts]
  | refused _ _ _ => simp [finalUsed, facts]
  | step _ _ appended _ ih =>
      have step := appended.step.2
      cases fact : appended.fact with
      | none =>
          simp only [fact] at step
          simpa [finalUsed, facts, fact, step.1] using ih
      | some value =>
          simp only [fact] at step
          simpa [finalUsed, facts, fact, step.2.1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem frame (evidence : PairsEvidence observer boundary output storage used budget input out)
    (index : ℕ) (outside : index < used.val ∨ evidence.finalUsed.val ≤ index) :
    out.2.val[index]? = storage.val[index]? := by
  induction evidence with
  | stop _ => rfl
  | refused _ _ _ => rfl
  | @step storage used budget input next middle out inside advance appended tail ih =>
      have step := appended.step.2
      cases fact : appended.fact with
      | none =>
          simp only [fact] at step
          have h := ih (by simpa [finalUsed, step.1] using outside)
          simpa [step.2] using h
      | some value =>
          simp only [fact] at step
          have monotone : middle.1.1.val ≤ tail.finalUsed.val := by rw [tail.used_count]; omega
          have other : used.val ≠ index := by
            change index < used.val ∨ tail.finalUsed.val ≤ index at outside
            rw [step.2.1] at monotone
            omega
          exact (ih (by
            change index < used.val ∨ tail.finalUsed.val ≤ index at outside
            rw [step.2.1]
            omega)).trans (appended.frame index other)

theorem input_range (evidence : PairsEvidence observer boundary output storage used budget input out)
    (bound : input.val ≤ observer.tables.inputs.val.length) :
    input.val ≤ evidence.finalInput.val ∧
      evidence.finalInput.val ≤ observer.tables.inputs.val.length := by
  induction evidence with
  | stop _ => exact ⟨Nat.le_refl _, bound⟩
  | refused _ _ _ => exact ⟨Nat.le_refl _, bound⟩
  | step inside advance _ _ ih =>
      have last := ih (by omega)
      dsimp only [finalInput]
      exact ⟨by omega, last.2⟩

end PairsEvidence

def pairsWithEvidence (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length) :
    Result (Σ out, PairsEvidence observer boundary output storage used budget 0#usize out) :=
  match returned : Observer.pairs observer boundary output storage used budget with
  | .ok out => ok ⟨out, pairsLoopEvidence observer boundary output storage used budget 0#usize
      bound out returned⟩
  | .fail error => fail error
  | .div => div

theorem pairsWithEvidence_erases (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length) :
    (do let certified ← pairsWithEvidence observer boundary output storage used budget bound
        ok certified.1) = Observer.pairs observer boundary output storage used budget := by
  unfold pairsWithEvidence
  split <;> simp_all

theorem pairsWithEvidence_returned (observer : Observer) (boundary : Boundary) (output : Std.Usize)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length)
    (out : PairsOutput) :
    Observer.pairs observer boundary output storage used budget = ok out ↔
      ∃ evidence, pairsWithEvidence observer boundary output storage used budget bound =
        ok ⟨out, evidence⟩ := by
  constructor
  · intro returned
    unfold pairsWithEvidence
    split <;> simp_all
    subst out
    exact ⟨_, HEq.rfl⟩
  · rintro ⟨evidence, certified⟩
    have erased := pairsWithEvidence_erases observer boundary output storage used budget bound
    rw [certified] at erased
    exact erased.symm

-- Returned counters, branch, and storage are indices, not replaceable annotations.
example {observer : Observer} {boundary : Boundary} {output : Std.Usize}
    {storage _other : Slice Fact} {used budget input : Std.Usize} {out : PairsOutput}
    (_evidence : PairsEvidence observer boundary output storage used budget input out) : True := by
  fail_if_success
    have wrong : PairsEvidence observer boundary output storage used budget input (out.1, _other) := _evidence
  trivial

end ExactHistory.Observation

/-- info: 'ExactHistory.Observation.PairsEvidence.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsEvidence.returned

/-- info: 'ExactHistory.Observation.PairsEvidence.emitted_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsEvidence.emitted_prefix

/-- info: 'ExactHistory.Observation.PairsEvidence.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsEvidence.bounds

/-- info: 'ExactHistory.Observation.PairsEvidence.stopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsEvidence.stopping

/-- info: 'ExactHistory.Observation.PairsEvidence.used_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsEvidence.used_count

/-- info: 'ExactHistory.Observation.PairsEvidence.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsEvidence.frame

/-- info: 'ExactHistory.Observation.PairsEvidence.input_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.PairsEvidence.input_range

/-- info: 'ExactHistory.Observation.pairsWithEvidence_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.pairsWithEvidence_erases

/-- info: 'ExactHistory.Observation.pairsWithEvidence_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.pairsWithEvidence_returned

/-- info: 'ExactHistory.Observation.pairsLoopEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.pairsLoopEvidence

/-- info: 'ExactHistory.Observation.pairsWithEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.pairsWithEvidence
