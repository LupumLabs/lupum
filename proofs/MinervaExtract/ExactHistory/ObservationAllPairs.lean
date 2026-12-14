import ExactHistory.ObservationPairs

namespace ExactHistory.Observation

open Aeneas Aeneas.Std Result WP exact_history observation

private abbrev allPairsFrom (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used budget output : Std.Usize) :=
  Observer.all_pairs_loop observer.tables.outputs observer.tables.inputs observer.tables.events
    observer.tables.prerequisites observer.word boundary storage used budget output

private theorem allPairs_stop (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used budget output : Std.Usize)
    (stop : ¬output.val < observer.tables.outputs.val.length) :
    allPairsFrom observer boundary storage used budget output = ok (.Ok (used, budget), storage) := by
  have less : ¬output < Slice.len observer.tables.outputs := stop
  rw [allPairsFrom, Observer.all_pairs_loop, loop]
  simp [Observer.all_pairs_loop.body, less]

private theorem allPairs_budget_refusal (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used output : Std.Usize)
    (inside : output.val < observer.tables.outputs.val.length) :
    allPairsFrom observer boundary storage used 0#usize output = ok (.Err .WorkBudget, storage) := by
  have less : output < Slice.len observer.tables.outputs := inside
  rw [allPairsFrom, Observer.all_pairs_loop, loop]
  simp [Observer.all_pairs_loop.body, less]

private def nextOutput (observer : Observer) (output : Std.Usize)
    (inside : output.val < observer.tables.outputs.val.length) : Std.Usize :=
  Std.Usize.ofNatCore (output.val + 1) (by
    have := observer.tables.outputs.length_ineq
    scalar_tac)

private theorem nextOutput_val (observer : Observer) (output : Std.Usize)
    (inside : output.val < observer.tables.outputs.val.length) :
    (nextOutput observer output inside).val = output.val + 1 := by simp [nextOutput]

private theorem nextOutput_add (observer : Observer) (output : Std.Usize)
    (inside : output.val < observer.tables.outputs.val.length) :
    output + 1#usize = ok (nextOutput observer output inside) := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := output) (y := 1#usize) (by
      have := observer.tables.outputs.length_ineq
      scalar_tac))
  have equal : next = nextOutput observer output inside := by
    apply UScalar.eq_of_val_eq
    simpa [nextOutput_val] using value
  rwa [equal] at run

private def chargedBudget (budget : Std.Usize) : Std.Usize :=
  Std.Usize.ofNatCore (budget.val - 1) (by have := budget.hmax; scalar_tac)

private theorem chargedBudget_val (budget : Std.Usize) (positive : budget ≠ 0#usize) :
    (chargedBudget budget).val + 1 = budget.val := by
  have nonzero : budget.val ≠ 0 := by
    intro h
    exact positive (UScalar.eq_of_val_eq h)
  change (budget.val - 1) + 1 = budget.val
  omega

private theorem charge_sub (budget rest : Std.Usize) (charge : rest.val + 1 = budget.val) :
    budget - 1#usize = ok rest := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac))
  have equal : next = rest := UScalar.eq_of_val_eq (by scalar_tac)
  rwa [equal] at run

private theorem allPairs_step (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used budget output rest next : Std.Usize)
    (inside : output.val < observer.tables.outputs.val.length)
    (charge : rest.val + 1 = budget.val) (advance : next.val = output.val + 1) :
    allPairsFrom observer boundary storage used budget output = (do
      let (result, after) ← Observer.pairs observer boundary output storage used rest
      match result with
      | .Err error => ok (.Err error, after)
      | .Ok counters => allPairsFrom observer boundary after counters.1 counters.2 next) := by
  have less : output < Slice.len observer.tables.outputs := inside
  have nonzero : budget ≠ 0#usize := by intro h; subst budget; scalar_tac
  have next_eq : next = nextOutput observer output inside :=
    UScalar.eq_of_val_eq (advance.trans (nextOutput_val _ _ inside).symm)
  have addition : output + 1#usize = ok next := by
    rw [next_eq]
    exact nextOutput_add _ _ inside
  rw [allPairsFrom, Observer.all_pairs_loop, loop]
  simp only [Observer.all_pairs_loop.body, less, if_pos, nonzero, if_false, charge_sub _ _ charge,
    bind_tc_ok]
  cases run : Observer.pairs observer boundary output storage used rest with
  | fail _ => simp
  | div => simp
  | ok result =>
      rcases result with ⟨result, after⟩
      cases result <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch, addition,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      rfl

/-- Every charged output owns a complete pair trace or the actual refusing pair trace. -/
inductive AllPairsEvidence (observer : Observer) (boundary : Boundary) :
    Slice Fact → Std.Usize → Std.Usize → Std.Usize → PairsOutput → Type
  | stop {storage used budget output} (finished : ¬output.val < observer.tables.outputs.val.length) :
      AllPairsEvidence observer boundary storage used budget output (.Ok (used, budget), storage)
  | budgetRefused {storage used output} (inside : output.val < observer.tables.outputs.val.length) :
      AllPairsEvidence observer boundary storage used 0#usize output (.Err .WorkBudget, storage)
  | refused {storage used budget output rest error after}
      (inside : output.val < observer.tables.outputs.val.length)
      (charge : rest.val + 1 = budget.val)
      (pairs : PairsEvidence observer boundary output storage used rest 0#usize (.Err error, after)) :
      AllPairsEvidence observer boundary storage used budget output (.Err error, after)
  | step {storage used budget output rest next} {middle : AppendOutput} {out : PairsOutput}
      (inside : output.val < observer.tables.outputs.val.length)
      (charge : rest.val + 1 = budget.val) (advance : next.val = output.val + 1)
      (pairs : PairsEvidence observer boundary output storage used rest 0#usize (.Ok middle.1, middle.2))
      (tail : AllPairsEvidence observer boundary middle.2 middle.1.1 middle.1.2 next out) :
      AllPairsEvidence observer boundary storage used budget output out

def allPairsLoopEvidence (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used budget output : Std.Usize) (bound : used.val ≤ storage.val.length)
    (out : PairsOutput)
    (returned : Observer.all_pairs_loop observer.tables.outputs observer.tables.inputs
      observer.tables.events observer.tables.prerequisites observer.word boundary
      storage used budget output = ok out) :
    AllPairsEvidence observer boundary storage used budget output out := by
  change allPairsFrom observer boundary storage used budget output = ok out at returned
  by_cases inside : output.val < observer.tables.outputs.val.length
  · by_cases exhausted : budget = 0#usize
    · subst budget
      rw [allPairs_budget_refusal _ _ _ _ _ inside] at returned
      cases returned
      exact .budgetRefused inside
    · rw [allPairs_step _ _ _ _ _ _ (chargedBudget budget) (nextOutput observer output inside)
        inside (chargedBudget_val _ exhausted) (nextOutput_val _ _ inside)] at returned
      cases paired : Observer.pairs observer boundary output storage used (chargedBudget budget) with
      | fail error => simp [paired] at returned
      | div => simp [paired] at returned
      | ok result =>
          rcases result with ⟨result, after⟩
          let evidence := pairsLoopEvidence observer boundary output storage used (chargedBudget budget)
            0#usize bound (result, after) paired
          cases result with
          | Err error =>
              simp only [paired, bind_tc_ok] at returned
              cases returned
              exact .refused inside (chargedBudget_val _ exhausted) evidence
          | Ok counters =>
              simp only [paired, bind_tc_ok] at returned
              have counters_eq := evidence.stopping.1
              have used_eq : counters.1 = evidence.finalUsed := congrArg Prod.fst counters_eq
              exact .step (middle := (counters, after)) inside (chargedBudget_val _ exhausted) (nextOutput_val _ _ inside) evidence
                (allPairsLoopEvidence observer boundary after counters.1 counters.2
                  (nextOutput observer output inside)
                  (by rw [used_eq]; exact (evidence.bounds bound).1) out returned)
  · rw [allPairs_stop _ _ _ _ _ _ inside] at returned
    cases returned
    exact .stop inside
termination_by observer.tables.outputs.val.length - output.val
decreasing_by rw [nextOutput_val]; omega

theorem AllPairsEvidence.returned {observer : Observer} {boundary : Boundary}
    {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput}
    (evidence : AllPairsEvidence observer boundary storage used budget output out) :
    Observer.all_pairs_loop observer.tables.outputs observer.tables.inputs observer.tables.events
      observer.tables.prerequisites observer.word boundary storage used budget output = ok out := by
  change allPairsFrom observer boundary storage used budget output = ok out
  induction evidence with
  | stop finished => exact allPairs_stop _ _ _ _ _ _ finished
  | budgetRefused inside => exact allPairs_budget_refusal _ _ _ _ _ inside
  | refused inside charge pairs =>
      rw [allPairs_step _ _ _ _ _ _ _ _ inside charge (nextOutput_val _ _ inside)]
      have run : Observer.pairs _ _ _ _ _ _ = ok _ := pairs.returned
      simp [run]
  | step inside charge advance pairs tail ih =>
      rw [allPairs_step _ _ _ _ _ _ _ _ inside charge advance]
      have run : Observer.pairs _ _ _ _ _ _ = ok _ := pairs.returned
      simpa [run] using ih

namespace AllPairsEvidence

variable {observer : Observer} {boundary : Boundary}
  {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput}

def facts {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput} :
    AllPairsEvidence observer boundary storage used budget output out → List Fact
  | .stop _ => []
  | .budgetRefused _ => []
  | .refused _ _ pairs => pairs.facts
  | .step _ _ _ pairs tail => pairs.facts ++ tail.facts

/-- Refusal retains the used count before the refusing append or outer precharge. -/
def finalUsed {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput} :
    AllPairsEvidence observer boundary storage used budget output out → Std.Usize
  | .stop (used := used) _ => used
  | .budgetRefused (used := used) _ => used
  | .refused _ _ pairs => pairs.finalUsed
  | .step _ _ _ _ tail => tail.finalUsed

/-- An inner refusal exposes the budget before its refusing append, not a returned counter. -/
def finalBudget {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput} :
    AllPairsEvidence observer boundary storage used budget output out → Std.Usize
  | .stop (budget := budget) _ => budget
  | .budgetRefused _ => 0#usize
  | .refused _ _ pairs => pairs.finalBudget
  | .step _ _ _ _ tail => tail.finalBudget

def finalOutput {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput} :
    AllPairsEvidence observer boundary storage used budget output out → Std.Usize
  | .stop (output := output) _ => output
  | .budgetRefused (output := output) _ => output
  | .refused (output := output) _ _ _ => output
  | .step _ _ _ _ tail => tail.finalOutput

/-- Counts outer precharges only; pair-internal work remains in the child traces. -/
def outerCharges {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput} :
    AllPairsEvidence observer boundary storage used budget output out → Nat
  | .stop _ => 0
  | .budgetRefused _ => 0
  | .refused _ _ _ => 1
  | .step _ _ _ _ tail => 1 + tail.outerCharges

def chargedOutputs {storage : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput} :
    AllPairsEvidence observer boundary storage used budget output out → List Std.Usize
  | .stop _ => []
  | .budgetRefused _ => []
  | .refused (output := output) _ _ _ => [output]
  | .step (output := output) _ _ _ _ tail => output :: tail.chargedOutputs

theorem outer_charges_eq_length (evidence : AllPairsEvidence observer boundary storage used budget output out) :
    evidence.outerCharges = evidence.chargedOutputs.length := by
  induction evidence <;> simp_all [outerCharges, chargedOutputs, Nat.add_comm]

theorem charged_outputs (evidence : AllPairsEvidence observer boundary storage used budget output out) :
    evidence.chargedOutputs.map UScalar.val = List.range' output.val evidence.outerCharges := by
  induction evidence with
  | stop _ => rfl
  | budgetRefused _ => rfl
  | refused _ _ _ => simp [chargedOutputs, outerCharges]
  | @step storage used budget output rest next middle out _ _ advance _ tail ih =>
      change output.val :: _ = List.range' output.val (1 + tail.outerCharges)
      rw [Nat.add_comm 1, List.range'_succ, ih, advance]

theorem stopping (evidence : AllPairsEvidence observer boundary storage used budget output out) :
    match out.1 with
    | .Ok counters => counters = (evidence.finalUsed, evidence.finalBudget) ∧
        ¬evidence.finalOutput.val < observer.tables.outputs.val.length
    | .Err _ => evidence.finalOutput.val < observer.tables.outputs.val.length := by
  induction evidence with
  | stop finished => exact ⟨rfl, finished⟩
  | budgetRefused inside => exact inside
  | refused inside _ _ => exact inside
  | step _ _ _ _ _ ih => exact ih

theorem emitted_prefix (evidence : AllPairsEvidence observer boundary storage used budget output out) :
    out.2.val.take evidence.finalUsed.val = storage.val.take used.val ++ evidence.facts := by
  induction evidence with
  | stop _ => simp [finalUsed, facts]
  | budgetRefused _ => simp [finalUsed, facts]
  | refused _ _ pairs => exact pairs.emitted_prefix
  | @step storage used budget output rest next middle out _ _ _ pairs tail ih =>
      have counters := pairs.stopping.1
      have used_eq : middle.1.1 = pairs.finalUsed := congrArg Prod.fst counters
      simpa [finalUsed, facts, used_eq, pairs.emitted_prefix, List.append_assoc] using ih

theorem bounds (evidence : AllPairsEvidence observer boundary storage used budget output out)
    (bound : used.val ≤ storage.val.length) :
    evidence.finalUsed.val ≤ out.2.val.length ∧ out.2.val.length = storage.val.length := by
  induction evidence with
  | stop _ => exact ⟨bound, rfl⟩
  | budgetRefused _ => exact ⟨bound, rfl⟩
  | refused _ _ pairs => exact pairs.bounds bound
  | @step storage used budget output rest next middle out _ _ _ pairs tail ih =>
      have counters := pairs.stopping.1
      have used_eq : middle.1.1 = pairs.finalUsed := congrArg Prod.fst counters
      have mid := pairs.bounds bound
      have last := ih (by rw [used_eq]; exact mid.1)
      exact ⟨last.1, last.2.trans mid.2⟩

theorem used_count (evidence : AllPairsEvidence observer boundary storage used budget output out) :
    evidence.finalUsed.val = used.val + evidence.facts.length := by
  induction evidence with
  | stop _ => simp [finalUsed, facts]
  | budgetRefused _ => simp [finalUsed, facts]
  | refused _ _ pairs => exact pairs.used_count
  | @step storage used budget output rest next middle out _ _ _ pairs tail ih =>
      have counters := pairs.stopping.1
      have used_eq : middle.1.1 = pairs.finalUsed := congrArg Prod.fst counters
      simpa [finalUsed, facts, used_eq, pairs.used_count, Nat.add_assoc] using ih

theorem frame (evidence : AllPairsEvidence observer boundary storage used budget output out)
    (index : Nat) (outside : index < used.val ∨ evidence.finalUsed.val ≤ index) :
    out.2.val[index]? = storage.val[index]? := by
  induction evidence with
  | stop _ => rfl
  | budgetRefused _ => rfl
  | refused _ _ pairs => exact pairs.frame index outside
  | @step storage used budget output rest next middle out _ _ _ pairs tail ih =>
      have counters := pairs.stopping.1
      have used_eq : middle.1.1 = pairs.finalUsed := congrArg Prod.fst counters
      have before := pairs.used_count
      have after := tail.used_count
      change index < used.val ∨ tail.finalUsed.val ≤ index at outside
      have monotone : used.val ≤ middle.1.1.val := by rw [used_eq, before]; omega
      have tail_outside : index < middle.1.1.val ∨ tail.finalUsed.val ≤ index := by omega
      have pair_outside : index < used.val ∨ pairs.finalUsed.val ≤ index := by
        rw [← used_eq]
        omega
      exact (ih tail_outside).trans (pairs.frame index pair_outside)

theorem output_range (evidence : AllPairsEvidence observer boundary storage used budget output out)
    (bound : output.val ≤ observer.tables.outputs.val.length) :
    output.val ≤ evidence.finalOutput.val ∧
      evidence.finalOutput.val ≤ observer.tables.outputs.val.length := by
  induction evidence with
  | stop _ => exact ⟨Nat.le_refl _, bound⟩
  | budgetRefused _ => exact ⟨Nat.le_refl _, bound⟩
  | refused _ _ _ => exact ⟨Nat.le_refl _, bound⟩
  | step inside _ advance _ _ ih =>
      have last := ih (by omega)
      exact ⟨by dsimp only [finalOutput]; omega, last.2⟩

theorem completed_outer_charges (evidence : AllPairsEvidence observer boundary storage used budget output out) :
    match out.1 with
    | .Ok _ => output.val + evidence.outerCharges = evidence.finalOutput.val
    | .Err _ => True := by
  induction evidence with
  | stop _ => simp [outerCharges, finalOutput]
  | budgetRefused _ => trivial
  | refused _ _ _ => trivial
  | @step storage used budget output rest next middle out _ _ advance _ _ ih =>
      cases result : out.1 with
      | Err _ => trivial
      | Ok _ =>
          simp only [result] at ih
          simp only [outerCharges, finalOutput]
          omega

end AllPairsEvidence

def allPairsWithEvidence (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length) :
    Result (Σ out, AllPairsEvidence observer boundary storage used budget 0#usize out) :=
  match returned : Observer.all_pairs observer boundary storage used budget with
  | .ok out => ok ⟨out, allPairsLoopEvidence observer boundary storage used budget 0#usize
      bound out returned⟩
  | .fail error => fail error
  | .div => div

theorem allPairsWithEvidence_erases (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length) :
    (do let certified ← allPairsWithEvidence observer boundary storage used budget bound
        ok certified.1) = Observer.all_pairs observer boundary storage used budget := by
  unfold allPairsWithEvidence
  split <;> simp_all

theorem allPairsWithEvidence_returned (observer : Observer) (boundary : Boundary)
    (storage : Slice Fact) (used budget : Std.Usize) (bound : used.val ≤ storage.val.length)
    (out : PairsOutput) :
    Observer.all_pairs observer boundary storage used budget = ok out ↔
      ∃ evidence, allPairsWithEvidence observer boundary storage used budget bound =
        ok ⟨out, evidence⟩ := by
  constructor
  · intro returned
    unfold allPairsWithEvidence
    split <;> simp_all
    subst out
    exact ⟨_, HEq.rfl⟩
  · rintro ⟨evidence, certified⟩
    have erased := allPairsWithEvidence_erases observer boundary storage used budget bound
    rw [certified] at erased
    exact erased.symm

example {observer : Observer} {boundary : Boundary}
    {storage _other : Slice Fact} {used budget output : Std.Usize} {out : PairsOutput}
    (_evidence : AllPairsEvidence observer boundary storage used budget output out) : True := by
  fail_if_success
    have wrong : AllPairsEvidence observer boundary storage used budget output (out.1, _other) := _evidence
  trivial

end ExactHistory.Observation

/-- info: 'ExactHistory.Observation.allPairsLoopEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.allPairsLoopEvidence

/-- info: 'ExactHistory.Observation.AllPairsEvidence.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.returned

/-- info: 'ExactHistory.Observation.AllPairsEvidence.facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.facts

/-- info: 'ExactHistory.Observation.AllPairsEvidence.finalUsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.finalUsed

/-- info: 'ExactHistory.Observation.AllPairsEvidence.finalBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.finalBudget

/-- info: 'ExactHistory.Observation.AllPairsEvidence.finalOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.finalOutput

/-- info: 'ExactHistory.Observation.AllPairsEvidence.outerCharges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.outerCharges

/-- info: 'ExactHistory.Observation.AllPairsEvidence.chargedOutputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.chargedOutputs

/-- info: 'ExactHistory.Observation.AllPairsEvidence.outer_charges_eq_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.outer_charges_eq_length

/-- info: 'ExactHistory.Observation.AllPairsEvidence.charged_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.charged_outputs

/-- info: 'ExactHistory.Observation.AllPairsEvidence.stopping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.stopping

/-- info: 'ExactHistory.Observation.AllPairsEvidence.emitted_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.emitted_prefix

/-- info: 'ExactHistory.Observation.AllPairsEvidence.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.bounds

/-- info: 'ExactHistory.Observation.AllPairsEvidence.used_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.used_count

/-- info: 'ExactHistory.Observation.AllPairsEvidence.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.frame

/-- info: 'ExactHistory.Observation.AllPairsEvidence.output_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.output_range

/-- info: 'ExactHistory.Observation.AllPairsEvidence.completed_outer_charges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.AllPairsEvidence.completed_outer_charges

/-- info: 'ExactHistory.Observation.allPairsWithEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.allPairsWithEvidence

/-- info: 'ExactHistory.Observation.allPairsWithEvidence_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.allPairsWithEvidence_erases

/-- info: 'ExactHistory.Observation.allPairsWithEvidence_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Observation.allPairsWithEvidence_returned
