import Minerva.Verification.Intuit.SymbolicForcing.Representation
import Minerva.Verification.Intuit.SymbolicForcing.Gcd

/-! The sorted retained demand sequence determines the modulus and Euclidean charge. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.Demands

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def value (demands : Slice Std.Usize) (index : Nat) : Nat :=
  (demands.val.getD index (0#usize)).val

def modulus (demands : Slice Std.Usize) (stop : Nat) : Nat :=
  ((demands.val.take stop).map (fun demand => demand.val)).toFinset.gcd id

def work (demands : Slice Std.Usize) : Nat → Nat
  | 0 => 0
  | stop + 1 => work demands stop + 1 + Gcd.steps (modulus demands stop) (value demands stop)

def Prefix (demands : Slice Std.Usize) (stop : Nat) : Prop :=
  ∀ index : Fin demands.val.length, index.val < stop →
    0 < value demands index.val ∧
      ∀ earlier : Fin demands.val.length, earlier.val < index.val →
        value demands earlier.val < value demands index.val

def Step (demands : Slice Std.Usize) (index : Nat) : Prop :=
  0 < value demands index ∧ (index = 0 ∨ value demands (index - 1) < value demands index)

def Outcome (demands : Slice Std.Usize) (budget : error.Budget)
    (result : core.result.Result (Std.Usize × error.Budget) symbolic.error.SymbolicError) : Prop :=
  match result with
  | .Ok pair => Prefix demands demands.val.length ∧
      pair.1.val = modulus demands demands.val.length ∧
      pair.2.remaining.val + work demands demands.val.length = budget.remaining.val
  | .Err (.Rejected (.ZeroDemand index)) => index.val < demands.val.length ∧
      Prefix demands index.val ∧ value demands index.val = 0 ∧
      work demands index.val + 1 ≤ budget.remaining.val
  | .Err (.Rejected (.DemandOrder index)) => index.val < demands.val.length ∧
      Prefix demands index.val ∧ 0 < value demands index.val ∧ 0 < index.val ∧
      value demands index.val ≤ value demands (index.val - 1) ∧
      work demands index.val + 1 ≤ budget.remaining.val
  | .Err (.Refused (.Budget .Work)) => ∃ index : Fin demands.val.length,
      Prefix demands index.val ∧
        (work demands index.val = budget.remaining.val ∨
          Step demands index.val ∧ work demands index.val < budget.remaining.val ∧
            budget.remaining.val < work demands (index.val + 1))
  | .Err _ => False

theorem modulus_succ (demands : Slice Std.Usize) (stop : Nat)
    (bound : stop < demands.val.length) :
    modulus demands (stop + 1) = Nat.gcd (modulus demands stop) (value demands stop) := by
  simp only [modulus, value, List.take_succ_eq_append_getElem bound, List.map_append,
    List.toFinset_append, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.insert_empty, Finset.gcd_union, Finset.gcd_singleton, id_eq, normalize_eq]
  simp only [List.getD, List.getElem?_eq_getElem bound, Option.getD_some]
  rfl

theorem prefix_succ (demands : Slice Std.Usize) (index : Fin demands.val.length)
    (prior : Prefix demands index.val) (step : Step demands index.val) :
    Prefix demands (index.val + 1) := by
  intro next before
  by_cases old : next.val < index.val
  · exact prior next old
  · have same : next.val = index.val := by omega
    rw [same]
    refine ⟨step.1, ?_⟩
    intro earlier bound
    rcases step.2 with zero | ordered
    · omega
    · have previousBound : index.val - 1 < demands.val.length := by omega
      let previous : Fin demands.val.length := ⟨index.val - 1, previousBound⟩
      have previousPrior := prior previous (by dsimp [previous]; omega)
      by_cases strictlyBefore : earlier.val < previous.val
      · exact lt_trans (previousPrior.2 earlier strictlyBefore) ordered
      · have samePrevious : earlier.val = index.val - 1 := by dsimp [previous] at strictlyBefore; omega
        simpa only [samePrevious] using ordered

theorem prefix_properties (demands : Slice Std.Usize)
    (prefixProof : Prefix demands demands.val.length) :
    (∀ demand ∈ demands.val, 0 < demand.val) ∧
      demands.val.Pairwise (fun left right => left.val < right.val) := by
  constructor
  · intro demand member
    obtain ⟨index, bound, atIndex⟩ := List.mem_iff_getElem.mp member
    have positive := (prefixProof ⟨index, bound⟩ bound).1
    simpa [value, List.getD, bound, atIndex] using positive
  · rw [List.pairwise_iff_getElem]
    intro earlier later earlierBound laterBound ordered
    have order := (prefixProof ⟨later, laterBound⟩ laterBound).2 ⟨earlier, earlierBound⟩ ordered
    simpa [value, List.getD, earlierBound, laterBound] using order

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem check (values : Slice Std.Usize) (budget : error.Budget) :
    ∃ result, symbolic.check.demands values budget = ok result ∧ Outcome values budget result := by
  let inv := fun state : error.Budget × Std.Usize × Std.Usize =>
    state.2.2.val ≤ values.val.length ∧ state.2.1.val = modulus values state.2.2.val ∧
      Prefix values state.2.2.val ∧
      state.1.remaining.val + work values state.2.2.val = budget.remaining.val
  unfold symbolic.check.demands symbolic.check.demands_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => values.val.length - state.2.2.val)
  · rintro ⟨current, divisor, demand⟩ ⟨bound, divisorValue, prior, account⟩
    dsimp at bound divisorValue prior account ⊢
    rw [symbolic.check.demands_loop.body]
    by_cases inside : demand < Slice.len values
    · have demandBound : demand.val < values.val.length := by scalar_tac
      simp only [inside, ite_true]
      obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
          spendOutcome.1, Intuit.workRefusal, spec_ok, Outcome]
        exact ⟨⟨demand.val, demandBound⟩, prior, Or.inl (by dsimp; omega)⟩
      | Ok remaining =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Intuit.slice_index values demand (0#usize) demandBound]
        simp only [bind_tc_ok]
        by_cases zero : values.val.getD demand.val (0#usize) = 0#usize
        · simp only [zero, ite_true, spec_ok, Outcome]
          exact ⟨demandBound, prior, by rw [value, zero]; simp, by omega⟩
        · simp only [zero, ite_false]
          have positive : 0 < value values demand.val := by dsimp [value]; scalar_tac
          let post := fun result : ControlFlow (error.Budget × Std.Usize × Std.Usize)
              (core.result.Result (Std.Usize × error.Budget) symbolic.error.SymbolicError) =>
            match result with
            | .done result => Outcome values budget result
            | .cont next => inv next ∧ values.val.length - next.2.2.val < values.val.length - demand.val
          have follow (step : Step values demand.val) :
              (do
                let result ← symbolic.arithmetic.gcd divisor (values.val.getD demand.val (0#usize)) remaining
                let flow ← core.result.Result.Insts.CoreOpsTry.branch result
                match flow with
                | core.ops.control_flow.ControlFlow.Continue pair =>
                  let (nextDivisor, nextBudget) := pair
                  let nextDemand ← demand + 1#usize
                  ok (cont (nextBudget, nextDivisor, nextDemand))
                | core.ops.control_flow.ControlFlow.Break residual => do
                  let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Std.Usize × error.Budget) symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal residual
                  ok (done result)) ⦃post⦄ := by
            obtain ⟨result, gcdRun, gcdOutcome⟩ :=
              Gcd.gcd divisor (values.val.getD demand.val (0#usize)) remaining
            rw [gcdRun]
            simp only [bind_tc_ok]
            have charge : work values (demand.val + 1) =
                work values demand.val + 1 +
                  Gcd.steps divisor.val (values.val.getD demand.val (0#usize)).val := by
              simp only [work, divisorValue, value]
            cases result with
            | Err refusal =>
              simp only [Gcd.Outcome] at gcdOutcome
              simp only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                symbolic.error.SymbolicError.Insts.CoreConvertFromRefusal.from, bind_tc_ok,
                gcdOutcome.1, Intuit.workRefusal, spec_ok, post, Outcome]
              refine ⟨⟨demand.val, demandBound⟩, prior, Or.inr ?_⟩
              dsimp
              exact ⟨step, by omega, by omega⟩
            | Ok pair =>
              simp only [Gcd.Outcome] at gcdOutcome
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
              obtain ⟨successor, successorRun, successorValue⟩ := spec_imp_exists
                (Std.Usize.add_spec (x := demand) (y := 1#usize) (by
                  have lengthBound := Slice.length_ineq values
                  scalar_tac))
              rw [successorRun]
              simp only [bind_tc_ok, post]
              have successorExact : successor.val = demand.val + 1 := by simpa using successorValue
              have nextDivisor : pair.1.val = modulus values successor.val := by
                rw [successorExact, modulus_succ values demand.val demandBound, ← divisorValue]
                exact gcdOutcome.1
              have nextPrefix := prefix_succ values ⟨demand.val, demandBound⟩ prior step
              change (successor.val ≤ values.val.length ∧
                pair.1.val = modulus values successor.val ∧ Prefix values successor.val ∧
                pair.2.remaining.val + work values successor.val = budget.remaining.val) ∧
                  values.val.length - successor.val < values.val.length - demand.val
              refine ⟨⟨by omega, nextDivisor, ?_, ?_⟩, by omega⟩
              · simpa only [successorExact] using nextPrefix
              · rw [successorExact, charge]
                omega
          by_cases later : demand > 0#usize
          · simp only [later, ite_true]
            obtain ⟨previous, previousRun, previousValue⟩ := spec_imp_exists
              (Std.Usize.sub_spec (x := demand) (y := 1#usize) (by scalar_tac))
            rw [previousRun]
            simp only [bind_tc_ok]
            have previousExact : previous.val = demand.val - 1 := by simpa using previousValue.1
            have previousBound : previous.val < values.val.length := by scalar_tac
            rw [Intuit.slice_index values previous (0#usize) previousBound]
            simp only [bind_tc_ok]
            by_cases disordered : values.val.getD previous.val (0#usize) ≥ values.val.getD demand.val (0#usize)
            · simp only [disordered, ite_true, spec_ok, Outcome]
              exact ⟨demandBound, prior, positive, by scalar_tac,
                by dsimp [value]; scalar_tac, by omega⟩
            · simp only [disordered, ite_false]
              have step : Step values demand.val :=
                ⟨positive, Or.inr (by dsimp [value]; scalar_tac)⟩
              convert follow step using 1 <;> first | rfl | (funext result; cases result <;> rfl)
          · simp only [later, ite_false]
            have step : Step values demand.val := ⟨positive, Or.inl (by scalar_tac)⟩
            convert follow step using 1 <;> first | rfl | (funext result; cases result <;> rfl)
    · have ended : demand.val = values.val.length := by scalar_tac
      simp only [inside, ite_false, spec_ok, Outcome]
      exact ⟨by simpa only [ended] using prior, by simpa only [ended] using divisorValue,
        by simpa only [ended] using account⟩
  · simp [inv, Prefix, modulus, work]

theorem success {values : Slice Std.Usize} {budget : error.Budget}
    {pair : Std.Usize × error.Budget}
    (returned : symbolic.check.demands values budget = ok (.Ok pair)) :
    (∀ demand ∈ values.val, 0 < demand.val) ∧
      values.val.Pairwise (fun left right => left.val < right.val) ∧
      pair.1.val = (values.val.map (fun value => value.val)).toFinset.gcd id ∧
      pair.2.remaining.val + work values values.val.length = budget.remaining.val := by
  obtain ⟨result, run, outcome⟩ := check values budget
  rw [returned] at run
  cases run
  simp only [Outcome] at outcome
  obtain ⟨positive, ordered⟩ := prefix_properties values outcome.1
  exact ⟨positive, ordered, by simpa only [modulus, List.take_length] using outcome.2.1,
    outcome.2.2⟩

end Minerva.Verification.Intuit.SymbolicForcing.Demands

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.value

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.modulus

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.Prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.Prefix

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.Step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.Step

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.Outcome

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.modulus_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.modulus_succ

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.prefix_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.prefix_succ

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.prefix_properties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.prefix_properties

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.check

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.Demands.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.Demands.success
