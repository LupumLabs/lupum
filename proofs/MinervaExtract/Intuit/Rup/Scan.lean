import Intuit.Rup.ScanExact
import Intuit.Rup.Segments

/-! Bounded scans return the exact semantic classification, including rejection cases. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit MinervaOrder.Intuitionistic.Finite

abbrev scanBody (proof : rup.RupProof) (source : rup.replay.Source) (stop : Std.Usize)
    (storage : Assignments) :=
  rup.replay.scan_loop.body proof.encoding.formula.atoms proof.encoding.formula.nodes
    proof.encoding.ends proof.encoding.literals proof.encoding.«variables» proof.encoding.work
    proof.steps proof.literals proof.hints proof.admission_work source stop storage

def ScanOutcome (state : CNF.Rup.Partial) (clause : List CNF.Rup.Lit) (work width : ℕ) :
    core.result.Result (error.Budget × rup.replay.Residual) error.Refusal → Prop
  | .Err refusal => refusal = workRefusal ∧ work < width
  | .Ok (rest, result) => rest.remaining.val ≤ work ∧ work ≤ rest.remaining.val + width ∧
      CNF.Rup.ScanSpec state clause (residual result) ∧
      (result ≠ .Satisfied → rest.remaining.val + width = work) ∧
      residual result = CNF.Rup.scan state clause

theorem scan_run (count : ℕ) (proof : rup.RupProof) (span : rup.replay.Span)
    (storage : Assignments) (budget : error.Budget)
    (ordered : span.start.val ≤ span.«end».val)
    (capacity : span.«end».val ≤ (selected proof span.source).val.length)
    (assignments : count ≤ storage.val.length)
    (variablesBound : ∀ literal ∈ (selected proof span.source).val, (indexOf literal).val < count) :
    ∃ result, rup.replay.scan proof span storage budget = ok result ∧
      ScanOutcome (assignment count storage) (segment (selected proof span.source) span.start.val span.«end».val)
        budget.remaining.val (span.«end».val - span.start.val) result := by
  unfold rup.replay.scan rup.replay.scan_loop
  let inv := fun state : error.Budget × Std.Usize × rup.replay.Residual =>
    span.start.val ≤ state.2.1.val ∧ state.2.1.val ≤ span.«end».val ∧
    state.1.remaining.val + state.2.1.val = budget.remaining.val + span.start.val ∧
    residual state.2.2 = CNF.Rup.scan (assignment count storage)
      (segment (selected proof span.source) span.start.val state.2.1.val)
  change ∃ result, loop (fun (budget, position, residual) => scanBody proof span.source span.«end» storage budget position residual)
      (budget, span.start, rup.replay.Residual.Conflict) = ok result ∧ _
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => span.«end».val - state.2.1.val)
  · rintro ⟨remaining, position, current⟩ ⟨lower, upper, spent, scanned⟩
    dsimp at lower upper spent scanned ⊢
    rw [scanBody, rup.replay.scan_loop.body]
    by_cases inside : position < span.«end»
    · simp only [inside, ite_true]
      have within : position.val < span.«end».val := inside
      have literalBound : position.val < (selected proof span.source).val.length := by omega
      let literal := (selected proof span.source).val.getD position.val (.Positive 0#usize)
      have member : literal ∈ (selected proof span.source).val := by
        dsimp only [literal]
        simpa only [List.getD, List.getElem?_eq_getElem literalBound, Option.getD_some] using
          List.getElem_mem literalBound
      have active := variablesBound literal member
      have storageBound : (indexOf literal).val < storage.val.length := by omega
      have extended := accumulate_scan (assignment count storage)
        (segment (selected proof span.source) span.start.val position.val) (Cnf.decode literal)
      rw [←scanned] at extended
      rw [←segment_step (selected proof span.source) span.start.val position.val lower literalBound] at extended
      obtain ⟨result, charged, cost⟩ := spend remaining
      rw [charged]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        exact ⟨cost.1, by omega⟩
      | Ok rest =>
        simp only [literal_read proof span.source position literalBound, bind_tc_ok]
        change (do
          let variable1 ← cnf.Literal.variable literal
          let stored ← Slice.index_usize storage variable1
          match stored with
          | none => do
            let residual1 ← match current with
              | .Conflict => ok (rup.replay.Residual.Unit literal)
              | .Unit previous => do
                let different ← core.cmp.PartialEq.ne.trait_default cnf.Literal.Insts.CoreCmpPartialEqLiteral literal previous
                if different then ok .Multiple else ok current
              | .Multiple => ok .Multiple
              | .Satisfied => ok .Satisfied
            let next ← position + 1#usize
            ok (cont (rest, next, residual1))
          | some value => do
            let bit ← rup.replay.polarity literal
            if value = bit then ok (done (core.result.Result.Ok (rest, rup.replay.Residual.Satisfied)))
            else do
              let next ← position + 1#usize
              ok (cont (rest, next, current))) ⦃ _ ⦄
        simp only [variable_run, bind_tc_ok, slice_index storage (indexOf literal) none storageBound]
        obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
        have advance (nextResidual : rup.replay.Residual)
            (valid : residual nextResidual = CNF.Rup.scan (assignment count storage)
              (segment (selected proof span.source) span.start.val (position.val + 1))) :
            (ok (cont (rest, next, nextResidual))) ⦃ fun r => match r with
              | .done result => ScanOutcome (assignment count storage)
                  (segment (selected proof span.source) span.start.val span.«end».val)
                  budget.remaining.val (span.«end».val - span.start.val) result
              | .cont state => inv state ∧ span.«end».val - state.2.1.val < span.«end».val - position.val ⦄ := by
          simp only [spec_ok]
          dsimp only [inv, Prod.fst, Prod.snd]
          exact ⟨⟨by omega, by omega, by omega, by simpa only [nextPosition] using valid⟩, by omega⟩
        have interpreted := literal_partial count storage literal active
        cases stored : storage.val.getD (indexOf literal).val none with
        | none =>
          have unknown : CNF.Rup.partialValue (assignment count storage) (Cnf.decode literal) = none := by
            simpa only [stored, Option.map_none] using interpreted
          simp only [accumulate, unknown] at extended
          cases current with
          | Conflict =>
            simp only [bind_tc_ok, advanced]
            exact advance _ extended
          | Multiple =>
            simp only [bind_tc_ok, advanced]
            exact advance _ extended
          | Satisfied =>
            simp only [bind_tc_ok, advanced]
            exact advance _ extended
          | Unit previous =>
            simp only [literal_ne, bind_tc_ok]
            by_cases same : Cnf.decode literal = Cnf.decode previous
            · simp only [same, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, advanced, bind_tc_ok]
              apply advance
              simpa only [residual, if_pos same] using extended
            · simp only [ne_eq, same, not_false_eq_true, decide_true, ite_true, advanced, bind_tc_ok]
              apply advance
              simpa only [residual, if_neg same] using extended
        | some value =>
          simp only [bind_tc_ok, polarity_run]
          by_cases truth : value = polarity literal
          · simp only [if_pos truth, spec_ok]
            have satisfied : ∃ current ∈ segment (selected proof span.source) span.start.val span.«end».val,
                CNF.Rup.partialValue (assignment count storage) current = some true := by
              refine ⟨Cnf.decode literal, segment_member _ _ _ _ lower within capacity, ?_⟩
              simpa only [stored, Option.map_some, truth, beq_self_eq_true] using interpreted
            exact ⟨by omega, by omega, satisfied, by simp, ((scan_satisfied _ _).mpr satisfied).symm⟩
          · simp only [if_neg truth, advanced, bind_tc_ok]
            apply advance
            have falseValue : CNF.Rup.partialValue (assignment count storage) (Cnf.decode literal) = some false := by
              simpa only [stored, Option.map_some, beq_eq_false_iff_ne.mpr truth] using interpreted
            simpa only [accumulate, falseValue] using extended
    · have last : position.val = span.«end».val := by change ¬position.val < span.«end».val at inside; omega
      simp only [inside, ite_false, spec_ok]
      have complete : residual current = CNF.Rup.scan (assignment count storage)
          (segment (selected proof span.source) span.start.val span.«end».val) := by simpa only [last] using scanned
      refine ⟨by omega, by omega, ?_, fun _ => by omega, complete⟩
      rw [complete]
      exact CNF.Rup.scan_spec _ _
  · dsimp only [inv, Prod.fst, Prod.snd]
    refine ⟨le_rfl, ordered, rfl, ?_⟩
    simp only [segment_empty, residual, CNF.Rup.scan]

theorem scan_sufficient {state : CNF.Rup.Partial} {clause : List CNF.Rup.Lit} {work width : ℕ}
    {result : core.result.Result (error.Budget × rup.replay.Residual) error.Refusal}
    (outcome : ScanOutcome state clause work width result) (sufficient : width ≤ work) :
    ∃ budget classified, result = .Ok (budget, classified) ∧ residual classified = CNF.Rup.scan state clause := by
  cases result with
  | Err _ => exact False.elim (not_lt_of_ge sufficient outcome.2)
  | Ok pair => exact ⟨pair.1, pair.2, rfl, outcome.2.2.2.2⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.scan_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.scan_run

/-- info: 'Intuit.Rup.scan_sufficient' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.scan_sufficient
