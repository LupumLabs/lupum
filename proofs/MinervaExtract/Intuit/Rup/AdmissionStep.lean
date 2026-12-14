import Intuit.Rup.AdmissionLimits
import Intuit.Rup.Syntax

/-! One generated admission step advances only a fully checked partition prefix. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit

abbrev AdmissionState := error.Budget × Std.Usize × Std.Usize × Std.Usize

def admissionWork (proof : rup.RupProof) : ℕ :=
  proof.steps.val.length + proof.literals.val.length + proof.hints.val.length

structure AdmissionPrefix (proof : rup.RupProof) (work : ℕ) (state : AdmissionState) : Prop where
  bound : state.2.1.val ≤ proof.steps.val.length
  literalStart : state.2.2.1 = Rup.literalStart proof state.2.1.val
  hintStart : state.2.2.2 = Rup.hintStart proof state.2.1.val
  literalCapacity : state.2.2.1.val ≤ proof.literals.val.length
  hintCapacity : state.2.2.2.val ≤ proof.hints.val.length
  charged : state.1.remaining.val + state.2.1.val + state.2.2.1.val + state.2.2.2.val = work
  checked : ∀ index < state.2.1.val, StepSyntax proof index

def AdmissionPost (proof : rup.RupProof) (work position : ℕ) :
    ControlFlow AdmissionState (core.result.Result error.Budget rup.RupError) → Prop
  | .done result => AdmissionScanOutcome (Syntax proof) work (admissionWork proof) result
  | .cont state => AdmissionPrefix proof work state ∧
      proof.steps.val.length - state.2.1.val < proof.steps.val.length - position

abbrev admissionBody (proof : rup.RupProof) :=
  rup.admit.proof_loop.body proof.encoding.formula.atoms proof.encoding.formula.nodes
    proof.encoding.ends proof.encoding.literals proof.encoding.«variables» proof.encoding.work
    proof.steps proof.literals proof.hints

theorem admission_body (proof : rup.RupProof) (work : ℕ) (budget : error.Budget)
    (position literalCursor hintCursor : Std.Usize)
    (nonempty : 0 < proof.steps.val.length)
    (representable : proof.encoding.ends.val.length + proof.steps.val.length ≤ Std.Usize.max)
    (admitted : AdmissionPrefix proof work (budget, position, literalCursor, hintCursor)) :
    admissionBody proof budget position literalCursor hintCursor ⦃ AdmissionPost proof work position.val ⦄ := by
  obtain ⟨bound, literalStart, hintStart, literalCapacity, hintCapacity, charged, checked⟩ := admitted
  dsimp only [Prod.fst, Prod.snd] at bound literalStart hintStart literalCapacity hintCapacity charged checked
  subst literalCursor hintCursor
  rw [admissionBody, rup.admit.proof_loop.body]
  by_cases inside : position < Slice.len proof.steps
  · have stepBound : position.val < proof.steps.val.length := inside
    simp only [if_pos inside]
    obtain ⟨result, spent, cost⟩ := spend budget
    rw [spent]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err refusal =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
      exact ⟨cost.1, by change work < proof.steps.val.length + proof.literals.val.length + proof.hints.val.length; omega⟩
    | Ok rest =>
      rw [header_read proof position stepBound]
      simp only [bind_tc_ok]
      obtain ⟨result, checkedEnd, literalRange⟩ := end_run position .Literals
        (Rup.literalStart proof position.val) (header proof position.val).literal_end (Slice.len proof.literals)
      rw [checkedEnd]
      simp only [bind_tc_ok]
      cases result with
      | Err rejection =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
        exact fun valid => literalRange (valid.steps position.val stepBound).literalRange
      | Ok value =>
        cases value
        simp only [bind_tc_ok]
        obtain ⟨result, checkedEnd, hintRange⟩ := end_run position .Hints
          (Rup.hintStart proof position.val) (header proof position.val).hint_end (Slice.len proof.hints)
        rw [checkedEnd]
        simp only [bind_tc_ok]
        cases result with
        | Err rejection =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
          exact fun valid => hintRange (valid.steps position.val stepBound).hintRange
        | Ok value =>
          cases value
          simp only [bind_tc_ok, cnf.Cnf.impl.variables, cnf.Cnf.impl.ends]
          obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
          have finishScans (terminal : Rup.literalStart proof position.val = (header proof position.val).literal_end ↔
              position.val + 1 = proof.steps.val.length) :
              (do
                let result ← rup.admit.candidate proof.encoding.«variables» position proof.literals
                  (Rup.literalStart proof position.val) (header proof position.val).literal_end rest
                let branch ← core.result.Result.Insts.CoreOpsTry.branch result
                match branch with
                | core.ops.control_flow.ControlFlow.Continue candidateBudget => do
                  let available ← Slice.len proof.encoding.ends + position
                  let result ← rup.admit.hints_available position proof.hints (Rup.hintStart proof position.val)
                    (header proof position.val).hint_end available candidateBudget
                  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
                  match branch with
                  | core.ops.control_flow.ControlFlow.Continue hintBudget =>
                    ok (cont (hintBudget, next, (header proof position.val).literal_end, (header proof position.val).hint_end))
                  | core.ops.control_flow.ControlFlow.Break rejection => do
                    let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      error.Budget (core.convert.FromSame rup.RupError) rejection
                    ok (done result)
                | core.ops.control_flow.ControlFlow.Break rejection => do
                  let result ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    error.Budget (core.convert.FromSame rup.RupError) rejection
                  ok (done result)) ⦃ AdmissionPost proof work position.val ⦄ := by
            obtain ⟨result, scanned, candidateOutcome⟩ := candidate_run proof.encoding.«variables» position proof.literals
              (Rup.literalStart proof position.val) (header proof position.val).literal_end rest literalRange.1 literalRange.2
            rw [scanned]
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
            cases result with
            | Err error =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok, spec_ok]
              cases error with
              | Rejected rejection => exact fun valid => candidateOutcome (valid.steps position.val stepBound).candidate
              | Refused refusal =>
                refine ⟨candidateOutcome.1, ?_⟩
                change work < proof.steps.val.length + proof.literals.val.length + proof.hints.val.length
                have refusedWork : rest.remaining.val < (header proof position.val).literal_end.val - (Rup.literalStart proof position.val).val := candidateOutcome.2
                have bounds : (header proof position.val).literal_end.val ≤ proof.literals.val.length := literalRange.2
                omega
              | Storage _ _ _ => exact False.elim candidateOutcome
            | Ok candidateBudget =>
              simp only [bind_tc_ok]
              have candidateCost : candidateBudget.remaining.val + ((header proof position.val).literal_end.val - (Rup.literalStart proof position.val).val) = rest.remaining.val := candidateOutcome.1
              obtain ⟨available, added, sumSpec⟩ := spec_imp_exists
                (Std.Usize.add_spec (x := Slice.len proof.encoding.ends) (y := position) (by scalar_tac))
              have sum : available.val = proof.encoding.ends.val.length + position.val := sumSpec
              rw [added]
              simp only [bind_tc_ok]
              obtain ⟨result, scanned, hintOutcome⟩ := hints_run position proof.hints (Rup.hintStart proof position.val)
                (header proof position.val).hint_end available candidateBudget hintRange.1 hintRange.2
              rw [scanned]
              simp only [bind_tc_ok]
              cases result with
              | Err error =>
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from, bind_tc_ok, spec_ok]
                cases error with
                | Rejected rejection =>
                  intro valid
                  apply hintOutcome
                  rw [sum]
                  exact (valid.steps position.val stepBound).hints
                | Refused refusal =>
                  refine ⟨hintOutcome.1, ?_⟩
                  change work < proof.steps.val.length + proof.literals.val.length + proof.hints.val.length
                  have refusedWork : candidateBudget.remaining.val < (header proof position.val).hint_end.val - (Rup.hintStart proof position.val).val := hintOutcome.2
                  have literalBound : (header proof position.val).literal_end.val ≤ proof.literals.val.length := literalRange.2
                  have hintBound : (header proof position.val).hint_end.val ≤ proof.hints.val.length := hintRange.2
                  omega
                | Storage _ _ _ => exact False.elim hintOutcome
              | Ok hintBudget =>
                change (ok (cont (hintBudget, next, (header proof position.val).literal_end,
                  (header proof position.val).hint_end))) ⦃ AdmissionPost proof work position.val ⦄
                simp only [spec_ok, AdmissionPost]
                have hintCost : hintBudget.remaining.val + ((header proof position.val).hint_end.val - (Rup.hintStart proof position.val).val) = candidateBudget.remaining.val := hintOutcome.1
                refine ⟨⟨by change next.val ≤ proof.steps.val.length; omega, ?_, ?_, literalRange.2, hintRange.2, ?_, ?_⟩, ?_⟩
                · change (header proof position.val).literal_end = Rup.literalStart proof next.val
                  rw [nextPosition, literal_start_succ]
                · change (header proof position.val).hint_end = Rup.hintStart proof next.val
                  rw [nextPosition, hint_start_succ]
                · change hintBudget.remaining.val + next.val + (header proof position.val).literal_end.val +
                    (header proof position.val).hint_end.val = work
                  omega
                · intro index earlier
                  change index < next.val at earlier
                  by_cases old : index < position.val
                  · exact checked index old
                  · have same : index = position.val := by omega
                    subst index
                    exact ⟨literalRange, hintRange, candidateOutcome.2, sum ▸ hintOutcome.2, terminal⟩
                · omega
          by_cases empty : Rup.literalStart proof position.val = (header proof position.val).literal_end
          · simp only [if_pos empty, advanced, bind_tc_ok]
            by_cases last : next = Slice.len proof.steps
            · have noSuffix : (next != Slice.len proof.steps) = false := by simp only [last, bne_self_eq_false]
              simp only [noSuffix, Bool.false_eq_true, ite_false]
              have ending : position.val + 1 = proof.steps.val.length := by
                have endingIndex : next.val = proof.steps.val.length := congrArg UScalar.val last
                omega
              exact finishScans ⟨fun _ => ending, fun _ => empty⟩
            · have different : (next != Slice.len proof.steps) = true := by simpa using last
              simp only [different, ite_true, core.convert.IntoFrom.into,
                rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
              intro valid
              have ending := (valid.steps position.val stepBound).terminal.mp empty
              apply last
              apply UScalar.eq_of_val_eq
              change next.val = proof.steps.val.length
              omega
          · simp only [if_neg empty, advanced, bind_tc_ok]
            by_cases last : next = Slice.len proof.steps
            · simp only [if_pos last, core.convert.IntoFrom.into,
                rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
              intro valid
              apply empty
              apply (valid.steps position.val stepBound).terminal.mpr
              have endingIndex : next.val = proof.steps.val.length := congrArg UScalar.val last
              omega
            · simp only [if_neg last]
              apply finishScans
              constructor
              · intro impossible; exact False.elim (empty impossible)
              · intro ending
                apply False.elim
                apply last
                apply UScalar.eq_of_val_eq
                change next.val = proof.steps.val.length
                omega
  · have complete : position.val = proof.steps.val.length := by
      change ¬position.val < (Slice.len proof.steps).val at inside
      simp only [Slice.len_val, Slice.length] at inside
      omega
    simp only [if_neg inside]
    obtain ⟨result, tailChecked, tailSpec⟩ := tail_run .Literals (Rup.literalStart proof position.val) (Slice.len proof.literals)
    rw [tailChecked]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases result with
    | Err rejection =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
      exact fun valid => tailSpec (complete ▸ valid.literals)
    | Ok value =>
      cases value
      simp only [bind_tc_ok]
      obtain ⟨result, hintChecked, hintSpec⟩ := tail_run .Hints (Rup.hintStart proof position.val) (Slice.len proof.hints)
      rw [hintChecked]
      simp only [bind_tc_ok]
      cases result with
      | Err rejection =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok, spec_ok]
        exact fun valid => hintSpec (complete ▸ valid.hints)
      | Ok value =>
        cases value
        simp only [bind_tc_ok, spec_ok]
        refine ⟨?_, nonempty, complete ▸ checked, complete ▸ tailSpec, complete ▸ hintSpec⟩
        have literalEnd := congrArg UScalar.val tailSpec
        have hintEnd := congrArg UScalar.val hintSpec
        change budget.remaining.val + (proof.steps.val.length + proof.literals.val.length + proof.hints.val.length) = work
        change (Rup.literalStart proof position.val).val = proof.literals.val.length at literalEnd
        change (Rup.hintStart proof position.val).val = proof.hints.val.length at hintEnd
        omega

end Intuit.Rup

/-- info: 'Intuit.Rup.admission_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.admission_body
