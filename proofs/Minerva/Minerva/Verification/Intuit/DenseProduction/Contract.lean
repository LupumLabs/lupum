import Minerva.Verification.Intuit.DenseProduction.Scan
import Minerva.Verification.Intuit.DenseProduction.Meaning
import Minerva.Verification.Intuit.DenseProduction.Preflight
import Minerva.Verification.Intuit.DenseProduction.Access
import Intuit.Dense.SaturationConstructed
import Intuit.Dense.SaturationCases

/-! Total execution of the captured case producer, including refusal and all buffer frames. -/

namespace Minerva.Verification.Intuit.DenseProduction

open Aeneas Aeneas.Std Result WP intuit
open _root_.Intuit _root_.Intuit.Dense
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

noncomputable def RuntimeOutcome (self : dense.saturation.DenseSaturation)
    (basis : Exclusions.Basis self.layout) (claim : dense.universal.DenseClaim)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (limits : error.Limits)
    (quadruple : core.result.Result dense.production.DenseCaseOutcome error.Refusal ×
      Slice dense.certificate.DenseReason × Slice Bool × Slice Bool) : Prop :=
  ReasonsFrame reasons quadruple.2.1 self.layout.cases.val ∧
  Intuit.Preserves reconstruction quadruple.2.2.1 0 self.layout.subject.query.cells.val ∧
  Intuit.Preserves scratch quadruple.2.2.2 0 self.layout.subject.query.formula.nodes.val.length ∧
  match Preflight.firstFailure self reasons reconstruction scratch limits with
  | some refusal => quadruple = (.Err refusal, reasons, reconstruction, scratch)
  | none =>
      match quadruple.1 with
      | .Err refusal => refusal = Intuit.workRefusal ∧ limits.work.val <
          (scanPlan self.layout basis self.exclusions claim).1
      | .Ok (.Covered receipt) =>
          receipt.saturation = self ∧ receipt.claim = claim ∧
          receipt.work.val = (scanPlan self.layout basis self.exclusions claim).1 ∧
          receipt.work.val ≤ limits.work.val ∧
          receipt.reasons.val = quadruple.2.1.val.take self.layout.cases.val ∧
          receipt.reasons.val.length = self.layout.cases.val ∧
          scanStop self.layout basis self.exclusions claim = self.layout.cases.val ∧
          ProducedPrefix self.layout basis self.exclusions claim quadruple.2.1 self.layout.cases.val
      | .Ok (.Counterassignment receipt) =>
          receipt.saturation = self ∧ receipt.claim = claim ∧
          receipt.work.val = (scanPlan self.layout basis self.exclusions claim).1 ∧
          receipt.work.val ≤ limits.work.val ∧
          receipt.assignment.layout = self.layout ∧
          receipt.assignment.index.val = scanStop self.layout basis self.exclusions claim ∧
          receipt.assignment.index.val < self.layout.cases.val ∧
          ProducedPrefix self.layout basis self.exclusions claim quadruple.2.1 receipt.assignment.index.val ∧
          (caseAt self.layout basis self.exclusions claim receipt.assignment.index.val).2 = none ∧
          BufferMeaning ⟨self.layout, receipt.assignment.index⟩ basis.checked quadruple.2.2.1

set_option maxHeartbeats 800000 in
theorem produce_run (self : dense.saturation.DenseSaturation)
    (basis : Exclusions.Basis self.layout) (length : self.exclusions.val.length = self.layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits) :
    ∃ quadruple, intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits = ok quadruple ∧
      RuntimeOutcome self basis claim reasons reconstruction scratch limits quadruple := by
  classical
  rw [Preflight.root_equation]
  cases preflight : Preflight.firstFailure self reasons reconstruction scratch limits with
  | some refusal =>
      exact ⟨_, rfl, reasons_frame_refl _ _, Intuit.preserves_refl _ _ _, Intuit.preserves_refl _ _ _,
        by simp only [preflight]⟩
  | none =>
      have ready := (Preflight.firstFailure_none_iff self reasons reconstruction scratch limits).mp preflight
      obtain ⟨⟨result, after, table, decoded⟩, actual, reasonFrame, tableFrame, scratchFrame, outcome⟩ :=
        scan_run self.layout basis self.exclusions length claim reasons reconstruction scratch
          ready.2.2.2.2.1 ready.2.2.2.2.2.1 ready.2.2.2.2.2.2 ⟨limits.work⟩
      rw [Preflight.scanFinish, actual]
      simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, rfl, reasonFrame, tableFrame, scratchFrame, by simpa only [preflight] using outcome⟩
      | Ok pair =>
          rcases pair with ⟨position, rest⟩
          obtain ⟨stopped, spent, produced, contents⟩ := outcome
          have spentNat : rest.remaining.val + (scanPlan self.layout basis self.exclusions claim).1 = limits.work.val := spent
          simp only [bind_tc_ok, uncurry_apply_pair]
          obtain ⟨work, subtraction, workValue⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := limits.work) (y := rest.remaining) (by scalar_tac))
          have exactWork : work.val = (scanPlan self.layout basis self.exclusions claim).1 := by
            have rawValue : work.val = limits.work.val - rest.remaining.val := by simpa using workValue.1
            omega
          rw [subtraction, _root_.Intuit.Dense.Access.assignment_selection]
          simp only [bind_tc_ok]
          by_cases inside : position.val < self.layout.cases.val
          · simp only [inside, ite_true]
            have failed := (scanStop_spec self.layout basis self.exclusions claim).2.2 (by rw [←stopped]; exact inside)
            refine ⟨_, rfl, reasonFrame, tableFrame, scratchFrame, ?_⟩
            simp only [preflight]
            exact ⟨trivial, trivial, exactWork, by omega, trivial, stopped, inside, produced,
              by simpa only [←stopped] using failed, contents inside⟩
          · have finished : position.val = self.layout.cases.val := by
              have bound := (scanStop_spec self.layout basis self.exclusions claim).1
              omega
            have capacity : self.layout.cases.val ≤ after.val.length := by rw [reasonFrame.1]; exact ready.2.2.2.2.1
            obtain ⟨retained, selected, prefixValue⟩ := _root_.Intuit.Dense.Access.slice_prefix after self.layout.cases capacity
            simp only [inside, ite_false, selected, bind_tc_ok]
            refine ⟨_, rfl, reasonFrame, tableFrame, scratchFrame, ?_⟩
            simp only [preflight]
            exact ⟨trivial, trivial, exactWork, by omega, prefixValue,
              by rw [prefixValue, List.length_take, Nat.min_eq_left capacity],
              stopped.symm.trans finished, by simpa only [finished] using produced⟩

theorem produce_accept_iff (self : dense.saturation.DenseSaturation)
    (basis : Exclusions.Basis self.layout) (length : self.exclusions.val.length = self.layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits) :
    (∃ receipt after table decoded,
      intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits =
        ok (.Ok receipt, after, table, decoded)) ↔
      Preflight.Ready self reasons reconstruction scratch limits ∧
        (scanPlan self.layout basis self.exclusions claim).1 ≤ limits.work.val := by
  classical
  obtain ⟨⟨result, after, table, decoded⟩, actual, _, _, _, outcome⟩ :=
    produce_run self basis length claim reasons reconstruction scratch limits
  cases preflight : Preflight.firstFailure self reasons reconstruction scratch limits with
  | some refusal =>
      simp only [preflight] at outcome
      cases outcome
      constructor
      · rintro ⟨receipt, after1, table1, decoded1, accepted⟩
        rw [accepted] at actual
        cases actual
      · rintro ⟨ready, _⟩
        have passed := (Preflight.firstFailure_none_iff self reasons reconstruction scratch limits).mpr ready
        rw [preflight] at passed
        cases passed
  | none =>
      have ready := (Preflight.firstFailure_none_iff self reasons reconstruction scratch limits).mp preflight
      simp only [preflight] at outcome
      cases result with
      | Err refusal =>
          constructor
          · rintro ⟨receipt, after1, table1, decoded1, accepted⟩
            rw [accepted] at actual
            cases actual
          · rintro ⟨_, enough⟩
            have short := outcome.2
            omega
      | Ok receipt =>
          refine iff_of_true ⟨receipt, after, table, decoded, actual⟩ ⟨ready, ?_⟩
          cases receipt with
          | Covered receipt => rw [←outcome.2.2.1]; exact outcome.2.2.2.1
          | Counterassignment receipt => rw [←outcome.2.2.1]; exact outcome.2.2.2.1

theorem produce_accept_of_bound (self : dense.saturation.DenseSaturation)
    (basis : Exclusions.Basis self.layout) (length : self.exclusions.val.length = self.layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits)
    (ready : Preflight.Ready self reasons reconstruction scratch limits)
    (enough : self.layout.cases.val * (1 + caseBound self.layout) ≤ limits.work.val) :
    ∃ receipt after table decoded,
      intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits =
        ok (.Ok receipt, after, table, decoded) :=
  (produce_accept_iff self basis length claim reasons reconstruction scratch limits).mpr
    ⟨ready, (scanPlan_bound self.layout basis self.exclusions claim).trans enough⟩

theorem produce_retry (self : dense.saturation.DenseSaturation)
    (basis : Exclusions.Basis self.layout) (length : self.exclusions.val.length = self.layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons after : Slice dense.certificate.DenseReason)
    (reconstruction scratch table decoded : Slice Bool) (limits : error.Limits)
    (ready : Preflight.Ready self reasons reconstruction scratch limits)
    (failed : intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits =
      ok (.Err Intuit.workRefusal, after, table, decoded))
    (retry : Std.Usize) (enough : (scanPlan self.layout basis self.exclusions claim).1 ≤ retry.val) :
    ∃ receipt after1 table1 decoded1,
      intuit_dense_produce_cases_extraction_root self claim after table decoded { limits with work := retry } =
        ok (.Ok receipt, after1, table1, decoded1) := by
  obtain ⟨pair, actual, reasonFrame, tableFrame, scratchFrame, _⟩ :=
    produce_run self basis length claim reasons reconstruction scratch limits
  rw [failed] at actual
  cases actual
  have readyAfter : Preflight.Ready self after table decoded { limits with work := retry } := by
    rcases ready with ⟨inputs, signatures, cases, cells, reasonCapacity, capacity, scratchCapacity⟩
    refine ⟨inputs, signatures, cases, cells, ?_, ?_, ?_⟩
    · change self.layout.cases.val ≤ after.val.length
      rw [reasonFrame.1]; exact reasonCapacity
    · change self.layout.subject.query.cells.val ≤ table.val.length
      rw [tableFrame.1]; exact capacity
    · change self.layout.subject.query.formula.nodes.val.length ≤ decoded.val.length
      rw [scratchFrame.1]; exact scratchCapacity
  exact (produce_accept_iff self basis length claim after table decoded { limits with work := retry }).mpr
    ⟨readyAfter, enough⟩

def assignmentAt (layout : dense.DenseLayout) (i : Fin layout.cases.val) : dense.access.DenseAssignment :=
  ⟨layout, ⟨i.val, by have := layout.cases.hmax; have := i.isLt; omega⟩⟩

theorem assignmentAt_valid {layout : dense.DenseLayout} (basis : Exclusions.Basis layout)
    (i : Fin layout.cases.val) : _root_.Intuit.Dense.Access.ValidAssignment (assignmentAt layout i) :=
  ⟨basis.sized, i.isLt⟩

theorem reason_represents_valid (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (raw : dense.certificate.DenseReason)
    (reason : BoundaryAssignment.CaseReason Q.observation.reachability.frame.worlds.val)
    (represents : Admission.ReasonRepresents raw reason) :
    Admission.ReasonValid Q.query.model.frame.worlds.val raw := by
  rw [(Admission.world_carrier Q checked).1]
  cases reason with
  | conclusion => subst raw; trivial
  | invalidLocal world =>
      obtain ⟨source, rfl, position⟩ := represents
      simpa only [Admission.ReasonValid, position] using world.isLt
  | excluded world =>
      obtain ⟨source, rfl, position⟩ := represents
      simpa only [Admission.ReasonValid, position] using world.isLt
  | nonpersistent source target =>
      obtain ⟨first, second, rfl, firstPosition, secondPosition⟩ := represents
      exact ⟨by simpa only [firstPosition] using source.isLt,
        by simpa only [secondPosition] using target.isLt⟩

noncomputable def CompleteReasons {layout : dense.DenseLayout} (basis : Exclusions.Basis layout)
    {exclusions : Admission.Exclusions} (meaning : Exclusions.TableMeaning basis exclusions)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason) : Prop :=
  reasons.val.length = layout.cases.val ∧ ∀ i : Fin layout.cases.val,
    Admission.ReasonValid layout.subject.query.model.frame.worlds.val (reasons.val.getD i.val .Conclusion) ∧
    ∃ reason, Admission.ReasonRepresents (reasons.val.getD i.val .Conclusion) reason ∧
      Cases.Law (assignmentAt layout i) (assignmentAt_valid basis i) basis.checked meaning.table claim reason

theorem complete_reasons_of_prefix {layout : dense.DenseLayout} (basis : Exclusions.Basis layout)
    {exclusions : Admission.Exclusions} (meaning : Exclusions.TableMeaning basis exclusions)
    (claim : dense.universal.DenseClaim) (after retained : Slice dense.certificate.DenseReason)
    (contents : retained.val = after.val.take layout.cases.val)
    (length : retained.val.length = layout.cases.val)
    (produced : ProducedPrefix layout basis exclusions claim after layout.cases.val) :
    CompleteReasons basis meaning claim retained := by
  refine ⟨length, ?_⟩
  intro i
  have selected := produced i i.isLt
  have sameRead : retained.val.getD i.val .Conclusion = after.val.getD i.val .Conclusion := by
    rw [contents]
    simp only [List.getD, List.getElem?_take, i.isLt, ite_true]
  change (caseAt layout basis exclusions claim (assignmentAt layout i).index.val).2 =
    some (after.val.getD i.val .Conclusion) at selected
  rw [caseAt_at layout basis exclusions claim (assignmentAt layout i).index i.isLt] at selected
  rw [←sameRead] at selected
  obtain ⟨reason, represents, law⟩ := casePlan_some_meaning (assignmentAt layout i) basis i.isLt
    exclusions meaning claim _ selected
  exact ⟨reason_represents_valid layout.subject basis.checked _ reason represents, reason, represents, law⟩

noncomputable def Universal {layout : dense.DenseLayout} (basis : Exclusions.Basis layout)
    (claim : dense.universal.DenseClaim) : Prop :=
  ∀ C : Completion (Frontier.exploration basis.checked.observation),
    (Refutation.claim (BoundaryCoverage.request (Cases.request claim))).Holds C.model
      ⟨C.embed (BoundaryCoverage.point layout.subject basis.checked)⟩
      (Evaluation.rootFormula (Frontier.Check.subject layout.subject basis.checked))

theorem complete_reasons_universal {layout : dense.DenseLayout} (basis : Exclusions.Basis layout)
    {exclusions : Admission.Exclusions} (table : Saturation.CompleteTable basis exclusions)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (complete : CompleteReasons basis table.toTableMeaning claim reasons) : Universal basis claim := by
  classical
  cases result : table.produce claim with
  | ok semantic =>
      exact (table.produced_iff_universal claim).mp ⟨semantic, result⟩
  | error index =>
      have missing := (CertificateCheck.CaseProduction.failed_first
        (Intuit.Presentation.semantic basis.checked.observation)
        (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
        basis.code (BoundaryCoverage.point layout.subject basis.checked)
        (Evaluation.root (Frontier.Check.subject layout.subject basis.checked))
        (Cases.request claim) table.table index result).1
      have absent := (CertificateCheck.CaseSelection.none_iff
        (Intuit.Presentation.semantic basis.checked.observation)
        (Intuit.Model.semantic (Intuit.Presentation.rawModel layout.subject.observation) basis.checked.observation.model)
        basis.code (BoundaryCoverage.point layout.subject basis.checked)
        (Evaluation.root (Frontier.Check.subject layout.subject basis.checked))
        (Cases.request claim) table.table _).mp missing
      have count : layout.cases.val = 2 ^ (Fintype.card (BoundaryAssignment.PendingWorld
          (Intuit.Presentation.semantic basis.checked.observation)) * basis.code.impCount) := by
        rw [basis.sized.cases, ←assignment_width layout.subject basis.checked]
      let slot : Fin layout.cases.val := ⟨index.val, by rw [count]; exact index.isLt⟩
      obtain ⟨_, reason, _, law⟩ := complete.2 slot
      have sameIndex : _root_.Intuit.Dense.Access.assignmentIndex (assignmentAt layout slot)
          (assignmentAt_valid basis slot) basis.checked = index := Fin.ext rfl
      simp only [Cases.Law] at law
      rw [sameIndex] at law
      exact False.elim (absent reason law)

theorem casePlan_countercompletion (selected : dense.access.DenseAssignment)
    (basis : Exclusions.Basis selected.layout) (inside : selected.index.val < selected.layout.cases.val)
    {exclusions : Admission.Exclusions} (table : Saturation.CompleteTable basis exclusions)
    (claim : dense.universal.DenseClaim) (missing : (casePlan selected basis.checked exclusions claim).2 = none)
    (buffer : Slice Bool) (contents : BufferMeaning selected basis.checked buffer) :
    ∃ C : Completion (Frontier.exploration basis.checked.observation),
      Finite C.World ∧ Nat.card C.World ≤ selected.layout.subject.observation.reachability.frame.worlds.val +
        2 ^ (selected.layout.subject.observation.atoms.val + basis.code.impCount) ∧
      (∀ i w, C.Forces w (basis.code.formulas i) ↔
        buffer.val.getD (i.val * (Reconstruct.frame selected).worlds.val + w.val) false = true) ∧
      ¬(Refutation.claim (BoundaryCoverage.request (Cases.request claim))).Holds C.model
        ⟨C.embed (BoundaryCoverage.point selected.layout.subject basis.checked)⟩
        (Evaluation.rootFormula (Frontier.Check.subject selected.layout.subject basis.checked)) := by
  have absent := (casePlan_none_iff_meaning selected basis inside exclusions table.toTableMeaning claim).mp missing
  have exhausted := (CertificateCheck.CaseSelection.none_iff
    (Intuit.Presentation.semantic basis.checked.observation) (Reconstruct.interpretation selected basis.checked)
    basis.code (BoundaryCoverage.point selected.layout.subject basis.checked)
    (Evaluation.root (Frontier.Check.subject selected.layout.subject basis.checked))
    (Cases.request claim) table.table
    ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic basis.checked.observation) basis.code).symm
      (_root_.Intuit.Dense.Access.assignmentIndex selected ⟨basis.sized, inside⟩ basis.checked))).mpr absent
  obtain ⟨C, finite, bound, realizes, refutes⟩ := CertificateCheck.CaseSelection.none_countercompletion
    (Intuit.Presentation.semantic basis.checked.observation) (Reconstruct.interpretation selected basis.checked)
    basis.code (BoundaryCoverage.point selected.layout.subject basis.checked)
    (Evaluation.root (Frontier.Check.subject selected.layout.subject basis.checked))
    (Cases.request claim) table.table _ table.complete exhausted
  refine ⟨C, finite, bound, ?_, ?_⟩
  · intro i w
    rw [←Reconstruct.semantic_values selected ⟨basis.sized, inside⟩ basis.checked] at realizes
    rw [contents i w]
    exact realizes i w
  · cases claim <;> exact refutes

theorem prefix_reasons_meaning {layout : dense.DenseLayout} (basis : Exclusions.Basis layout)
    {exclusions : Admission.Exclusions} (meaning : Exclusions.TableMeaning basis exclusions)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason) (stop : ℕ)
    (produced : ProducedPrefix layout basis exclusions claim reasons stop) :
    ∀ i : Fin layout.cases.val, i.val < stop →
      ∃ reason, Admission.ReasonRepresents (reasons.val.getD i.val .Conclusion) reason ∧
        Cases.Law (assignmentAt layout i) (assignmentAt_valid basis i) basis.checked meaning.table claim reason := by
  intro i before
  have selected := produced i before
  change (caseAt layout basis exclusions claim (assignmentAt layout i).index.val).2 =
    some (reasons.val.getD i.val .Conclusion) at selected
  rw [caseAt_at layout basis exclusions claim (assignmentAt layout i).index i.isLt] at selected
  exact casePlan_some_meaning (assignmentAt layout i) basis i.isLt exclusions meaning claim _ selected

noncomputable def CountercompletionMeaning {layout : dense.DenseLayout} (basis : Exclusions.Basis layout)
    (claim : dense.universal.DenseClaim) (buffer : Slice Bool) : Prop :=
  ∃ C : Completion (Frontier.exploration basis.checked.observation),
    Finite C.World ∧ Nat.card C.World ≤ layout.subject.observation.reachability.frame.worlds.val +
      2 ^ (layout.subject.observation.atoms.val + basis.code.impCount) ∧
    (∀ i w, C.Forces w (basis.code.formulas i) ↔
      buffer.val.getD (i.val * layout.subject.observation.reachability.frame.worlds.val + w.val) false = true) ∧
    ¬(Refutation.claim (BoundaryCoverage.request (Cases.request claim))).Holds C.model
      ⟨C.embed (BoundaryCoverage.point layout.subject basis.checked)⟩
      (Evaluation.rootFormula (Frontier.Check.subject layout.subject basis.checked))

noncomputable def SemanticOutcome (self : dense.saturation.DenseSaturation)
    (basis : Exclusions.Basis self.layout) (table : Saturation.CompleteTable basis self.exclusions)
    (claim : dense.universal.DenseClaim)
    (quadruple : core.result.Result dense.production.DenseCaseOutcome error.Refusal ×
      Slice dense.certificate.DenseReason × Slice Bool × Slice Bool) : Prop :=
  match quadruple.1 with
  | .Err _ => True
  | .Ok (.Covered receipt) => CompleteReasons basis table.toTableMeaning claim receipt.reasons ∧ Universal basis claim
  | .Ok (.Counterassignment receipt) =>
      (∀ i : Fin self.layout.cases.val, i.val < receipt.assignment.index.val →
        ∃ reason, Admission.ReasonRepresents (quadruple.2.1.val.getD i.val .Conclusion) reason ∧
          Cases.Law (assignmentAt self.layout i) (assignmentAt_valid basis i)
            basis.checked table.table claim reason) ∧
      CountercompletionMeaning basis claim quadruple.2.2.1

theorem produce_semantic_run (self : dense.saturation.DenseSaturation)
    (basis : Exclusions.Basis self.layout) (table : Saturation.CompleteTable basis self.exclusions)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool) (limits : error.Limits) :
    ∃ quadruple, intuit_dense_produce_cases_extraction_root self claim reasons reconstruction scratch limits = ok quadruple ∧
      RuntimeOutcome self basis claim reasons reconstruction scratch limits quadruple ∧
      SemanticOutcome self basis table claim quadruple := by
  classical
  obtain ⟨quadruple, actual, runtime⟩ := produce_run self basis table.length claim reasons reconstruction scratch limits
  refine ⟨quadruple, actual, runtime, ?_⟩
  rcases runtime with ⟨_, _, _, outcome⟩
  cases preflight : Preflight.firstFailure self reasons reconstruction scratch limits with
  | some refusal =>
      simp only [preflight] at outcome
      cases outcome
      trivial
  | none =>
      simp only [preflight] at outcome
      rcases quadruple with ⟨result, after, buffer, decoded⟩
      cases result with
      | Err refusal => trivial
      | Ok receipt =>
          cases receipt with
          | Covered receipt =>
              obtain ⟨_, _, _, _, contents, length, _, produced⟩ := outcome
              have complete := complete_reasons_of_prefix basis table.toTableMeaning claim after receipt.reasons
                contents length produced
              exact ⟨complete, complete_reasons_universal basis table claim receipt.reasons complete⟩
          | Counterassignment receipt =>
              obtain ⟨_, _, _, _, _, _, inside, produced, missing, contents⟩ := outcome
              refine ⟨prefix_reasons_meaning basis table.toTableMeaning claim after receipt.assignment.index.val produced, ?_⟩
              rw [caseAt_at self.layout basis self.exclusions claim receipt.assignment.index inside] at missing
              exact casePlan_countercompletion ⟨self.layout, receipt.assignment.index⟩ basis inside table claim
                missing buffer contents

/-- Actual query, layout and saturation construction discharge every semantic producer premise. -/
theorem constructed (P : presentation.Presentation) (valid : Intuit.Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (storage saturated : Admission.Exclusions) (scratch values : Slice Bool) (saturationLimits : error.Limits)
    (self : dense.saturation.DenseSaturation)
    (accepted : intuit_dense_saturate_extraction_root layout storage scratch saturationLimits = ok (.Ok self, saturated, values))
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction decoded : Slice Bool) (limits : error.Limits) :
    self.layout = layout ∧ layout.subject = Q ∧
      ∃ basis : Exclusions.Basis self.layout, ∃ table : Saturation.CompleteTable basis self.exclusions,
        ∃ quadruple, intuit_dense_produce_cases_extraction_root self claim reasons reconstruction decoded limits = ok quadruple ∧
          RuntimeOutcome self basis claim reasons reconstruction decoded limits quadruple ∧
          SemanticOutcome self basis table claim quadruple := by
  obtain ⟨retained, subject, _, _, _, _, basis, receipt, _⟩ :=
    Saturation.constructed P valid F nodes nonempty world Q queried sizing layout sized
      storage saturated scratch values saturationLimits self accepted
  refine ⟨retained, subject, ?_⟩
  subst layout
  obtain ⟨table⟩ := Saturation.receipt_table basis self receipt
  exact ⟨basis, table, produce_semantic_run self basis table claim reasons reconstruction decoded limits⟩

end Minerva.Verification.Intuit.DenseProduction

/-- info: 'Minerva.Verification.Intuit.DenseProduction.RuntimeOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.RuntimeOutcome

/-- info: 'Minerva.Verification.Intuit.DenseProduction.produce_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.produce_run

/-- info: 'Minerva.Verification.Intuit.DenseProduction.produce_accept_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.produce_accept_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.produce_accept_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.produce_accept_of_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.produce_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.produce_retry

/-- info: 'Minerva.Verification.Intuit.DenseProduction.assignmentAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.assignmentAt

/-- info: 'Minerva.Verification.Intuit.DenseProduction.assignmentAt_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.assignmentAt_valid

/-- info: 'Minerva.Verification.Intuit.DenseProduction.reason_represents_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.reason_represents_valid

/-- info: 'Minerva.Verification.Intuit.DenseProduction.CompleteReasons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.CompleteReasons

/-- info: 'Minerva.Verification.Intuit.DenseProduction.complete_reasons_of_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.complete_reasons_of_prefix

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Universal

/-- info: 'Minerva.Verification.Intuit.DenseProduction.complete_reasons_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.complete_reasons_universal

/-- info: 'Minerva.Verification.Intuit.DenseProduction.casePlan_countercompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.casePlan_countercompletion

/-- info: 'Minerva.Verification.Intuit.DenseProduction.prefix_reasons_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.prefix_reasons_meaning

/-- info: 'Minerva.Verification.Intuit.DenseProduction.CountercompletionMeaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.CountercompletionMeaning

/-- info: 'Minerva.Verification.Intuit.DenseProduction.SemanticOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.SemanticOutcome

/-- info: 'Minerva.Verification.Intuit.DenseProduction.produce_semantic_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.produce_semantic_run

/-- info: 'Minerva.Verification.Intuit.DenseProduction.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.constructed
