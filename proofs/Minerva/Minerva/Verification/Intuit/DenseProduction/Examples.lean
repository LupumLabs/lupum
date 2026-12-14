import Minerva.Verification.Intuit.DenseProduction.Contract

/-! The maintained one-pending-world reference has two assignments and an exact work boundary. -/

namespace Minerva.Verification.Intuit.DenseProduction.Examples

open Aeneas Aeneas.Std Result intuit
open _root_.Intuit _root_.Intuit.Dense
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

private def recorded : rows.Rows :=
  ⟨⟨[⟨0#usize, false⟩], by simp; scalar_tac⟩, ⟨[], by simp⟩⟩

private def observation : presentation.Presentation :=
  ⟨⟨recorded, ⟨1#usize, ⟨[true], by simp; scalar_tac⟩⟩⟩, 0#usize, ⟨[], by simp⟩⟩

private def dag : formula.Formula :=
  ⟨0#usize, ⟨[.Top, .Imp 0#usize 0#usize], by simp; scalar_tac⟩⟩

private def subject : frontier.FrontierQuery :=
  ⟨observation, ⟨Intuit.Presentation.rawModel observation, dag, 0#usize, 2#usize⟩⟩

private def layout : dense.DenseLayout :=
  ⟨subject, 1#usize, 1#usize, 1#usize, 1#usize, 2#usize, 2#usize, 5#usize⟩

private def exclusions : Admission.Exclusions :=
  ⟨[some ⟨1#usize, 1#usize⟩, none], by simp; scalar_tac⟩

private def settled : dense.saturation.DenseSaturation :=
  ⟨layout, exclusions, 1#usize, 37#usize⟩

private def allowance (work : Std.Usize) : error.Limits :=
  ⟨1#usize, 0#usize, 2#usize, 8#usize, work⟩

private theorem recorded_valid : Intuit.Rows.Valid recorded := by
  refine ⟨?_, ?_, ?_⟩
  · intro i inside
    have same : i = 0 := by change i < 1 at inside; omega
    subst i
    simp [Intuit.Rows.PrefixAt, Intuit.Rows.boundary, Intuit.Rows.header, recorded]
  · decide
  · intro i inside
    change i < 0 at inside
    omega

private theorem observation_valid : Intuit.Presentation.Valid observation := by
  refine ⟨recorded_valid, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro source target
    have same : target = source := by
      apply Fin.ext
      have hs : source.val < 1 := source.isLt
      have ht : target.val < 1 := target.isLt
      omega
    subst target
    rw [MinervaOrder.Intuitionistic.Finite.Reachability.stage_refl]
    change [true].getD (source.val * 1 + source.val) false = true
    have zero : source.val = 0 := by have h : source.val < 1 := source.isLt; omega
    rw [zero]
    rfl
  · refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
    · intro source inside
      have zero : source = 0 := by change source < 1 at inside; omega
      subst source
      refine ⟨rfl, ?_⟩
      intro via viaInside target targetInside
      have viaZero : via = 0 := by change via < 1 at viaInside; omega
      have targetZero : target = 0 := by change target < 1 at targetInside; omega
      subst via target
      simp [Intuit.Frame.TransitiveAt, Intuit.Frame.access, observation]
    · intro source _ target _ atom impossible
      change atom < 0 at impossible
      omega

private theorem dag_valid : Intuit.Formula.Valid 0 dag.nodes := by
  intro i
  fin_cases i <;> simp [Intuit.Formula.NodeValid, dag]

private theorem subject_valid : Frontier.Query.Valid subject :=
  ⟨observation_valid, ⟨⟨rfl, dag_valid, by decide, by decide⟩, rfl⟩, rfl⟩

private theorem dimensions : Matches subject layout := by
  constructor
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private def basis : Exclusions.Basis layout := ⟨subject_valid, dimensions⟩

private theorem rows_values (index : Std.Usize) (i : Fin 2) (w : Fin 1) :
    Reconstruct.values ⟨layout, index⟩ subject_valid i w =
      if i.val = 0 then true else index.val.testBit 0 := by
  fin_cases i
  · rfl
  · fin_cases w
    change (Intuit.Presentation.semantic subject_valid.observation).boundaryImp
      (fun _ => true) (fun _ => true)
      (fun z => Reconstruct.input ⟨layout, index⟩ subject_valid 1 z) ⟨0, by decide⟩ = index.val.testBit 0
    have closed : ((Intuit.Presentation.semantic subject_valid.observation).rows ⟨0, by decide⟩).closed = false := by
      rw [Intuit.Presentation.semantic_closed]
      rfl
    rw [Presentation.boundaryImp, closed]
    simp only [Bool.false_eq_true, ite_false]
    rfl

private noncomputable abbrev rowsAt (index : Std.Usize) : dense.reconstruct.DenseRows :=
  ⟨⟨layout, index⟩, canonicalValues ⟨layout, index⟩ basis.checked, 0#usize⟩

private theorem row_content (index : Std.Usize) (i : Fin 2) :
    (rowsAt index).values.val.getD i.val false = if i.val = 0 then true else index.val.testBit 0 := by
  have content := canonicalValues_content ⟨layout, index⟩ basis.checked i ⟨0, by change 0 < 1; decide⟩
  change (rowsAt index).values.val.getD (i.val * 1 + 0) false =
    Reconstruct.values ⟨layout, index⟩ subject_valid i ⟨0, by change 0 < 1; decide⟩ at content
  simpa only [Nat.mul_one, Nat.add_zero] using content.trans (rows_values index i ⟨0, by decide⟩)

private theorem profile_view (index : Std.Usize) (inside : index.val < 2) :
    Profile.View (rowsAt index) 0#usize ⟨layout, index⟩ := by
  refine ⟨rfl, ⟨dimensions, inside⟩, ?_, ?_⟩
  · intro atom impossible
    change atom < 0 at impossible
    omega
  · intro node nodeInside implication
    have nodeBound : node < 2 := nodeInside
    have position : node = 1 := by
      by_cases zero : node = 0
      · subst node
        change false = true at implication
        cases implication
      · omega
    subst node
    change index.val.testBit 0 = (rowsAt index).values.val.getD 1 false
    exact (row_content index ⟨1, by decide⟩).symm

private theorem numbered_profile (index : Std.Usize) (inside : index.val < 2) :
    profileNumber (rowsAt index) basis.checked 0#usize = index.val :=
  (profile_index (rowsAt index) basis.checked 0#usize index (profile_view index inside)).symm

private theorem local_profile (index : Std.Usize) :
    Signature.Local (BoundaryCoverage.program (Profile.subject (rowsAt index)) basis.checked)
      (Profile.rowProfile (rowsAt index) basis.checked 0#usize) := by
  apply (Signature.local_iff_implications _ _).mpr
  intro reason _ holds
  cases reason with
  | inl earlier =>
      cases earlier with
      | inl empty => nomatch empty
      | inr empty => nomatch empty
  | inr last => exact holds

private theorem profile_value (index : Std.Usize) (inside : index.val < 2) (i : Fin 2) :
    Signature.values basis.code (Profile.rowProfile (rowsAt index) basis.checked 0#usize) i =
      if i.val = 0 then true else index.val.testBit 0 := by
  have numbered := Profile.numbered (rowsAt index) basis.checked 0#usize index (profile_view index inside)
  change (StorageNumbering.signatureIndex basis.code).symm
    (_root_.Intuit.Dense.Access.signatureIndex ⟨layout, index⟩ ⟨dimensions, inside⟩ basis.checked) =
      Profile.rowProfile (rowsAt index) basis.checked 0#usize at numbered
  have decoded := congrFun (Decode.semantic_values ⟨layout, index⟩ ⟨dimensions, inside⟩ basis.checked) i
  have same := congrArg (fun key => Signature.values basis.code key i) numbered
  have raw : Decode.values index.val dag.nodes dag_valid i =
      if i.val = 0 then true else index.val.testBit 0 := by fin_cases i <;> rfl
  exact same.symm.trans (decoded.symm.trans raw)

private def decodedAt (index : Std.Usize) : Slice Bool :=
  ⟨[true, index.val.testBit 0], by simp; scalar_tac⟩

private theorem profile_values (index : Std.Usize) (inside : index.val < 2) :
    profileValues (rowsAt index) basis.checked 0#usize = decodedAt index := by
  apply (profileValues_eq (rowsAt index) basis.checked 0#usize (decodedAt index) rfl ?_).symm
  intro i
  have raw : (decodedAt index).val.getD i.val false =
      if i.val = 0 then true else index.val.testBit 0 := by fin_cases i <;> rfl
  exact raw.trans (profile_value index inside i).symm

private theorem local_cost (index : Std.Usize) (inside : index.val < 2) :
    localProfileWork (rowsAt index) basis.checked 0#usize = 6 := by
  rw [localProfileWork, profile_values index inside]
  have lawful : Locality.Prefix dag.nodes (decodedAt index) 2 := by
    intro node inNodes
    by_cases zero : node = 0
    · subst node; rfl
    · have one : node = 1 := by omega
      subst node
      change (!index.val.testBit 0 || !true || true) = true
      simp
  change 2 + 2 + localityWork dag.nodes (decodedAt index) = 6
  rw [localityWork_of_prefix dag.nodes (decodedAt index) lawful]
  rfl

private theorem world_plan (index : Std.Usize) (inside : index.val < 2) :
    worldPlan (rowsAt index) basis.checked exclusions 0#usize =
      (6, if index.val = 0 then some (.Excluded 0#usize) else none) := by
  rw [worldPlan, if_pos (local_profile index), numbered_profile index inside,
    local_cost index inside]
  by_cases zero : index.val = 0
  · simp [zero, exclusions]
  · have one : index.val = 1 := by omega
    simp only [one, exclusions, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    change (6 + (search _ 0 0).1, _) = (6, none)
    rfl

private theorem worlds_plan (index : Std.Usize) (inside : index.val < 2) :
    worldsPlan (rowsAt index) basis.checked exclusions =
      (7, if index.val = 0 then some (.Excluded 0#usize) else none) := by
  have entry : worldEntry (rowsAt index) basis.checked exclusions 0 =
      (7, if index.val = 0 then some (.Excluded 0#usize) else none) := by
    have emitted := worldEntry_at (rowsAt index) basis.checked exclusions 0#usize (by change 0 < 1; decide)
    change worldEntry (rowsAt index) basis.checked exclusions 0 =
      (1 + (worldPlan (rowsAt index) basis.checked exclusions 0#usize).1,
        (worldPlan (rowsAt index) basis.checked exclusions 0#usize).2) at emitted
    rw [world_plan index inside] at emitted
    exact emitted
  change search (worldEntry (rowsAt index) basis.checked exclusions) 1 0 = _
  rw [search]
  simp only [entry]
  by_cases zero : index.val = 0 <;> simp [zero, search]

private theorem case_plan (index : Std.Usize) (inside : index.val < 2)
    (claim : dense.universal.DenseClaim) :
    casePlan ⟨layout, index⟩ basis.checked exclusions claim =
      if index.val.testBit 0 = (Cases.request claim).value then (4, some .Conclusion)
      else (11, if index.val = 0 then some (.Excluded 0#usize) else none) := by
  have root : Reconstruct.values (rowsAt index).assignment basis.checked
      (Evaluation.root (Frontier.Check.subject (Profile.subject (rowsAt index)) basis.checked))
      (BoundaryCoverage.point (Profile.subject (rowsAt index)) basis.checked) = index.val.testBit 0 := by
    exact rows_values index ⟨1, by decide⟩ ⟨0, by decide⟩
  change (4 + (selectPlan (rowsAt index) basis.checked exclusions claim).1,
    (selectPlan (rowsAt index) basis.checked exclusions claim).2) = _
  rw [selectPlan, root]
  by_cases sameValue : index.val.testBit 0 = (Cases.request claim).value
  · simp [sameValue]
  · simp only [sameValue, ite_false]
    rw [worlds_plan index inside]
    rfl

private theorem case_at_zero (claim : dense.universal.DenseClaim) :
    caseAt layout basis exclusions claim 0 =
      if (Cases.request claim).value = false then (4, some .Conclusion) else (11, some (.Excluded 0#usize)) := by
  have selected := caseAt_at layout basis exclusions claim 0#usize (by decide)
  change caseAt layout basis exclusions claim 0 = casePlan ⟨layout, 0#usize⟩ basis.checked exclusions claim at selected
  cases claim <;> exact selected.trans (case_plan 0#usize (by decide) _)

private theorem case_at_one (claim : dense.universal.DenseClaim) :
    caseAt layout basis exclusions claim 1 =
      if (Cases.request claim).value = true then (4, some .Conclusion) else (11, none) := by
  have selected := caseAt_at layout basis exclusions claim 1#usize (by decide)
  change caseAt layout basis exclusions claim 1 = casePlan ⟨layout, 1#usize⟩ basis.checked exclusions claim at selected
  cases claim <;> exact selected.trans (case_plan 1#usize (by decide) _)

private theorem forced_plan : scanPlan layout basis exclusions .Forced = (17, none) := by
  have zero : scanEntry layout basis exclusions .Forced 0 = (12, none) := by
    simp only [scanEntry, case_at_zero]
    rfl
  have one : scanEntry layout basis exclusions .Forced 1 = (5, none) := by
    simp only [scanEntry, case_at_one]
    rfl
  change search (scanEntry layout basis exclusions .Forced) 2 0 = _
  simp [search, zero, one]

private theorem notForced_plan : scanPlan layout basis exclusions .NotForced = (17, some 1) := by
  have zero : scanEntry layout basis exclusions .NotForced 0 = (5, none) := by
    simp only [scanEntry, case_at_zero]
    rfl
  have one : scanEntry layout basis exclusions .NotForced 1 = (12, some 1) := by
    simp only [scanEntry, case_at_one]
    rfl
  change search (scanEntry layout basis exclusions .NotForced) 2 0 = _
  simp [search, zero, one]

private def staleReasons : Slice dense.certificate.DenseReason :=
  ⟨[.Excluded core.num.Usize.MAX, .Excluded core.num.Usize.MAX, .Excluded core.num.Usize.MAX],
    by simp; scalar_tac⟩

private def shortReasons : Slice dense.certificate.DenseReason :=
  ⟨[.Excluded core.num.Usize.MAX], by simp; scalar_tac⟩

private def oldRows : Slice Bool := ⟨[true, false, true], by simp; scalar_tac⟩
private def oldScratch : Slice Bool := ⟨[false, true, false], by simp; scalar_tac⟩

private theorem ready (work : Std.Usize) :
    Preflight.Ready settled staleReasons oldRows oldScratch (allowance work) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 1 ≤ 1 ∧ 0 ≤ 0 ∧ 2 ≤ 2 ∧ 1 ≤ 8 ∧ 0 ≤ 8 ∧ 0 ≤ 8 ∧ 2 ≤ 8
    decide
  · change 2 ≤ 8; decide
  · change 2 ≤ 8; decide
  · change 2 ≤ 8; decide
  · change 2 ≤ 3; decide
  · change 2 ≤ 3; decide
  · change 2 ≤ 3; decide

private theorem preflight_none (work : Std.Usize) :
    Preflight.firstFailure settled staleReasons oldRows oldScratch (allowance work) = none :=
  (Preflight.firstFailure_none_iff _ _ _ _ _).mpr (ready work)

/-- All stored implication operands share node zero; the two numbered rows remain distinct. -/
theorem two_assignment_rows :
    Reconstruct.values ⟨layout, 0#usize⟩ basis.checked ⟨0, by decide⟩ ⟨0, by decide⟩ = true ∧
    Reconstruct.values ⟨layout, 0#usize⟩ basis.checked ⟨1, by decide⟩ ⟨0, by decide⟩ = false ∧
    Reconstruct.values ⟨layout, 1#usize⟩ basis.checked ⟨1, by decide⟩ ⟨0, by decide⟩ = true :=
by
  constructor
  · exact rows_values 0#usize ⟨0, by decide⟩ ⟨0, by decide⟩
  · constructor
    · exact (rows_values 0#usize ⟨1, by decide⟩ ⟨0, by decide⟩).trans (by decide)
    · exact (rows_values 1#usize ⟨1, by decide⟩ ⟨0, by decide⟩).trans (by decide)

theorem exact_reference_plans :
    scanPlan layout basis exclusions .Forced = (17, none) ∧
    scanPlan layout basis exclusions .NotForced = (17, some 1) := ⟨forced_plan, notForced_plan⟩

theorem independent_reference_bound : layout.cases.val * (1 + caseBound layout) = 24 := rfl

theorem storage_precedes_work_unchanged :
    intuit_dense_produce_cases_extraction_root settled .Forced shortReasons oldRows oldScratch (allowance 0#usize) =
      ok (.Err (.Storage 2#usize 1#usize), shortReasons, oldRows, oldScratch) :=
  Preflight.root_refusal settled .Forced shortReasons oldRows oldScratch (allowance 0#usize) _ rfl

theorem input_worlds_precede_cells_and_storage :
    intuit_dense_produce_cases_extraction_root settled .Forced shortReasons oldRows oldScratch
        ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩ =
      ok (.Err (.Budget .Worlds), shortReasons, oldRows, oldScratch) :=
  Preflight.root_refusal settled .Forced shortReasons oldRows oldScratch _ _ rfl

theorem cells_precede_storage_and_work :
    intuit_dense_produce_cases_extraction_root settled .Forced shortReasons oldRows oldScratch
        ⟨1#usize, 0#usize, 2#usize, 1#usize, 0#usize⟩ =
      ok (.Err (.Budget .Cells), shortReasons, oldRows, oldScratch) :=
  Preflight.root_refusal settled .Forced shortReasons oldRows oldScratch _ _ rfl

theorem stale_acceptance_iff (claim : dense.universal.DenseClaim) (work : Std.Usize) :
    (∃ receipt after table decoded,
      intuit_dense_produce_cases_extraction_root settled claim staleReasons oldRows oldScratch (allowance work) =
        ok (.Ok receipt, after, table, decoded)) ↔ 17 ≤ work.val := by
  rw [produce_accept_iff settled basis rfl claim staleReasons oldRows oldScratch (allowance work)]
  have cost : (scanPlan layout basis exclusions claim).1 = 17 := by
    cases claim
    · exact congrArg Prod.fst forced_plan
    · exact congrArg Prod.fst notForced_plan
  change Preflight.Ready settled staleReasons oldRows oldScratch (allowance work) ∧
    (scanPlan layout basis exclusions claim).1 ≤ work.val ↔ 17 ≤ work.val
  rw [cost]
  exact and_iff_right (ready work)

theorem work16_refusal_tails_and_retry :
    ∃ after table decoded,
      intuit_dense_produce_cases_extraction_root settled .Forced staleReasons oldRows oldScratch (allowance 16#usize) =
        ok (.Err Intuit.workRefusal, after, table, decoded) ∧
      ReasonsFrame staleReasons after 2 ∧ Intuit.Preserves oldRows table 0 2 ∧
      Intuit.Preserves oldScratch decoded 0 2 ∧
      ∃ receipt after1 table1 decoded1,
        intuit_dense_produce_cases_extraction_root settled .Forced after table decoded (allowance 17#usize) =
          ok (.Ok receipt, after1, table1, decoded1) := by
  obtain ⟨⟨result, after, table, decoded⟩, actual, reasonFrame, tableFrame, scratchFrame, outcome⟩ :=
    produce_run settled basis rfl .Forced staleReasons oldRows oldScratch (allowance 16#usize)
  simp only [preflight_none] at outcome
  cases result with
  | Err refusal =>
      have same := outcome.1
      subst refusal
      refine ⟨after, table, decoded, actual, reasonFrame, tableFrame, scratchFrame, ?_⟩
      exact produce_retry settled basis rfl .Forced staleReasons after oldRows oldScratch table decoded
        (allowance 16#usize) (ready _) actual 17#usize (by
          change (scanPlan layout basis exclusions .Forced).1 ≤ 17
          rw [forced_plan])
  | Ok receipt =>
      have impossible := (stale_acceptance_iff .Forced 16#usize).mp ⟨receipt, after, table, decoded, actual⟩
      change 17 ≤ 16 at impossible
      omega

private theorem reasons_two (after : Slice dense.certificate.DenseReason)
    (receipt : dense.production.DenseCoverage)
    (contents : receipt.reasons.val = after.val.take 2) (length : receipt.reasons.val.length = 2)
    (produced : ProducedPrefix layout basis exclusions .Forced after 2) :
    receipt.reasons.val = [.Excluded 0#usize, .Conclusion] := by
  have first := produced ⟨0, by decide⟩ (by decide)
  have second := produced ⟨1, by decide⟩ (by decide)
  rw [case_at_zero] at first
  rw [case_at_one] at second
  change some (.Excluded 0#usize) = some (after.val.getD 0 .Conclusion) at first
  change some .Conclusion = some (after.val.getD 1 .Conclusion) at second
  have firstRead := Option.some.inj first.symm
  have secondRead := Option.some.inj second.symm
  apply List.ext_getElem (by simpa using length)
  intro n left right
  have bounded : n < 2 := by omega
  have read : receipt.reasons.val.getD n .Conclusion = after.val.getD n .Conclusion := by
    rw [contents]
    simp only [List.getD, List.getElem?_take, bounded, ite_true]
  by_cases zero : n = 0
  · subst n
    have selected := read.trans firstRead
    change receipt.reasons.val[0] = .Excluded 0#usize
    simpa only [List.getD_eq_getElem (hn := left)] using selected
  · have one : n = 1 := by omega
    subst n
    have selected := read.trans secondRead
    change receipt.reasons.val[1] = .Conclusion
    simpa only [List.getD_eq_getElem (hn := left)] using selected

theorem forced17_exact_retained_coverage :
    ∃ receipt after table decoded,
      intuit_dense_produce_cases_extraction_root settled .Forced staleReasons oldRows oldScratch (allowance 17#usize) =
        ok (.Ok (.Covered receipt), after, table, decoded) ∧
      receipt.saturation = settled ∧ receipt.claim = .Forced ∧ receipt.work.val = 17 ∧
      receipt.reasons.val = [.Excluded 0#usize, .Conclusion] ∧
      RuntimeOutcome settled basis .Forced staleReasons oldRows oldScratch (allowance 17#usize)
        (.Ok (.Covered receipt), after, table, decoded) := by
  obtain ⟨candidate, after, table, decoded, accepted⟩ := (stale_acceptance_iff .Forced 17#usize).mpr (by decide)
  obtain ⟨quadruple, actual, runtime⟩ := produce_run settled basis rfl .Forced staleReasons oldRows oldScratch (allowance 17#usize)
  rw [accepted] at actual
  cases actual
  have outcome := runtime.2.2.2
  simp only [preflight_none] at outcome
  cases candidate with
  | Covered receipt =>
      obtain ⟨retained, claim, cost, _, contents, length, _, produced⟩ := outcome
      refine ⟨receipt, after, table, decoded, accepted, retained, claim, ?_,
        reasons_two after receipt contents length produced, runtime⟩
      exact cost.trans (congrArg Prod.fst forced_plan)
  | Counterassignment receipt =>
      have stop : scanStop layout basis exclusions .Forced = 2 := by rw [scanStop, forced_plan]; rfl
      have position := outcome.2.2.2.2.2.1
      have inside := outcome.2.2.2.2.2.2.1
      change receipt.assignment.index.val = scanStop layout basis exclusions .Forced at position
      change receipt.assignment.index.val < 2 at inside
      omega

theorem notForced17_first_counterassignment_root_true :
    ∃ receipt after table decoded,
      intuit_dense_produce_cases_extraction_root settled .NotForced staleReasons oldRows oldScratch (allowance 17#usize) =
        ok (.Ok (.Counterassignment receipt), after, table, decoded) ∧
      receipt.saturation = settled ∧ receipt.claim = .NotForced ∧ receipt.work.val = 17 ∧
      receipt.assignment.layout = layout ∧ receipt.assignment.index.val = 1 ∧
      table.val.getD 1 false = true ∧
      RuntimeOutcome settled basis .NotForced staleReasons oldRows oldScratch (allowance 17#usize)
        (.Ok (.Counterassignment receipt), after, table, decoded) := by
  obtain ⟨candidate, after, table, decoded, accepted⟩ := (stale_acceptance_iff .NotForced 17#usize).mpr (by decide)
  obtain ⟨quadruple, actual, runtime⟩ := produce_run settled basis rfl .NotForced staleReasons oldRows oldScratch (allowance 17#usize)
  rw [accepted] at actual
  cases actual
  have outcome := runtime.2.2.2
  simp only [preflight_none] at outcome
  have stop : scanStop layout basis exclusions .NotForced = 1 := by rw [scanStop, notForced_plan]; rfl
  cases candidate with
  | Covered receipt =>
      have all := outcome.2.2.2.2.2.2.1
      change scanStop layout basis exclusions .NotForced = 2 at all
      omega
  | Counterassignment receipt =>
      obtain ⟨retained, claim, cost, _, selectedLayout, selectedIndex, _, _, _, meaning⟩ := outcome
      have index : receipt.assignment.index = 1#usize := UScalar.eq_of_val_eq (selectedIndex.trans stop)
      have root := meaning ⟨1, by change 1 < 2; decide⟩ ⟨0, by change 0 < 1; decide⟩
      rw [index] at root
      have rootValue := rows_values 1#usize ⟨1, by decide⟩ ⟨0, by decide⟩
      refine ⟨receipt, after, table, decoded, accepted, retained, claim,
        cost.trans (congrArg Prod.fst notForced_plan), selectedLayout, selectedIndex.trans stop, ?_, runtime⟩
      exact root.trans rootValue

private theorem queried :
    frontier.Presentation.frontier_query observation dag 0#usize = ok (.Ok subject) := by
  have raw : query.Model.query (Intuit.Presentation.rawModel observation) dag 0#usize =
      ok (.Ok subject.query) := by
    apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
    · change 0 < 1; decide
    · change 2 ≤ core.num.Usize.MAX.val; scalar_tac
  simp only [frontier.Presentation.frontier_query, presentation.Presentation.model,
    reachability.Reachability.impl.frame, bind_tc_ok, raw,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem layout_equal (actual : dense.DenseLayout) (same : Matches subject actual) :
    actual = layout := by
  rcases actual with ⟨retained, implications, pending, signaturesWidth, assignmentsWidth,
    signatureCount, assignmentCount, sizing⟩
  rcases same with ⟨subjectEq, impEq, pendingEq, sigWidthEq, caseWidthEq, sigEq, caseEq, workEq⟩
  have imp : implications = 1#usize := UScalar.eq_of_val_eq impEq
  have pend : pending = 1#usize := UScalar.eq_of_val_eq pendingEq
  have sigWidth : signaturesWidth = 1#usize := UScalar.eq_of_val_eq sigWidthEq
  have caseWidth : assignmentsWidth = 1#usize := UScalar.eq_of_val_eq caseWidthEq
  have sig : signatureCount = 2#usize := UScalar.eq_of_val_eq sigEq
  have casesEq : assignmentCount = 2#usize := UScalar.eq_of_val_eq caseEq
  have workEq : sizing = 5#usize := UScalar.eq_of_val_eq workEq
  change retained = subject at subjectEq
  subst retained implications pending signaturesWidth assignmentsWidth signatureCount assignmentCount sizing
  rfl

private theorem sized :
    dense.FrontierQuery.dense_layout subject (allowance 256#usize) = ok (.Ok layout) := by
  have fits : Ready subject (allowance 256#usize) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 1 ≤ 1 ∧ 0 ≤ 0 ∧ 2 ≤ 2 ∧ 1 ≤ 8 ∧ 0 ≤ 8 ∧ 0 ≤ 8 ∧ 2 ≤ 8
      decide
    · change 2 ≤ 8; decide
    · change 2 ≤ 8; decide
    · change 5 ≤ 256; decide
  obtain ⟨actual, run⟩ := (layout_accept_iff _ _).mpr fits
  have same := layout_equal actual (layout_sound _ _ _ run).1
  simpa only [same] using run

private def initialExclusions : Admission.Exclusions := ⟨[none, none, none], by simp; scalar_tac⟩

/-- A concrete admitted construction supplies completeness for all subsequent producer limits. -/
theorem actual_construction_total :
    ∃ self saturated values,
      frontier.Presentation.frontier_query observation dag 0#usize = ok (.Ok subject) ∧
      dense.FrontierQuery.dense_layout subject (allowance 256#usize) = ok (.Ok layout) ∧
      intuit_dense_saturate_extraction_root layout initialExclusions oldScratch (allowance 256#usize) =
        ok (.Ok self, saturated, values) ∧ self.layout = layout ∧
      ∃ ownBasis : Exclusions.Basis self.layout, ∃ table : Saturation.CompleteTable ownBasis self.exclusions,
        ∀ claim reasons reconstruction decoded limits,
          ∃ quadruple,
            intuit_dense_produce_cases_extraction_root self claim reasons reconstruction decoded limits = ok quadruple ∧
            RuntimeOutcome self ownBasis claim reasons reconstruction decoded limits quadruple ∧
            SemanticOutcome self ownBasis table claim quadruple := by
  have preflight : Saturation.firstFailure layout initialExclusions oldScratch (allowance 256#usize) = none := rfl
  have budget : Saturation.work basis ≤ (allowance 256#usize).work.val := by
    change 113 ≤ 256
    decide
  obtain ⟨self, saturated, values, accepted⟩ :=
    Saturation.sufficient basis initialExclusions oldScratch (allowance 256#usize) preflight budget
  obtain ⟨retained, _, ownBasis, table, _⟩ :=
    constructed observation observation_valid dag dag_valid (by decide) 0#usize subject queried
      (allowance 256#usize) layout sized initialExclusions saturated oldScratch values
      (allowance 256#usize) self accepted .Forced staleReasons oldRows oldScratch (allowance 0#usize)
  refine ⟨self, saturated, values, queried, sized, accepted, retained, ownBasis, table, ?_⟩
  intro claim reasons reconstruction decoded limits
  exact produce_semantic_run self ownBasis table claim reasons reconstruction decoded limits

end Minerva.Verification.Intuit.DenseProduction.Examples

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.two_assignment_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.two_assignment_rows

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.exact_reference_plans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.exact_reference_plans

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.independent_reference_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.independent_reference_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.storage_precedes_work_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.storage_precedes_work_unchanged

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.input_worlds_precede_cells_and_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.input_worlds_precede_cells_and_storage

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.cells_precede_storage_and_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.cells_precede_storage_and_work

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.stale_acceptance_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.stale_acceptance_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.work16_refusal_tails_and_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.work16_refusal_tails_and_retry

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.forced17_exact_retained_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.forced17_exact_retained_coverage

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.notForced17_first_counterassignment_root_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.notForced17_first_counterassignment_root_true

/-- info: 'Minerva.Verification.Intuit.DenseProduction.Examples.actual_construction_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.Examples.actual_construction_total
