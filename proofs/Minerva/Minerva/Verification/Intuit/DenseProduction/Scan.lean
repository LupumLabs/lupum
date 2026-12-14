import Minerva.Verification.Intuit.DenseProduction.Selection

/-! Every numbered assignment is visited in order with one charged allowance. -/

namespace Minerva.Verification.Intuit.DenseProduction

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open _root_.Intuit _root_.Intuit.Dense
open MinervaOrder.Intuitionistic.Finite

noncomputable def caseAt (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) (position : ℕ) :
    ℕ × Option dense.certificate.DenseReason :=
  if inside : position < layout.cases.val then
    casePlan ⟨layout, ⟨position, by have := layout.cases.hmax; omega⟩⟩ basis.checked exclusions claim
  else (0, none)

noncomputable def scanEntry (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) (position : ℕ) :
    ℕ × Option ℕ :=
  let selected := caseAt layout basis exclusions claim position
  (1 + selected.1, if selected.2.isNone then some position else none)

noncomputable def scanPlan (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) : ℕ × Option ℕ :=
  search (scanEntry layout basis exclusions claim) layout.cases.val 0

noncomputable def scanStop (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) : ℕ :=
  (scanPlan layout basis exclusions claim).2.getD layout.cases.val

theorem caseAt_at (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) (position : Std.Usize)
    (inside : position.val < layout.cases.val) :
    caseAt layout basis exclusions claim position.val =
      casePlan ⟨layout, position⟩ basis.checked exclusions claim := by
  unfold caseAt
  rw [dif_pos inside]
  have rawSame : (⟨position.val, by have := layout.cases.hmax; omega⟩ : Std.Usize) = position :=
    UScalar.eq_of_val_eq rfl
  simp only [rawSame]

def ReasonsFrame (before after : Slice dense.certificate.DenseReason) (stop : ℕ) : Prop :=
  after.val.length = before.val.length ∧ ∀ i, stop ≤ i →
    after.val.getD i .Conclusion = before.val.getD i .Conclusion

theorem reasons_frame_refl (reasons : Slice dense.certificate.DenseReason) (stop : ℕ) :
    ReasonsFrame reasons reasons stop := ⟨rfl, fun _ _ => rfl⟩

theorem reasons_value_update (reasons : Slice dense.certificate.DenseReason) (index queried : ℕ)
    (value : dense.certificate.DenseReason) (inside : index < reasons.val.length) :
    (reasons.setAtNat index value).val.getD queried .Conclusion =
      if index = queried then value else reasons.val.getD queried .Conclusion := by
  simp only [Slice.setAtNat, List.getD, List.getElem?_set, inside, ite_true]
  split <;> simp_all

theorem reasons_frame_update {before current : Slice dense.certificate.DenseReason} {stop index : ℕ}
    (value : dense.certificate.DenseReason) (preserved : ReasonsFrame before current stop)
    (active : index < stop) (inside : index < current.val.length) :
    ReasonsFrame before (current.setAtNat index value) stop := by
  refine ⟨by simpa only [Slice.setAtNat, List.length_set] using preserved.1, ?_⟩
  intro queried outside
  rw [reasons_value_update current index queried value inside, if_neg (by omega)]
  exact preserved.2 queried outside

noncomputable def ProducedPrefix (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim)
    (reasons : Slice dense.certificate.DenseReason) (stop : ℕ) : Prop :=
  ∀ i : Fin layout.cases.val, i.val < stop →
    (caseAt layout basis exclusions claim i.val).2 = some (reasons.val.getD i.val .Conclusion)

theorem scanStop_spec (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) :
    scanStop layout basis exclusions claim ≤ layout.cases.val ∧
      (∀ i, i < scanStop layout basis exclusions claim →
        (caseAt layout basis exclusions claim i).2 ≠ none) ∧
      (scanStop layout basis exclusions claim < layout.cases.val →
        (caseAt layout basis exclusions claim (scanStop layout basis exclusions claim)).2 = none) := by
  classical
  let entry := scanEntry layout basis exclusions claim
  let plan := scanPlan layout basis exclusions claim
  cases choice : plan.2 with
  | none =>
      have completed : scanStop layout basis exclusions claim = layout.cases.val := by
        simp only [scanStop, ←show plan = scanPlan layout basis exclusions claim from rfl, choice, Option.getD_none]
      obtain all := (search_none_iff entry layout.cases.val 0).mp choice
      refine ⟨by rw [completed], ?_, by rw [completed]; omega⟩
      intro i inside missing
      have absent := all i (Nat.zero_le _) (by rw [completed] at inside; omega)
      simp only [entry, scanEntry, missing, Option.isNone_none, ite_true] at absent
      cases absent
  | some index =>
      obtain ⟨position, _, inside, selected, earlier⟩ := search_some entry layout.cases.val 0 index choice
      have missing : (caseAt layout basis exclusions claim position).2 = none := by
        by_contra present
        have flag : (caseAt layout basis exclusions claim position).2.isNone = false := by
          cases candidate : (caseAt layout basis exclusions claim position).2 <;> simp_all
        simp only [entry, scanEntry, flag, Bool.false_eq_true, ite_false] at selected
        cases selected
      have same : position = index := by
        simpa only [entry, scanEntry, missing, Option.isNone_none, ite_true, Option.some.injEq] using selected
      subst index
      have stopped : scanStop layout basis exclusions claim = position := by
        simp only [scanStop, ←show plan = scanPlan layout basis exclusions claim from rfl, choice, Option.getD_some]
      refine ⟨by rw [stopped]; omega, ?_, ?_⟩
      · intro i before absent
        have noHit := earlier i (Nat.zero_le _) (by rw [stopped] at before; exact before)
        simp only [entry, scanEntry, absent, Option.isNone_none, ite_true] at noHit
        cases noHit
      · intro _; simpa only [stopped] using missing

theorem scanPlan_bound (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim) :
    (scanPlan layout basis exclusions claim).1 ≤ layout.cases.val * (1 + caseBound layout) := by
  apply search_bound (scanEntry layout basis exclusions claim) layout.cases.val 0 (1 + caseBound layout)
  intro position _ before
  have inside : position < layout.cases.val := by omega
  simp only [scanEntry, caseAt, dif_pos inside]
  have bound : (casePlan
      (⟨layout, ⟨position, by have := layout.cases.hmax; omega⟩⟩ : dense.access.DenseAssignment)
      basis.checked exclusions claim).1 ≤ caseBound layout :=
    casePlan_bound _ basis.checked exclusions claim
  exact Nat.add_le_add_left bound 1

noncomputable def ScanOutcome (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (claim : dense.universal.DenseClaim)
    (reasons : Slice dense.certificate.DenseReason) (reconstruction scratch : Slice Bool)
    (initial : error.Budget)
    (quadruple : core.result.Result (Std.Usize × error.Budget) error.Refusal ×
      Slice dense.certificate.DenseReason × Slice Bool × Slice Bool) : Prop :=
  ReasonsFrame reasons quadruple.2.1 layout.cases.val ∧
  Intuit.Preserves reconstruction quadruple.2.2.1 0 layout.subject.query.cells.val ∧
  Intuit.Preserves scratch quadruple.2.2.2 0 layout.subject.query.formula.nodes.val.length ∧
  match quadruple.1 with
  | .Err refusal => refusal = Intuit.workRefusal ∧ initial.remaining.val < (scanPlan layout basis exclusions claim).1
  | .Ok (position, rest) =>
      position.val = scanStop layout basis exclusions claim ∧
      rest.remaining.val + (scanPlan layout basis exclusions claim).1 = initial.remaining.val ∧
      ProducedPrefix layout basis exclusions claim quadruple.2.1 position.val ∧
      (position.val < layout.cases.val → BufferMeaning ⟨layout, position⟩ basis.checked quadruple.2.2.1)

set_option maxHeartbeats 800000 in
theorem scan_run (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (length : exclusions.val.length = layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool)
    (reasonCapacity : layout.cases.val ≤ reasons.val.length)
    (capacity : layout.subject.query.cells.val ≤ reconstruction.val.length)
    (scratchCapacity : layout.subject.query.formula.nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) :
    ∃ quadruple, dense.production.scan layout exclusions claim reasons reconstruction scratch initial = ok quadruple ∧
      ScanOutcome layout basis exclusions claim reasons reconstruction scratch initial quadruple := by
  classical
  unfold dense.production.scan dense.production.scan_loop
  let entry := scanEntry layout basis exclusions claim
  let full := scanPlan layout basis exclusions claim
  let suffix := fun position => search entry (layout.cases.val - position) position
  let inv := fun state : Std.Usize × Slice dense.certificate.DenseReason × Slice Bool × Slice Bool × error.Budget =>
    state.1.val ≤ layout.cases.val ∧
    ReasonsFrame reasons state.2.1 layout.cases.val ∧
    Intuit.Preserves reconstruction state.2.2.1 0 layout.subject.query.cells.val ∧
    Intuit.Preserves scratch state.2.2.2.1 0 layout.subject.query.formula.nodes.val.length ∧
    state.2.2.2.2.remaining.val + full.1 = initial.remaining.val + (suffix state.1.val).1 ∧
    full.2 = (suffix state.1.val).2 ∧
    ProducedPrefix layout basis exclusions claim state.2.1 state.1.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => layout.cases.val - state.1.val)
  · rintro ⟨position, current, table, decoded, budget⟩
      ⟨bound, reasonsFrame, tableFrame, decodedFrame, spent, answer, produced⟩
    dsimp only at bound reasonsFrame tableFrame decodedFrame spent answer produced ⊢
    rw [dense.production.scan_loop.body, Access.assignment_selection]
    by_cases inside : position.val < layout.cases.val
    · have count : layout.cases.val - position.val = (layout.cases.val - (position.val + 1)) + 1 := by omega
      have suffixStep : suffix position.val =
          match (entry position.val).2 with
          | some value => ((entry position.val).1, some value)
          | none => ((entry position.val).1 + (suffix (position.val + 1)).1,
              (suffix (position.val + 1)).2) := by
        dsimp [suffix]
        rw [count, search]
        cases (entry position.val).2 <;> rfl
      have caseAtPosition := caseAt_at layout basis exclusions claim position inside
      have entryCost : (entry position.val).1 =
          1 + (casePlan ⟨layout, position⟩ basis.checked exclusions claim).1 := by
        simp only [entry, scanEntry, caseAtPosition]
      have minimum : 1 + (casePlan ⟨layout, position⟩ basis.checked exclusions claim).1 ≤ (suffix position.val).1 := by
        have lower := search_cost_ge entry (layout.cases.val - position.val) position.val (by omega)
        simpa only [entryCost] using lower
      simp only [inside, ite_true, bind_tc_ok]
      obtain ⟨charged, chargeRun, chargeCost⟩ := Intuit.spend budget
      rw [chargeRun]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases charged with
      | Err refusal =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok, spec_ok]
          change ReasonsFrame reasons current layout.cases.val ∧
            Intuit.Preserves reconstruction table 0 layout.subject.query.cells.val ∧
            Intuit.Preserves scratch decoded 0 layout.subject.query.formula.nodes.val.length ∧
            refusal = Intuit.workRefusal ∧ initial.remaining.val < full.1
          exact ⟨reasonsFrame, tableFrame, decodedFrame, chargeCost.1, by have := chargeCost.2; omega⟩
      | Ok middle =>
          simp only [bind_tc_ok]
          obtain ⟨⟨result, after, scratchAfter⟩, actual, rowFrame, scratchFrame, outcome, contents⟩ :=
            case_run ⟨layout, position⟩ basis inside exclusions length claim table decoded
              (by rw [tableFrame.1]; exact capacity)
              (by rw [decodedFrame.1]; exact scratchCapacity) middle
          rw [actual]
          simp only [bind_tc_ok, uncurry_apply_pair]
          have allTable := Intuit.preserves_trans tableFrame rowFrame
          have allDecoded := Intuit.preserves_trans decodedFrame scratchFrame
          have charged : middle.remaining.val + 1 = budget.remaining.val := chargeCost
          cases result with
          | Err refusal =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok, spec_ok]
              change ReasonsFrame reasons current layout.cases.val ∧
                Intuit.Preserves reconstruction after 0 layout.subject.query.cells.val ∧
                Intuit.Preserves scratch scratchAfter 0 layout.subject.query.formula.nodes.val.length ∧
                refusal = Intuit.workRefusal ∧ initial.remaining.val < full.1
              have short : middle.remaining.val < (casePlan ⟨layout, position⟩ basis.checked exclusions claim).1 := outcome.2
              exact ⟨reasonsFrame, allTable, allDecoded, outcome.1, by omega⟩
          | Ok pair =>
              rcases pair with ⟨reason, rest⟩
              obtain ⟨same, caseSpent⟩ := outcome
              simp only [bind_tc_ok, uncurry_apply_pair]
              cases reason with
              | none =>
                  simp only [spec_ok]
                  have absent : (entry position.val).2 = some position.val := by
                    simp only [entry, scanEntry, caseAtPosition, ←same, Option.isNone_none, ite_true]
                  rw [absent] at suffixStep
                  have suffixCost : (suffix position.val).1 =
                      1 + (casePlan ⟨layout, position⟩ basis.checked exclusions claim).1 := by
                    simpa only [entryCost] using
                      congrArg (fun p : ℕ × Option ℕ => p.1) suffixStep
                  have suffixAnswer : (suffix position.val).2 = some position.val :=
                    congrArg (fun p : ℕ × Option ℕ => p.2) suffixStep
                  have stopped : scanStop layout basis exclusions claim = position.val := by
                    simp only [scanStop, ←show full = scanPlan layout basis exclusions claim from rfl,
                      answer.trans suffixAnswer, Option.getD_some]
                  change ReasonsFrame reasons current layout.cases.val ∧
                    Intuit.Preserves reconstruction after 0 layout.subject.query.cells.val ∧
                    Intuit.Preserves scratch scratchAfter 0 layout.subject.query.formula.nodes.val.length ∧
                    position.val = scanStop layout basis exclusions claim ∧
                    rest.remaining.val + full.1 = initial.remaining.val ∧
                    ProducedPrefix layout basis exclusions claim current position.val ∧
                    (position.val < layout.cases.val → BufferMeaning ⟨layout, position⟩ basis.checked after)
                  exact ⟨reasonsFrame, allTable, allDecoded, stopped.symm, by omega, produced, fun _ => contents⟩
              | some reason =>
                  simp only []
                  have fits : position.val < current.val.length := by rw [reasonsFrame.1]; omega
                  rw [Intuit.slice_update current position reason fits]
                  obtain ⟨next, advanced, nextSpec⟩ := spec_imp_exists
                    (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := layout.cases.hmax; scalar_tac))
                  have nextPosition : next.val = position.val + 1 := by simpa using nextSpec
                  rw [advanced]
                  simp only [bind_tc_ok]
                  change inv (next, current.setAtNat position.val reason, after, scratchAfter, rest) ∧
                    layout.cases.val - next.val < layout.cases.val - position.val
                  have noHit : (entry position.val).2 = none := by
                    simp only [entry, scanEntry, caseAtPosition, ←same, Option.isNone_some, Bool.false_eq_true, ite_false]
                  rw [noHit] at suffixStep
                  have suffixCost : (suffix position.val).1 =
                      1 + (casePlan ⟨layout, position⟩ basis.checked exclusions claim).1 +
                        (suffix (position.val + 1)).1 := by
                    simpa only [entryCost] using
                      congrArg (fun p : ℕ × Option ℕ => p.1) suffixStep
                  have suffixAnswer : (suffix position.val).2 = (suffix (position.val + 1)).2 := by
                    simpa only [] using (congrArg (fun p : ℕ × Option ℕ => p.2) suffixStep)
                  dsimp only [inv]
                  refine ⟨⟨by omega, reasons_frame_update reason reasonsFrame inside fits,
                    allTable, allDecoded, ?_, ?_, ?_⟩, by omega⟩
                  · rw [nextPosition]; omega
                  · rw [nextPosition]; exact answer.trans suffixAnswer
                  · intro i before
                    by_cases earlier : i.val < position.val
                    · rw [reasons_value_update current position.val i.val reason fits, if_neg (by omega)]
                      exact produced i earlier
                    · have equal : i.val = position.val := by omega
                      rw [equal, reasons_value_update current position.val position.val reason fits, if_pos rfl,
                        caseAtPosition]
                      exact same.symm
    · have finished : position.val = layout.cases.val := by omega
      simp only [inside, ite_false, bind_tc_ok, spec_ok]
      have atEnd : suffix position.val = (0, none) := by simp [suffix, finished, search]
      rw [atEnd] at spent answer
      have stopped : scanStop layout basis exclusions claim = layout.cases.val := by
        simp only [scanStop, ←show full = scanPlan layout basis exclusions claim from rfl,
          answer, Option.getD_none]
      change ReasonsFrame reasons current layout.cases.val ∧
        Intuit.Preserves reconstruction table 0 layout.subject.query.cells.val ∧
        Intuit.Preserves scratch decoded 0 layout.subject.query.formula.nodes.val.length ∧
        position.val = scanStop layout basis exclusions claim ∧
        budget.remaining.val + full.1 = initial.remaining.val ∧
        ProducedPrefix layout basis exclusions claim current position.val ∧
        (position.val < layout.cases.val → BufferMeaning ⟨layout, position⟩ basis.checked table)
      exact ⟨reasonsFrame, tableFrame, decodedFrame, finished.trans stopped.symm,
        by dsimp only at spent; omega, produced, by omega⟩
  · exact ⟨by simp, reasons_frame_refl _ _, Intuit.preserves_refl _ _ _, Intuit.preserves_refl _ _ _,
      by simp [full, scanPlan, suffix, entry], rfl, fun _ impossible => by cases impossible⟩

theorem scan_accept_iff (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (length : exclusions.val.length = layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool)
    (reasonCapacity : layout.cases.val ≤ reasons.val.length)
    (capacity : layout.subject.query.cells.val ≤ reconstruction.val.length)
    (scratchCapacity : layout.subject.query.formula.nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) :
    (∃ position rest after table decoded,
      dense.production.scan layout exclusions claim reasons reconstruction scratch initial =
        ok (.Ok (position, rest), after, table, decoded)) ↔
      (scanPlan layout basis exclusions claim).1 ≤ initial.remaining.val := by
  obtain ⟨⟨result, after, table, decoded⟩, actual, _, _, _, outcome⟩ :=
    scan_run layout basis exclusions length claim reasons reconstruction scratch
      reasonCapacity capacity scratchCapacity initial
  cases result with
  | Err refusal =>
      constructor
      · rintro ⟨position, rest, after1, table1, decoded1, accepted⟩
        rw [accepted] at actual
        cases actual
      · intro enough
        have short := outcome.2
        omega
  | Ok pair =>
      rcases pair with ⟨position, rest⟩
      exact iff_of_true ⟨position, rest, after, table, decoded, actual⟩ (by have := outcome.2.1; omega)

theorem scan_accept_of_bound (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (length : exclusions.val.length = layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons : Slice dense.certificate.DenseReason)
    (reconstruction scratch : Slice Bool)
    (reasonCapacity : layout.cases.val ≤ reasons.val.length)
    (capacity : layout.subject.query.cells.val ≤ reconstruction.val.length)
    (scratchCapacity : layout.subject.query.formula.nodes.val.length ≤ scratch.val.length)
    (initial : error.Budget) (enough : layout.cases.val * (1 + caseBound layout) ≤ initial.remaining.val) :
    ∃ position rest after table decoded,
      dense.production.scan layout exclusions claim reasons reconstruction scratch initial =
        ok (.Ok (position, rest), after, table, decoded) :=
  (scan_accept_iff layout basis exclusions length claim reasons reconstruction scratch
    reasonCapacity capacity scratchCapacity initial).mpr
      ((scanPlan_bound layout basis exclusions claim).trans enough)

theorem scan_retry (layout : dense.DenseLayout) (basis : Exclusions.Basis layout)
    (exclusions : Admission.Exclusions) (length : exclusions.val.length = layout.signatures.val)
    (claim : dense.universal.DenseClaim) (reasons after : Slice dense.certificate.DenseReason)
    (reconstruction scratch table decoded : Slice Bool)
    (reasonCapacity : layout.cases.val ≤ reasons.val.length)
    (capacity : layout.subject.query.cells.val ≤ reconstruction.val.length)
    (scratchCapacity : layout.subject.query.formula.nodes.val.length ≤ scratch.val.length)
    (initial retry : error.Budget) (refusal : error.Refusal)
    (failed : dense.production.scan layout exclusions claim reasons reconstruction scratch initial =
      ok (.Err refusal, after, table, decoded))
    (enough : (scanPlan layout basis exclusions claim).1 ≤ retry.remaining.val) :
    ∃ position rest after1 table1 decoded1,
      dense.production.scan layout exclusions claim after table decoded retry =
        ok (.Ok (position, rest), after1, table1, decoded1) := by
  obtain ⟨pair, actual, reasonsFrame, tableFrame, decodedFrame, _⟩ :=
    scan_run layout basis exclusions length claim reasons reconstruction scratch
      reasonCapacity capacity scratchCapacity initial
  rw [failed] at actual
  cases actual
  exact (scan_accept_iff layout basis exclusions length claim after table decoded
    (by rw [reasonsFrame.1]; exact reasonCapacity)
    (by rw [tableFrame.1]; exact capacity)
    (by rw [decodedFrame.1]; exact scratchCapacity) retry).mpr enough

end Minerva.Verification.Intuit.DenseProduction

/-- info: 'Minerva.Verification.Intuit.DenseProduction.caseAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.caseAt

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scanEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scanEntry

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scanPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scanPlan

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scanStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scanStop

/-- info: 'Minerva.Verification.Intuit.DenseProduction.caseAt_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.caseAt_at

/-- info: 'Minerva.Verification.Intuit.DenseProduction.ReasonsFrame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.ReasonsFrame

/-- info: 'Minerva.Verification.Intuit.DenseProduction.reasons_frame_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.reasons_frame_refl

/-- info: 'Minerva.Verification.Intuit.DenseProduction.reasons_value_update' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.reasons_value_update

/-- info: 'Minerva.Verification.Intuit.DenseProduction.reasons_frame_update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.reasons_frame_update

/-- info: 'Minerva.Verification.Intuit.DenseProduction.ProducedPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.ProducedPrefix

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scanStop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scanStop_spec

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scanPlan_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scanPlan_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.ScanOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.ScanOutcome

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scan_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scan_run

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scan_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scan_accept_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scan_accept_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scan_accept_of_bound

/-- info: 'Minerva.Verification.Intuit.DenseProduction.scan_retry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.scan_retry
