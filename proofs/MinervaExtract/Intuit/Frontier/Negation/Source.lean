import Intuit.Frontier.Negation.SourceSpec

/-! Each actual source visit discharges its own obligation under one allowance. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result WP intuit

private theorem charged (limit remaining used : Std.Usize)
    (available : remaining.val ≤ limit.val) (bounded : used.val ≤ remaining.val) :
    ∃ rest total, remaining - used = ok rest ∧ limit - rest = ok total ∧
      total.val = limit.val - remaining.val + used.val ∧ total.val ≤ limit.val := by
  obtain ⟨rest, subtractUsed, restValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := remaining) (y := used) (by scalar_tac))
  obtain ⟨total, subtractRest, totalValue⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := limit) (y := rest) (by scalar_tac))
  exact ⟨rest, total, subtractUsed, subtractRest, by have := restValue.1; have := totalValue.1; omega,
    by have := totalValue.1; omega⟩

variable {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits}
  {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
  {encodingLimits : error.Limits} {encoding : cnf.Cnf}

theorem source_run (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok Q.query.formula))
    (encoded : intuit_cnf_encode_extraction_root Q.query.formula ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (proofs : frontier.negation.FrontierProofs) (position : Std.Usize)
    (positionBound : position.val ≤ proofs.entries.val.length)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits) :
    ∃ result afterAssignments afterTrail afterEvaluation,
      frontier.negation.check_source encoding Q source proofs position scratch limits =
        ok (result, afterAssignments, afterTrail, afterEvaluation) ∧
      SourcePost encoding Q valid source inside proofs position scratch limits
        result afterAssignments afterTrail afterEvaluation := by
  obtain ⟨built, builtRun, construction⟩ :=
    Cnf.constructed_formula atoms nodes formulaLimits Q.query.formula formed ends baseLiterals encodingLimits
  rw [encoded] at builtRun
  cases Result.ok.inj builtRun
  have sameFormula := construction.1.formula
  have shape : Reachability.Shape Q.observation.reachability := by
    constructor
    · rw [valid.observation.built.worlds]
      rfl
    · rw [valid.observation.built.worlds]
      exact valid.observation.built.shape
  obtain ⟨spent, spendRun, spending⟩ := spend ⟨limits.work⟩
  rw [frontier.negation.check_source, spendRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases spent with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      frontier.negation.NegationError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_⟩
    intro ready
    have positive : 0 < limits.work.val := ready.1
    have zero : limits.work.val = 0 := spending.2
    omega
  | Ok remaining =>
    have spending : remaining.remaining.val + 1 = limits.work.val := spending
    have accessible := relates Q.observation.reachability.frame Q.query.world source shape.2
      (sourceSubject Q valid).world inside
    rw [valid.model]
    rw [accessible]
    simp only [bind_tc_ok]
    by_cases reached : Intuit.Frame.access Q.observation.reachability.frame Q.query.world.val source.val = true
    · simp only [reached, ite_true]
      obtain ⟨start, stop, values, multiplied, added, sliced, bound⟩ :=
        source_values Q.observation valid.observation.model.2.1 source inside
      have headerRun := slice_index Q.observation.reachability.rows.prefixes source ⟨0#usize, false⟩
        (by rw [shape.1]; exact inside)
      change Slice.index_usize Q.observation.reachability.rows.prefixes source =
        ok (Intuit.Rows.header Q.observation.reachability.rows source.val) at headerRun
      simp only [multiplied, bind_tc_ok, added, sliced, presentation.Presentation.impl.reachability,
        reachability.Reachability.impl.rows, rows.Rows.impl.prefixes, headerRun]
      by_cases exhausted : (Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted = true
      · simp only [exhausted, ite_true]
        obtain ⟨scanResult, scanRun, scanned⟩ := Scan.sealed Q.observation shape source inside remaining
        rw [scanRun]
        simp only [bind_tc_ok]
        cases scanResult with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            frontier.negation.NegationError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
          refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_⟩
          intro ready
          have capacity := ready.2 reached
          simp only [exhausted, ite_true] at capacity
          have := scanned.2
          omega
        | Ok result =>
          rcases result with ⟨terminal, rest⟩
          obtain ⟨scanCost, terminalIff⟩ := scanned
          simp only [bind_tc_ok]
          cases terminal with
          | false =>
            obtain ⟨used, subtract, usedValue⟩ := spec_imp_exists
              (Std.Usize.sub_spec (x := limits.work) (y := rest.remaining) (by scalar_tac))
            refine ⟨.Ok (.Skipped used), scratch, scratch, scratch, ?_, source_frame_refl ..,
              ?_, ?_, ?_, ?_, ?_⟩
            · change (do
                let used ← limits.work - rest.remaining
                ok (core.result.Result.Ok (frontier.negation.SourceOutcome.Skipped used), scratch, scratch, scratch)) = _
              rw [subtract]
              rfl
            · change 0 < used.val
              have := usedValue.1; omega
            · change used.val ≤ limits.work.val
              have := usedValue.1; omega
            · intro pending
              have := pending.2
              simp only [exhausted, Bool.true_eq_false] at this
            · intro sealed
              exact Bool.noConfusion (terminalIff.mpr ((sealed_iff ..).mp sealed).2)
            · rw [if_pos reached]
              have := usedValue.1
              omega
          | true =>
            simp only [cnf.Cnf.impl.formula, sameFormula, bind_tc_ok]
            simp only [uncurry_apply_pair, ite_true]
            obtain ⟨⟨result, evaluation⟩, evaluated, preserved, outcome⟩ :=
              Classical.value_run Q.query.formula values (profile_input (sourceSubject Q valid) bound)
                scratch.evaluation { limits with work := rest.remaining }
            rw [evaluated]
            simp only [bind_tc_ok]
            cases result with
            | Err failure =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                frontier.negation.NegationError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
              refine ⟨_, _, _, _, rfl, ⟨Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl .., preserved⟩, ?_⟩
              intro ready
              have capacity := ready.2 reached
              simp only [exhausted, ite_true] at capacity
              obtain ⟨space, work⟩ := capacity.2 (terminalIff.mp rfl) values bound
              apply outcome
              refine ⟨⟨space.worlds, space.atoms, space.nodes, space.access, space.values, space.cells, space.storage⟩, ?_⟩
              change Classical.work Q.query.formula values (profile_input (sourceSubject Q valid) bound) ≤ rest.remaining.val
              omega
            | Ok result =>
              rcases result with ⟨forced, leafUsed⟩
              obtain ⟨ready, matched, cost⟩ := outcome
              have bounded : leafUsed.val ≤ rest.remaining.val := by rw [cost]; exact ready.2
              obtain ⟨finalRemaining, used, subtractLeaf, subtractTotal, total, totalBound⟩ :=
                charged limits.work rest.remaining leafUsed (by omega) bounded
              refine ⟨.Ok (.Sealed forced used), scratch, scratch, { scratch with evaluation }, ?_,
                ⟨Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl .., preserved⟩, ?_, totalBound, ?_, ?_,
                values, bound, ?_⟩
              · change (do
                  let rest ← rest.remaining - leafUsed
                  let used ← limits.work - rest
                  ok (core.result.Result.Ok (frontier.negation.SourceOutcome.Sealed forced used), scratch, scratch,
                    { scratch with evaluation })) = _
                rw [subtractLeaf]
                simp only [bind_tc_ok, subtractTotal]
              · change 0 < used.val
                omega
              · exact (sealed_iff ..).mpr ⟨reached, terminalIff.mp rfl⟩
              · exact matched.trans (profile_value (sourceSubject Q valid) bound)
              · omega
      · simp only [exhausted]
        have namedOfReady (ready : SourceReady encoding Q valid source inside proofs position scratch limits) :
            NamedEvidence proofs source position := by
          have capacity := ready.2 reached
          simp only [exhausted] at capacity
          exact capacity.1
        by_cases missing : position = Slice.len proofs.entries
        · simp only [if_pos missing]
          refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_⟩
          intro ready
          have present := (namedOfReady ready).1
          have same : position.val = proofs.entries.val.length := congrArg UScalar.val missing
          omega
        · simp only [missing, ite_false]
          have present : position.val < proofs.entries.val.length := by
            have different : position.val ≠ proofs.entries.val.length := by
              intro same
              apply missing
              exact UScalar.eq_of_val_eq same
            omega
          have entryRun := slice_index proofs.entries position
            ⟨0#usize, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩⟩ present
          change Slice.index_usize proofs.entries position = ok (entry proofs position) at entryRun
          rw [entryRun]
          simp only [bind_tc_ok, bne_iff_ne]
          by_cases sameSource : (entry proofs position).source = source
          · simp only [sameSource, ne_eq, not_true_eq_false, ite_false]
            obtain ⟨stepResult, stepRangeRun, stepRange⟩ := proof_range position .Steps
              (entry proofs position).steps (Slice.len proofs.steps)
            rw [stepRangeRun]
            simp only [bind_tc_ok]
            cases stepResult with
            | Err failure =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, bind_tc_ok]
              refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_⟩
              exact fun ready => stepRange.2 (namedOfReady ready).2.2.steps
            | Ok acceptedRange =>
              cases acceptedRange
              simp only [bind_tc_ok]
              obtain ⟨literalResult, literalRangeRun, literalRange⟩ := proof_range position .Literals
                (entry proofs position).literals (Slice.len proofs.literals)
              rw [literalRangeRun]
              simp only [bind_tc_ok]
              cases literalResult with
              | Err failure =>
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  core.convert.FromSame.from, bind_tc_ok]
                refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_⟩
                exact fun ready => literalRange.2 (namedOfReady ready).2.2.literals
              | Ok acceptedRange =>
                cases acceptedRange
                simp only [bind_tc_ok]
                obtain ⟨hintResult, hintRangeRun, hintRange⟩ := proof_range position .Hints
                  (entry proofs position).hints (Slice.len proofs.hints)
                rw [hintRangeRun]
                simp only [bind_tc_ok]
                cases hintResult with
                | Err failure =>
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    core.convert.FromSame.from, bind_tc_ok]
                  refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_⟩
                  exact fun ready => hintRange.2 (namedOfReady ready).2.2.hints
                | Ok acceptedRange =>
                  cases acceptedRange
                  simp only [bind_tc_ok]
                  have named : NamedEvidence proofs source position :=
                    ⟨present, sameSource, stepRange, literalRange, hintRange⟩
                  obtain ⟨selected, stepsRun, literalsRun, hintsRun, selectedCells⟩ :=
                    selected_evidence proofs (entry proofs position) named.2.2
                  rw [stepsRun]
                  simp only [bind_tc_ok, literalsRun, hintsRun]
                  obtain ⟨result, assignments, trail, pendingRun, checked⟩ :=
                    pending_run formed encoded selected values scratch.assignments scratch.trail
                      { limits with work := remaining.remaining }
                  rw [pendingRun]
                  simp only [bind_tc_ok]
                  have preserved : SourceFrame encoding Q scratch { scratch with assignments }
                      { scratch with trail } scratch :=
                    ⟨checked.1, checked.2.1, preserves_refl ..⟩
                  cases result with
                  | Err failure =>
                    refine ⟨_, _, _, _, rfl, preserved, ?_⟩
                    intro ready
                    have capacity := ready.2 reached
                    simp only [exhausted] at capacity
                    obtain ⟨used, acceptedAssignments, acceptedTrail, accepted, _⟩ :=
                      pending_accepts formed encoded selected values scratch.assignments scratch.trail
                        { limits with work := remaining.remaining }
                        (capacity.2 values bound selected selectedCells remaining.remaining spending)
                    rw [pendingRun] at accepted
                    cases accepted
                  | Ok leafUsed =>
                    have bounded : leafUsed.val ≤ remaining.remaining.val := checked.2.2.1
                    obtain ⟨rest, used, subtractLeaf, subtractTotal, total, totalBound⟩ :=
                      charged limits.work remaining.remaining leafUsed (by omega) bounded
                    have refuted := pending_refuted formed encoded (sourceSubject Q valid) selected
                      ⟨source.val, inside⟩ values bound scratch.assignments scratch.trail
                      { limits with work := remaining.remaining } leafUsed assignments trail pendingRun
                    refine ⟨.Ok (.Refuted used), { scratch with assignments }, { scratch with trail }, scratch,
                      ?_, preserved, ?_, totalBound, ⟨reached, Bool.eq_false_iff.mpr exhausted⟩, named,
                      refuted.2.2.2, values, bound, selected, remaining.remaining, leafUsed,
                      selectedCells, spending, checked.2.2, ?_⟩
                    · change (do
                        let rest ← remaining.remaining - leafUsed
                        let used ← limits.work - rest
                        ok (core.result.Result.Ok (frontier.negation.SourceOutcome.Refuted used), { scratch with assignments },
                          { scratch with trail }, scratch)) = _
                      rw [subtractLeaf]
                      simp only [bind_tc_ok, subtractTotal]
                    · change 0 < used.val
                      omega
                    · omega
          · simp only [sameSource, ne_eq, not_false_eq_true, ite_true]
            refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_⟩
            exact fun ready => sameSource (namedOfReady ready).2.1
    · simp only [reached]
      obtain ⟨used, subtract, usedValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := limits.work) (y := remaining.remaining) (by scalar_tac))
      rw [subtract]
      simp only [bind_tc_ok]
      refine ⟨_, _, _, _, rfl, source_frame_refl .., ?_, ?_, ?_, ?_, ?_⟩
      · change 0 < used.val
        have := usedValue.1; omega
      · change used.val ≤ limits.work.val
        have := usedValue.1; omega
      · exact fun pending => reached pending.1
      · exact fun sealed => reached sealed.1
      · rw [if_neg reached]
        have := usedValue.1
        omega

theorem source_accepts (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok Q.query.formula))
    (encoded : intuit_cnf_encode_extraction_root Q.query.formula ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (proofs : frontier.negation.FrontierProofs) (position : Std.Usize)
    (positionBound : position.val ≤ proofs.entries.val.length)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits)
    (ready : SourceReady encoding Q valid source inside proofs position scratch limits) :
    ∃ checked afterAssignments afterTrail afterEvaluation,
      frontier.negation.check_source encoding Q source proofs position scratch limits =
        ok (.Ok checked, afterAssignments, afterTrail, afterEvaluation) ∧
      SourcePost encoding Q valid source inside proofs position scratch limits
        (.Ok checked) afterAssignments afterTrail afterEvaluation := by
  obtain ⟨result, afterAssignments, afterTrail, afterEvaluation, actual, outcome⟩ :=
    source_run Q valid formed encoded source inside proofs position positionBound scratch limits
  cases result with
  | Err failure => exact False.elim (outcome.2 ready)
  | Ok checked => exact ⟨checked, afterAssignments, afterTrail, afterEvaluation, actual, outcome⟩

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.source_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.source_run

/-- info: 'Intuit.Frontier.Negation.source_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.source_accepts
