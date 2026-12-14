import Intuit.Frontier.Mapped.Spec

/-! The generated traversal establishes every representative before transferring coverage. -/

namespace Intuit.Frontier.Mapped

open Aeneas Aeneas.Std Result ControlFlow WP intuit Intuit.Frontier.Negation

abbrev coverageBody (encoding : cnf.Cnf) (Q : frontier.FrontierQuery)
    (mapping : Map.Table) (proofs : frontier.negation.FrontierProofs) (limits : error.Limits) :=
  frontier.negation.mapped.check_sources_loop.body encoding.formula.atoms encoding.formula.nodes
    encoding.ends encoding.literals encoding.«variables» encoding.work
    Q.observation.reachability.rows.prefixes Q.observation.reachability.rows.entries
    Q.observation.reachability.frame.worlds Q.observation.reachability.frame.access
    Q.observation.atoms Q.observation.values Q.query.model.frame.worlds Q.query.model.frame.access
    Q.query.model.atoms Q.query.model.values Q.query.formula.atoms Q.query.formula.nodes
    Q.query.world Q.query.cells mapping proofs.entries proofs.steps proofs.literals proofs.hints
    limits.worlds limits.atoms limits.nodes limits.cells limits.work

abbrev coverageLoop (encoding : cnf.Cnf) (Q : frontier.FrontierQuery)
    (mapping : Map.Table) (proofs : frontier.negation.FrontierProofs) (limits : error.Limits) :=
  frontier.negation.mapped.check_sources_loop encoding.formula.atoms encoding.formula.nodes
    encoding.ends encoding.literals encoding.«variables» encoding.work
    Q.observation.reachability.rows.prefixes Q.observation.reachability.rows.entries
    Q.observation.reachability.frame.worlds Q.observation.reachability.frame.access
    Q.observation.atoms Q.observation.values Q.query.model.frame.worlds Q.query.model.frame.access
    Q.query.model.atoms Q.query.model.values Q.query.formula.atoms Q.query.formula.nodes
    Q.query.world Q.query.cells mapping proofs.entries proofs.steps proofs.literals proofs.hints
    limits.worlds limits.atoms limits.nodes limits.cells limits.work

variable {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits}
  {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
  {encodingLimits : error.Limits} {encoding : cnf.Cnf}

theorem coverage_run (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok Q.query.formula))
    (encoded : intuit_cnf_encode_extraction_root Q.query.formula ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (mapping : Map.Table)
    (admitted : Map.Admitted Q.observation (root Q valid) mapping)
    (proofs : frontier.negation.FrontierProofs) (scratch : frontier.negation.NegationScratch)
    (limits : error.Limits) :
    ∃ result afterAssignments afterTrail afterEvaluation,
      frontier.negation.mapped.check_sources encoding Q mapping proofs scratch limits =
        ok (result, afterAssignments, afterTrail, afterEvaluation) ∧
      CoveragePost encoding Q valid mapping proofs scratch limits result afterAssignments afterTrail afterEvaluation := by
  have mapLength := admitted.1
  let inv := fun p : Intuit.Rup.Assignments × Slice Std.Usize × Slice Bool × error.Budget × Std.Usize × Std.Usize =>
    p.2.2.2.2.1.val ≤ Q.observation.reachability.frame.worlds.val ∧
    p.2.2.2.2.2.val ≤ proofs.entries.val.length ∧ p.2.2.2.1.remaining.val ≤ limits.work.val ∧
    consumedSources proofs p.2.2.2.2.2.val = selectedBefore mapping p.2.2.2.2.1.val ∧
    Before Q valid mapping p.2.2.2.2.1.val ∧
    SourceFrame encoding Q scratch ⟨p.1, p.2.1, p.2.2.1⟩ ⟨p.1, p.2.1, p.2.2.1⟩ ⟨p.1, p.2.1, p.2.2.1⟩
  have sameWorlds : Q.query.model.frame.worlds = Q.observation.reachability.frame.worlds :=
    congrArg (fun model : model.Model => model.frame.worlds) valid.model
  have traversal : ∃ output,
      coverageLoop encoding Q mapping proofs limits scratch.assignments scratch.trail scratch.evaluation
        { remaining := limits.work } 0#usize 0#usize = ok output ∧
      CoveragePost encoding Q valid mapping proofs scratch limits output.1
        { scratch with assignments := output.2.1 } { scratch with trail := output.2.2.1 }
        { scratch with evaluation := output.2.2.2 } := by
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := inv)
      (measure := fun p => Q.observation.reachability.frame.worlds.val - p.2.2.2.2.1.val)
    · rintro ⟨assignments, trail, evaluation, budget, source, position⟩
        ⟨sourceBound, positionBound, workBound, named, discharged, preserved⟩
      dsimp only [Prod.fst, Prod.snd] at sourceBound positionBound workBound named discharged preserved ⊢
      change spec (coverageBody encoding Q mapping proofs limits assignments trail evaluation budget source position) _
      rw [coverageBody, frontier.negation.mapped.check_sources_loop.body]
      by_cases complete : source = Q.query.model.frame.worlds
      · simp only [if_pos complete, bne_iff_ne]
        by_cases tail : position = Slice.len proofs.entries
        · simp only [tail, ne_eq, not_true_eq_false, ite_false]
          obtain ⟨used, subtract, usedValue⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := limits.work) (y := budget.remaining) (by scalar_tac))
          rw [subtract]
          simp only [bind_tc_ok, spec_ok]
          have done : source.val = Q.observation.reachability.frame.worlds.val := by rw [complete, sameWorlds]
          refine ⟨preserved, ?_, Mapped.complete Q valid mapping admitted (by simpa only [done] using discharged), ?_⟩
          · have := usedValue.1; omega
          · have samePosition : position.val = proofs.entries.val.length := congrArg UScalar.val tail
            simpa only [samePosition, done] using named
        · simp only [tail, ne_eq, not_false_eq_true, ite_true, spec_ok]
          exact ⟨preserved, trivial⟩
      · simp only [complete, ite_false]
        have inside : source.val < Q.observation.reachability.frame.worlds.val := by
          have different : source.val ≠ Q.observation.reachability.frame.worlds.val := by
            intro same
            apply complete
            rw [sameWorlds]
            exact UScalar.eq_of_val_eq same
          omega
        rw [slice_index mapping source none (by omega)]
        simp only [bind_tc_ok]
        conv_lhs =>
          arg 1
          tactic =>
            change _ = ok (deferred mapping source.val)
            cases entry : mapping.val.getD source.val none with
            | none => simp only [entry, deferred]
            | some representative =>
              have selection := decision mapping source
              simp only [entry] at selection ⊢
              exact selection
        simp only [bind_tc_ok]
        cases defer : deferred mapping source.val with
        | true =>
          simp only [ite_true]
          obtain ⟨spent, spending, spentPost⟩ := spend budget
          rw [spending]
          simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
          cases spent with
          | Err failure =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              frontier.negation.NegationError.Insts.CoreConvertFromRefusal.from, bind_tc_ok, spec_ok]
            exact ⟨preserved, trivial⟩
          | Ok rest =>
            simp only [bind_tc_ok]
            obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := source) (y := 1#usize) (by scalar_tac))
            have nextValue : next.val = source.val + 1 := by simpa using nextValue
            have spentPost : rest.remaining.val + 1 = budget.remaining.val := spentPost
            have deferredPost := deferred_at Q valid mapping admitted ⟨source.val, inside⟩ defer
            rw [increment]
            simp only [bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, positionBound, by omega, ?_, ?_, preserved⟩, by omega⟩
            · rw [nextValue, selected_step, deferredPost.2]
              simpa using named
            · rw [nextValue]
              exact Mapped.advance Q valid mapping ⟨source.val, inside⟩ discharged deferredPost.1
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          obtain ⟨result, afterAssignments, afterTrail, afterEvaluation, actual, checked⟩ :=
            source_run Q valid formed encoded source inside proofs position positionBound
              ⟨assignments, trail, evaluation⟩ { limits with work := budget.remaining }
          rw [actual]
          simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
          have frame := source_frame_trans encoding Q scratch ⟨assignments, trail, evaluation⟩
            ⟨assignments, trail, evaluation⟩ ⟨assignments, trail, evaluation⟩
            afterAssignments afterTrail afterEvaluation preserved checked.1
          cases result with
          | Err failure =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, bind_tc_ok, spec_ok]
            exact ⟨frame, trivial⟩
          | Ok result =>
            simp only [bind_tc_ok]
            obtain ⟨positive, bounded, returned⟩ := checked.2
            have bounded : (sourceUsed result).val ≤ budget.remaining.val := bounded
            rw [source_work result]
            simp only [bind_tc_ok]
            obtain ⟨rest, subtract, restValue⟩ := spec_imp_exists
              (Std.Usize.sub_spec (x := budget.remaining) (y := sourceUsed result) (by scalar_tac))
            rw [subtract]
            simp only [bind_tc_ok]
            obtain ⟨next, incrementSource, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := source) (y := 1#usize) (by scalar_tac))
            have nextValue : next.val = source.val + 1 := by simpa using nextValue
            have restBound : rest.val ≤ limits.work.val := by have := restValue.1; omega
            have advance (discharge : Discharged Q valid ⟨source.val, inside⟩) : Before Q valid mapping next.val := by
              rw [nextValue]
              exact Mapped.advance Q valid mapping ⟨source.val, inside⟩ discharged
                (of_discharged Q valid mapping admitted ⟨source.val, inside⟩ discharge)
            have unchanged (absent : ¬Encoding.Pending Q.observation (root Q valid) ⟨source.val, inside⟩) :
                selectedBefore mapping next.val = selectedBefore mapping source.val := by
              rw [nextValue, selected_step]
              simp only [if_neg (fun present => absent ((selected_iff_pending Q valid mapping admitted ⟨source.val, inside⟩ defer).mp present)), List.append_nil]
            cases result with
            | Skipped used =>
              rw [incrementSource]
              simp only [bind_tc_ok, spec_ok]
              dsimp only [inv, Prod.fst, Prod.snd]
              refine ⟨⟨by omega, positionBound, restBound, named.trans (unchanged returned.1).symm,
                advance ⟨fun pending => False.elim (returned.1 pending), fun sealed => False.elim (returned.2.1 sealed)⟩,
                frame⟩, by omega⟩
            | Refuted used =>
              obtain ⟨pending, evidence, unsat, _⟩ := returned
              obtain ⟨nextPosition, incrementPosition, nextPositionValue⟩ := spec_imp_exists
                (Std.Usize.add_spec (x := position) (y := 1#usize) (by
                  have := evidence.1
                  have := Slice.length_ineq proofs.entries
                  scalar_tac))
              have nextPositionValue : nextPosition.val = position.val + 1 := by simpa using nextPositionValue
              rw [incrementPosition]
              simp only [bind_tc_ok, incrementSource, spec_ok]
              dsimp only [inv, Prod.fst, Prod.snd]
              refine ⟨⟨by omega, by have := evidence.1; omega, restBound, ?_,
                advance ⟨fun _ => unsat, fun sealed => False.elim (pending_sealed_disjoint Q valid _ pending sealed)⟩,
                frame⟩, by omega⟩
              rw [nextPositionValue, nextValue, consumed_sources_step proofs position evidence.1,
                selected_step, evidence.2.1, named, if_pos ((selected_iff_pending Q valid mapping admitted ⟨source.val, inside⟩ defer).mpr pending)]
            | Sealed forced used =>
              obtain ⟨sealed, truth, _⟩ := returned
              cases forced with
              | false =>
                simp only [Bool.false_eq_true, ite_false, incrementSource, bind_tc_ok, spec_ok]
                dsimp only [inv, Prod.fst, Prod.snd]
                have absent := fun pending => pending_sealed_disjoint Q valid _ pending sealed
                exact ⟨⟨by omega, positionBound, restBound, named.trans (unchanged absent).symm,
                  advance ⟨fun pending => False.elim (absent pending), fun _ => truth.symm⟩, frame⟩, by omega⟩
              | true =>
                simp only [ite_true]
                obtain ⟨total, subtractTotal, totalValue⟩ := spec_imp_exists
                  (Std.Usize.sub_spec (x := limits.work) (y := rest) (by scalar_tac))
                rw [subtractTotal]
                simp only [bind_tc_ok, spec_ok]
                exact ⟨frame, by have := totalValue.1; omega, inside, sealed, truth.symm⟩
    · exact ⟨by simp, by simp, le_rfl, by simp [consumedSources, selectedBefore],
        fun source before => False.elim (Nat.not_lt_zero source.val before), source_frame_refl ..⟩
  obtain ⟨⟨result, assignments, trail, evaluation⟩, actual, outcome⟩ := traversal
  rw [frontier.negation.mapped.check_sources]
  change ∃ result afterAssignments afterTrail afterEvaluation,
    (do
      let (result, assignments, trail, evaluation) ← coverageLoop encoding Q mapping proofs limits
        scratch.assignments scratch.trail scratch.evaluation { remaining := limits.work } 0#usize 0#usize
      ok (result, { scratch with assignments }, { scratch with trail }, { scratch with evaluation })) =
        ok (result, afterAssignments, afterTrail, afterEvaluation) ∧ _
  rw [actual]
  simp only [bind_tc_ok]
  exact ⟨_, _, _, _, rfl, outcome⟩

end Intuit.Frontier.Mapped

/-- info: 'Intuit.Frontier.Mapped.coverage_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.coverage_run
