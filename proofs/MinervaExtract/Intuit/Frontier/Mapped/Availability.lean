import Intuit.Frontier.Mapped.Public
import Intuit.Frontier.Negation.SourceAllowance

/-! Representative readiness and a positive uniform reserve guarantee complete traversal. -/

namespace Intuit.Frontier.Mapped

open Aeneas Aeneas.Std Result ControlFlow WP intuit Intuit.Frontier.Negation

structure TraversalReady (encoding : cnf.Cnf) (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (mapping : Map.Table) (proofs : frontier.negation.FrontierProofs) (scratch : frontier.negation.NegationScratch)
    (limits : error.Limits) (allowance : Std.Usize) : Prop where
  names : consumedSources proofs proofs.entries.val.length =
    selectedBefore mapping Q.observation.reachability.frame.worlds.val
  sources : ∀ (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (position : Std.Usize), deferred mapping source.val = false → position.val ≤ proofs.entries.val.length →
    consumedSources proofs position.val = selectedBefore mapping source.val →
    SourceReady encoding Q valid source inside proofs position scratch { limits with work := allowance }
  positive : 0 < allowance.val
  work : Q.observation.reachability.frame.worlds.val * allowance.val ≤ limits.work.val

variable {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits}
  {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
  {encodingLimits : error.Limits} {encoding : cnf.Cnf}

theorem coverage_accepts (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok Q.query.formula))
    (encoded : intuit_cnf_encode_extraction_root Q.query.formula ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (mapping : Map.Table) (admitted : Map.Admitted Q.observation (root Q valid) mapping)
    (proofs : frontier.negation.FrontierProofs) (scratch : frontier.negation.NegationScratch)
    (limits : error.Limits) (allowance : Std.Usize)
    (ready : TraversalReady encoding Q valid mapping proofs scratch limits allowance) :
    ∃ covered afterAssignments afterTrail afterEvaluation,
      frontier.negation.mapped.check_sources encoding Q mapping proofs scratch limits =
        ok (.Ok covered, afterAssignments, afterTrail, afterEvaluation) ∧
      CoveragePost encoding Q valid mapping proofs scratch limits (.Ok covered) afterAssignments afterTrail afterEvaluation := by
  have mapLength := admitted.1
  let inv := fun p : Intuit.Rup.Assignments × Slice Std.Usize × Slice Bool × error.Budget × Std.Usize × Std.Usize =>
    p.2.2.2.2.1.val ≤ Q.observation.reachability.frame.worlds.val ∧
    p.2.2.2.2.2.val ≤ proofs.entries.val.length ∧ p.2.2.2.1.remaining.val ≤ limits.work.val ∧
    (Q.observation.reachability.frame.worlds.val - p.2.2.2.2.1.val) * allowance.val ≤ p.2.2.2.1.remaining.val ∧
    consumedSources proofs p.2.2.2.2.2.val = selectedBefore mapping p.2.2.2.2.1.val ∧
    SourceFrame encoding Q scratch ⟨p.1, p.2.1, p.2.2.1⟩ ⟨p.1, p.2.1, p.2.2.1⟩ ⟨p.1, p.2.1, p.2.2.1⟩
  have sameWorlds : Q.query.model.frame.worlds = Q.observation.reachability.frame.worlds :=
    congrArg (fun model : model.Model => model.frame.worlds) valid.model
  have traversal : ∃ output,
      coverageLoop encoding Q mapping proofs limits scratch.assignments scratch.trail scratch.evaluation
        { remaining := limits.work } 0#usize 0#usize = ok output ∧ ∃ covered, output.1 = .Ok covered := by
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := inv)
      (measure := fun p => Q.observation.reachability.frame.worlds.val - p.2.2.2.2.1.val)
    · rintro ⟨assignments, trail, evaluation, budget, source, position⟩
        ⟨sourceBound, positionBound, workBound, reserve, named, preserved⟩
      dsimp only [Prod.fst, Prod.snd] at sourceBound positionBound workBound reserve named preserved ⊢
      change spec (coverageBody encoding Q mapping proofs limits assignments trail evaluation budget source position) _
      rw [coverageBody, frontier.negation.mapped.check_sources_loop.body]
      by_cases complete : source = Q.query.model.frame.worlds
      · have done : source.val = Q.observation.reachability.frame.worlds.val := by rw [complete, sameWorlds]
        have allNames : consumedSources proofs position.val = consumedSources proofs proofs.entries.val.length :=
          named.trans (by rw [done]; exact ready.names.symm)
        have positionValue : position.val = proofs.entries.val.length := by
          have length := congrArg List.length allNames
          simpa only [consumedSources, List.length_map, List.length_take, Nat.min_self,
            Nat.min_eq_left positionBound] using length
        have tail : position = Slice.len proofs.entries := UScalar.eq_of_val_eq positionValue
        simp only [if_pos complete, tail, bne_self_eq_false, Bool.false_eq_true, ite_false]
        obtain ⟨used, subtract, _⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := limits.work) (y := budget.remaining) (by scalar_tac))
        rw [subtract]
        simp only [bind_tc_ok, spec_ok]
        exact ⟨_, rfl⟩
      · simp only [complete, ite_false]
        have inside : source.val < Q.observation.reachability.frame.worlds.val := by
          have different : source.val ≠ Q.observation.reachability.frame.worlds.val := by
            intro same
            apply complete
            rw [sameWorlds]
            exact UScalar.eq_of_val_eq same
          omega
        have sufficient : allowance.val ≤ budget.remaining.val := by
          have positive : 1 ≤ Q.observation.reachability.frame.worlds.val - source.val := by omega
          nlinarith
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
            have := ready.positive
            have := spentPost.2
            omega
          | Ok rest =>
            simp only [bind_tc_ok]
            obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := source) (y := 1#usize) (by scalar_tac))
            have nextValue : next.val = source.val + 1 := by simpa using nextValue
            have spentPost : rest.remaining.val + 1 = budget.remaining.val := spentPost
            have deferredPost := deferred_at Q valid mapping admitted ⟨source.val, inside⟩ defer
            have nextReserve : (Q.observation.reachability.frame.worlds.val - next.val) * allowance.val ≤ rest.remaining.val := by
              have partition : Q.observation.reachability.frame.worlds.val - source.val =
                  (Q.observation.reachability.frame.worlds.val - next.val) + 1 := by omega
              rw [partition, Nat.add_mul, Nat.one_mul] at reserve
              have := ready.positive
              omega
            rw [increment]
            simp only [bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, positionBound, by omega, nextReserve, ?_, preserved⟩, by omega⟩
            rw [nextValue, selected_step, deferredPost.2]
            simpa using named
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          have original := ready.sources source inside position defer positionBound named
          have localReady := original.same_lengths ⟨assignments, trail, evaluation⟩
            preserved.1.1 preserved.2.1.1 preserved.2.2.1
          obtain ⟨result, afterAssignments, afterTrail, afterEvaluation, actual, checked⟩ :=
            source_accepts Q valid formed encoded source inside proofs position positionBound
              ⟨assignments, trail, evaluation⟩ { limits with work := budget.remaining }
              (localReady.more_work budget.remaining sufficient)
          rw [actual]
          simp only [bind_tc_ok, uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
          rw [source_work result]
          simp only [bind_tc_ok]
          have bounded : (sourceUsed result).val ≤ allowance.val :=
            source_bounded Q valid formed encoded source inside proofs position ⟨assignments, trail, evaluation⟩
              { limits with work := budget.remaining } allowance localReady afterAssignments.assignments afterTrail.trail result checked.2.2.2
          obtain ⟨rest, subtract, restValue⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := budget.remaining) (y := sourceUsed result) (by scalar_tac))
          rw [subtract]
          simp only [bind_tc_ok]
          have frame := source_frame_trans encoding Q scratch ⟨assignments, trail, evaluation⟩
            ⟨assignments, trail, evaluation⟩ ⟨assignments, trail, evaluation⟩
            afterAssignments afterTrail afterEvaluation preserved checked.1
          obtain ⟨next, incrementSource, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := source) (y := 1#usize) (by scalar_tac))
          have nextValue : next.val = source.val + 1 := by simpa using nextValue
          have restBound : rest.val ≤ limits.work.val := by have := restValue.1; omega
          have nextReserve : (Q.observation.reachability.frame.worlds.val - next.val) * allowance.val ≤ rest.val := by
            have partition : Q.observation.reachability.frame.worlds.val - source.val =
                (Q.observation.reachability.frame.worlds.val - next.val) + 1 := by omega
            rw [partition, Nat.add_mul, Nat.one_mul] at reserve
            have := restValue.1
            omega
          have unchanged (absent : ¬Encoding.Pending Q.observation (root Q valid) ⟨source.val, inside⟩) :
              selectedBefore mapping next.val = selectedBefore mapping source.val := by
            rw [nextValue, selected_step]
            simp only [if_neg (fun present => absent ((selected_iff_pending Q valid mapping admitted ⟨source.val, inside⟩ defer).mp present)), List.append_nil]
          have returned := checked.2.2.2
          cases result with
          | Skipped used =>
            rw [incrementSource]
            simp only [bind_tc_ok, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            exact ⟨⟨by omega, positionBound, restBound, nextReserve,
              named.trans (unchanged returned.1).symm, frame⟩, by omega⟩
          | Refuted used =>
            obtain ⟨pending, evidence, _⟩ := returned
            obtain ⟨nextPosition, incrementPosition, nextPositionValue⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := position) (y := 1#usize) (by
                have := evidence.1
                have := Slice.length_ineq proofs.entries
                scalar_tac))
            have nextPositionValue : nextPosition.val = position.val + 1 := by simpa using nextPositionValue
            rw [incrementPosition]
            simp only [bind_tc_ok, incrementSource, spec_ok]
            dsimp only [inv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, by have := evidence.1; omega, restBound, nextReserve, ?_, frame⟩, by omega⟩
            rw [nextPositionValue, nextValue, consumed_sources_step proofs position evidence.1,
              selected_step, evidence.2.1, named, if_pos ((selected_iff_pending Q valid mapping admitted ⟨source.val, inside⟩ defer).mpr pending)]
          | Sealed forced used =>
            have sealed := returned.1
            cases forced with
            | false =>
              simp only [Bool.false_eq_true, ite_false, incrementSource, bind_tc_ok, spec_ok]
              dsimp only [inv, Prod.fst, Prod.snd]
              have absent := fun pending => pending_sealed_disjoint Q valid _ pending sealed
              exact ⟨⟨by omega, positionBound, restBound, nextReserve, named.trans (unchanged absent).symm, frame⟩, by omega⟩
            | true =>
              simp only [ite_true]
              obtain ⟨total, subtractTotal, _⟩ := spec_imp_exists
                (Std.Usize.sub_spec (x := limits.work) (y := rest) (by scalar_tac))
              rw [subtractTotal]
              simp only [bind_tc_ok, spec_ok]
              exact ⟨_, rfl⟩
    · exact ⟨by simp, by simp, le_rfl, by simpa using ready.work,
        by simp [consumedSources, selectedBefore], source_frame_refl ..⟩
  obtain ⟨⟨result, assignments, trail, evaluation⟩, loopRun, covered, accepted⟩ := traversal
  have run : frontier.negation.mapped.check_sources encoding Q mapping proofs scratch limits =
      ok (.Ok covered, { scratch with assignments }, { scratch with trail }, { scratch with evaluation }) := by
    rw [frontier.negation.mapped.check_sources]
    change (do
      let (result, assignments, trail, evaluation) ← coverageLoop encoding Q mapping proofs limits
        scratch.assignments scratch.trail scratch.evaluation { remaining := limits.work } 0#usize 0#usize
      ok (result, { scratch with assignments }, { scratch with trail }, { scratch with evaluation })) = _
    rw [loopRun]
    simp only [bind_tc_ok]
    exact congrArg (fun result => ok (result, { scratch with assignments }, { scratch with trail },
      { scratch with evaluation })) accepted
  obtain ⟨actualResult, afterAssignments, afterTrail, afterEvaluation, actual, outcome⟩ :=
    coverage_run Q valid formed encoded mapping admitted proofs scratch limits
  rw [run] at actual
  cases Result.ok.inj actual
  exact ⟨_, _, _, _, run, outcome⟩

theorem public_accepts (P : presentation.Presentation) (valid : Presentation.Valid P)
    (world : Std.Usize) (mapping : Map.Table) (coverLimits : error.Limits)
    (cover : frontier.cover.FrontierCover)
    (coverReturned : intuit_cover_extraction_root P world mapping coverLimits = ok (.Ok cover))
    (Q : frontier.FrontierQuery) (queryValid : Query.Valid Q)
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok Q.query.formula))
    (encoded : intuit_cnf_encode_extraction_root Q.query.formula ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (constructed : frontier.Presentation.frontier_query P Q.query.formula world = ok (.Ok Q))
    (proofs : frontier.negation.FrontierProofs) (scratch : frontier.negation.NegationScratch)
    (limits : error.Limits) (allowance : Std.Usize)
    (capacity : Negation.Capacity encoding Q proofs (Slice.len scratch.assignments) (Slice.len scratch.trail) scratch.evaluation limits)
    (mapCells : mapping.val.length ≤ limits.cells.val)
    (ready : TraversalReady encoding Q queryValid mapping proofs scratch limits allowance) :
    ∃ result afterAssignments afterTrail afterEvaluation,
      intuit_covered_negation_extraction_root encoding cover proofs scratch limits =
        ok (.Ok result, afterAssignments, afterTrail, afterEvaluation) ∧
      PublicPost encoding P world mapping proofs scratch limits (.Ok result) afterAssignments afterTrail afterEvaluation := by
  obtain ⟨coverObservation, coverWorld, coverMapping, ⟨_, mapAdmitted, _⟩, _⟩ :=
    Map.public_returned valid coverReturned
  have validNodes : Intuit.Formula.Valid Q.query.formula.atoms.val Q.query.formula.nodes := by
    rw [queryValid.query.subject.vocabulary]
    exact queryValid.query.subject.nodes
  have subject := Query.valid_of_construction P valid Q.query.formula validNodes
    queryValid.query.subject.nonempty world Q constructed
  have mapped : Map.Admitted Q.observation (root Q queryValid) mapping := by
    obtain ⟨observation, matched, _⟩ := subject
    cases observation
    simpa only [root, matched.2.2.1] using mapAdmitted
  obtain ⟨built, builtRun, construction⟩ :=
    Cnf.constructed_formula atoms nodes formulaLimits Q.query.formula formed ends baseLiterals encodingLimits
  rw [encoded] at builtRun
  cases Result.ok.inj builtRun
  have sameFormula := construction.1.formula
  obtain ⟨admitted, admissionRun, admissionCapacity⟩ := Negation.preflight encoding Q proofs
    (Slice.len scratch.assignments) (Slice.len scratch.trail) scratch.evaluation limits
  have accepted := admissionCapacity.mpr capacity
  subst admitted
  obtain ⟨covered, assignments, trail, evaluation, traversed, outcome⟩ :=
    coverage_accepts Q queryValid formed encoded mapping mapped proofs scratch limits allowance ready
  have existsResult : ∃ result afterAssignments afterTrail afterEvaluation,
      intuit_covered_negation_extraction_root encoding cover proofs scratch limits =
        ok (.Ok result, afterAssignments, afterTrail, afterEvaluation) := by
    have mapBound : ¬Slice.len mapping > limits.cells := by exact not_lt.mpr mapCells
    simp only [intuit_covered_negation_extraction_root, frontier.negation.mapped.Cnf.check_covered_negation,
      frontier.cover.FrontierCover.impl.observation, frontier.cover.FrontierCover.impl.world,
      frontier.cover.FrontierCover.impl.mapping, coverObservation, coverWorld, coverMapping,
      error.bound, mapBound, ite_false,
      cnf.Cnf.impl.formula, sameFormula, constructed, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      admissionRun, traversed, uncurry_apply_pair]
    cases covered with
    | Complete used => exact ⟨_, _, _, _, rfl⟩
    | Witness source used =>
      obtain ⟨_, inside, _⟩ := outcome.2
      obtain ⟨start, stop, values, multiplied, added, sliced, _⟩ :=
        source_values Q.observation queryValid.observation.model.2.1 source inside
      rw [queryValid.model]
      simp only [multiplied, added, sliced, bind_tc_ok]
      exact ⟨_, _, _, _, rfl⟩
  obtain ⟨result, afterAssignments, afterTrail, afterEvaluation, actual⟩ := existsResult
  exact ⟨result, afterAssignments, afterTrail, afterEvaluation, actual,
    public_returned P valid formed encoded world mapping coverLimits cover coverReturned proofs scratch limits (.Ok result)
      afterAssignments afterTrail afterEvaluation actual⟩

end Intuit.Frontier.Mapped

/-- info: 'Intuit.Frontier.Mapped.coverage_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.coverage_accepts
/-- info: 'Intuit.Frontier.Mapped.public_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.public_accepts
