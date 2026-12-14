import Minerva.Verification.Intuit.BoundaryFormula.Certify

/-! Directly built circuits exercise certification separately from writer provenance. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples

open Aeneas Aeneas.Std Result WP intuit MinervaOrder.Intuitionistic.Finite

private def bottom : formula.Formula := ⟨0#usize, ⟨[.Bottom], by scalar_tac⟩⟩
private def ends : Slice Std.Usize := ⟨[19#usize, 23#usize, 29#usize], by scalar_tac⟩
private def literals : Slice cnf.Literal :=
  ⟨[.Positive 7#usize, .Positive 11#usize, .Negative 13#usize], by scalar_tac⟩
private def limits : error.Limits := ⟨0#usize, 0#usize, 1#usize, 3#usize, 18#usize⟩
private def base : cnf.Cnf :=
  ⟨bottom, ⟨[1#usize, 2#usize], by scalar_tac⟩,
    ⟨[.Negative 0#usize, .Positive 0#usize], by scalar_tac⟩, 1#usize, 6#usize⟩
private def proof : dense.boundary.BoundaryProof :=
  ⟨⟨[⟨0#usize, 2#usize⟩], by scalar_tac⟩, ⟨[], by scalar_tac⟩,
    ⟨[1#usize, 2#usize], by scalar_tac⟩⟩
private def empty : Slice Bool := ⟨[], by scalar_tac⟩
private def proofLimits : error.Limits := { limits with work := 12#usize }
private def boundary (subject : frontier.FrontierQuery) (claim : dense.universal.DenseClaim) :
    dense.boundary.BoundaryFormula :=
  ⟨subject, claim, ⟨0#usize, 0#usize, 0#usize, 7#usize, 1#usize, 0#usize⟩, bottom⟩
private def scratch (assignments : Intuit.Rup.Assignments) (trail : Slice Std.Usize) :
    dense.boundary.BoundaryScratch := ⟨ends, literals, assignments, trail⟩

private theorem bottom_valid : Intuit.Formula.Valid bottom.atoms.val bottom.nodes := by
  intro index
  fin_cases index
  trivial

private theorem bottom_encoded : ∃ afterEnds afterLiterals,
    intuit_cnf_encode_extraction_root bottom ends literals limits = ok (.Ok base, afterEnds, afterLiterals) := by
  have ready : Intuit.Cnf.Ready bottom ends literals limits := by
    constructor
    · constructor <;> simp [bottom, limits, Intuit.Cnf.nodeSize, Intuit.Cnf.total, Intuit.Cnf.work]
      scalar_tac
    · simp [bottom, limits, Intuit.Cnf.nodeSize, Intuit.Cnf.total, Intuit.Cnf.work]
    · simp [bottom, ends, Intuit.Cnf.nodeSize, Intuit.Cnf.total]
    · simp [bottom, literals, Intuit.Cnf.nodeSize, Intuit.Cnf.total]
  obtain ⟨encoding, afterEnds, afterLiterals, run⟩ :=
    (Intuit.Cnf.encode_accept_iff bottom ends literals limits bottom_valid (by decide)).mpr ready
  have written := (Intuit.Cnf.returned bottom ends literals limits bottom_valid (by decide)
    encoding afterEnds afterLiterals run).1
  obtain ⟨endTable, literalTable⟩ := written.tables ready
  have same : encoding = base := by
    cases encoding with
    | mk source sourceEnds sourceLiterals count work =>
      have sourceEq := written.formula
      have countEq : count = 1#usize := UScalar.eq_of_val_eq written.variables
      have workEq : work = 6#usize := UScalar.eq_of_val_eq written.work
      have endsEq : sourceEnds = base.ends := by
        apply Subtype.ext
        apply (show Function.Injective (UScalar.val : Std.Usize → Nat) from
          fun _ _ same => UScalar.eq_of_val_eq same).list_map
        exact endTable
      have literalsEq : sourceLiterals = base.literals := by
        apply Subtype.ext
        apply Intuit.Rup.decode_injective.list_map
        exact literalTable
      cases sourceEq
      cases countEq
      cases workEq
      cases endsEq
      cases literalsEq
      rfl
  exact ⟨afterEnds, afterLiterals, same ▸ run⟩

private theorem proof_ready : Intuit.Rup.AdmissionReady
    (Intuit.Rup.rawProof base proof.steps proof.literals proof.hints) proofLimits := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> decide
  · constructor
    · decide
    · intro index inside
      have zero : index = 0 := by change index < 1 at inside; omega
      subst index
      constructor
      · decide
      · decide
      · intro position _ impossible
        change position < 0 at impossible
        omega
      · intro position _ inside
        change position < 2 at inside
        have positions : position = 0 ∨ position = 1 := by omega
        rcases positions with rfl | rfl <;> decide
      · decide
    · decide
    · decide
  · decide

private theorem replay_ready (rp : rup.RupProof)
    (built : Intuit.Rup.Constructed base proof.steps proof.literals proof.hints proofLimits rp)
    (assignments : Intuit.Rup.Assignments) (trail : Slice Std.Usize)
    (assignmentCapacity : 1 ≤ assignments.val.length) (trailCapacity : 1 ≤ trail.val.length)
    (remaining : Std.Usize) (residual : remaining.val + rp.admission_work.val = proofLimits.work.val) :
    Intuit.Rup.ReplayReady rp (Slice.len empty) (Slice.len assignments) (Slice.len trail)
      { proofLimits with work := remaining } ∧
    Intuit.Rup.checkWork rp empty ≤ remaining.val ∧
    Intuit.Rup.AdditionsAccepted rp (Intuit.Rup.baseline empty) := by
  obtain ⟨sourceEq, stepsEq, literalsEq, hintsEq, _, dimensions, admissionWork, _⟩ := built
  have remainingEq : remaining.val = 9 := by
    change rp.admission_work.val = 3 at admissionWork
    change remaining.val + rp.admission_work.val = 12 at residual
    omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sourceEq, stepsEq, literalsEq, hintsEq]
      obtain ⟨atoms, nodes, count, baseEnds, baseLiterals, steps, candidates, hints, clauses⟩ := dimensions
      exact ⟨atoms, nodes, count, baseEnds, baseLiterals, steps, candidates, hints, clauses⟩
    · rw [sourceEq]; rfl
    · rw [sourceEq]; exact assignmentCapacity
    · rw [sourceEq]; exact trailCapacity
  · simp [Intuit.Rup.checkWork, Intuit.Rup.replayWork, Intuit.Rup.additionWork,
      Intuit.Rup.propagationWork, Intuit.Rup.hintSegment, Intuit.Rup.header, Intuit.Rup.hintStart,
      Intuit.Rup.literalStart, Intuit.Rup.spanClause, Intuit.Rup.clauseSpan, Intuit.Rup.baseSpan,
      Intuit.Rup.learnedSpan, Intuit.Rup.selected, Intuit.Rup.segment, sourceEq, stepsEq, literalsEq,
      hintsEq, base, bottom, proof, empty, Intuit.Rup.seedCost, remainingEq]
  · intro index inside
    have zero : index = 0 := by rw [stepsEq] at inside; change index < 1 at inside; omega
    subst index
    simp [Intuit.Rup.acceptsAddition, Intuit.Rup.database, Intuit.Rup.hintSegment, Intuit.Rup.header,
      Intuit.Rup.hintStart, Intuit.Rup.literalStart, Intuit.Rup.spanClause, Intuit.Rup.baseSpan,
      Intuit.Rup.learnedSpan, Intuit.Rup.selected, Intuit.Rup.segment, sourceEq, stepsEq, literalsEq,
      hintsEq, base, bottom, proof, empty, Intuit.Rup.baseline, Intuit.Cnf.decode,
      CNF.Rup.checkAddition, CNF.Rup.negate, CNF.Rup.propagate, CNF.Rup.lookup, CNF.Rup.scan,
      CNF.Rup.partialValue, CNF.Rup.force]

private theorem bottom_accepts (subject : frontier.FrontierQuery) (claim : dense.universal.DenseClaim)
    (assignments : Intuit.Rup.Assignments) (trail : Slice Std.Usize)
    (assignmentCapacity : 1 ≤ assignments.val.length) (trailCapacity : 1 ≤ trail.val.length) :
    ∃ conclusion encoding assignment rollback,
      intuit_boundary_certify_extraction_root (boundary subject claim) proof empty (scratch assignments trail) limits =
        ok (.Ok conclusion, encoding, assignment, rollback) ∧
      Certify.ScratchFrames (boundary subject claim) (scratch assignments trail) encoding assignment rollback ∧
      Certify.Success (boundary subject claim) proof empty (scratch assignments trail) limits
        conclusion encoding assignment rollback := by
  obtain ⟨afterEnds, afterLiterals, encodingRun⟩ := bottom_encoded
  obtain ⟨encoded, ready⟩ := Intuit.Cnf.returned bottom ends literals limits bottom_valid (by decide)
    base afterEnds afterLiterals encodingRun
  obtain ⟨result, after, afterTrail, run, outcome⟩ := Certify.certify_encoded encoded ready bottom_valid (by decide)
    proof empty assignments trail proofLimits
  obtain ⟨used, rfl⟩ := Certify.encoded_sufficient outcome proof_ready
    (fun rp built remaining residual =>
      replay_ready rp built assignments trail assignmentCapacity trailCapacity remaining residual)
  apply Certify.accepts_of_stages (boundary subject claim) proof empty (scratch assignments trail) limits
    bottom_valid (by change 0 < bottom.nodes.val.length; decide) rfl rfl { remaining := limits.work } _ base afterEnds afterLiterals
    encodingRun 12#usize (by decide) used after afterTrail run
  rw [dense.boundary.unassumed, dense.boundary.unassumed_loop, loop]
  rfl

theorem direct_bottom_forced (subject : frontier.FrontierQuery) (assignments : Intuit.Rup.Assignments)
    (trail : Slice Std.Usize) (assignmentCapacity : 1 ≤ assignments.val.length) (trailCapacity : 1 ≤ trail.val.length) :
    ∃ conclusion encoding assignment rollback,
      intuit_boundary_certify_extraction_root (boundary subject .Forced) proof empty (scratch assignments trail) limits =
        ok (.Ok conclusion, encoding, assignment, rollback) ∧
      conclusion.subject = subject ∧ conclusion.claim = .Forced ∧ conclusion.records = 7#usize ∧
      conclusion.work.val ≤ 18 ∧
      Certify.ScratchFrames (boundary subject .Forced) (scratch assignments trail) encoding assignment rollback := by
  obtain ⟨conclusion, encoding, assignment, rollback, run, frames, success⟩ :=
    bottom_accepts subject .Forced assignments trail assignmentCapacity trailCapacity
  obtain ⟨subjectEq, claimEq, recordsEq, _, _, _, _, budget, _⟩ := success
  exact ⟨conclusion, encoding, assignment, rollback, run, subjectEq, claimEq, recordsEq, budget, frames⟩

theorem direct_bottom_notForced (subject : frontier.FrontierQuery) (assignments : Intuit.Rup.Assignments)
    (trail : Slice Std.Usize) (assignmentCapacity : 1 ≤ assignments.val.length) (trailCapacity : 1 ≤ trail.val.length) :
    ∃ conclusion encoding assignment rollback,
      intuit_boundary_certify_extraction_root (boundary subject .NotForced) proof empty (scratch assignments trail) limits =
        ok (.Ok conclusion, encoding, assignment, rollback) ∧
      conclusion.subject = subject ∧ conclusion.claim = .NotForced ∧ conclusion.records = 7#usize ∧
      conclusion.work.val ≤ 18 ∧
      Certify.ScratchFrames (boundary subject .NotForced) (scratch assignments trail) encoding assignment rollback := by
  obtain ⟨conclusion, encoding, assignment, rollback, run, frames, success⟩ :=
    bottom_accepts subject .NotForced assignments trail assignmentCapacity trailCapacity
  obtain ⟨subjectEq, claimEq, recordsEq, _, _, _, _, budget, _⟩ := success
  exact ⟨conclusion, encoding, assignment, rollback, run, subjectEq, claimEq, recordsEq, budget, frames⟩

private def threeBits : Slice Bool := ⟨[false, true, true], by scalar_tac⟩
private def threeBoundary (subject : frontier.FrontierQuery) (claim : dense.universal.DenseClaim) :
    dense.boundary.BoundaryFormula :=
  { boundary subject claim with
    layout := { (boundary subject claim).layout with atoms := 3#usize },
    formula := { bottom with atoms := 3#usize } }
private def scanLimits (work : Std.Usize) : error.Limits :=
  ⟨0#usize, 0#usize, 0#usize, 0#usize, work⟩
private def malformed : dense.boundary.BoundaryProof :=
  ⟨⟨[], by scalar_tac⟩, ⟨[], by scalar_tac⟩, ⟨[], by scalar_tac⟩⟩

private theorem firstScan : dense.boundary.unassumed threeBits { remaining := 2#usize } =
    ok (.Err (.Assumption 1#usize)) := by
  obtain ⟨result, run, outcome⟩ := Certify.unassumed threeBits { remaining := 2#usize }
  cases result with
  | Ok rest =>
    have impossible := outcome.1 1 (by decide)
    change true = false at impossible
    cases impossible
  | Err failure =>
    cases failure with
    | Assumption position =>
      obtain ⟨_, _, assumed, charged⟩ := outcome
      change position.val + 1 ≤ 2 at charged
      have choices : position.val = 0 ∨ position.val = 1 := by omega
      rcases choices with zero | one
      · simp [threeBits, zero] at assumed
      · have same : position = 1#usize := UScalar.eq_of_val_eq one
        exact same ▸ run
    | Refused refusal =>
      cases refusal with
      | Budget kind =>
        cases kind <;> simp only [Certify.AssumptionOutcome] at outcome
        obtain ⟨index, prior, charged⟩ := outcome
        change index.val = 2 at charged
        have impossible := prior 1 (by omega)
        change true = false at impossible
        cases impossible
      | Overflow => cases outcome
      | Storage _ _ => cases outcome
    | Encoding _ => cases outcome
    | Proof _ => cases outcome
    | AssumptionLength _ _ => cases outcome

private theorem exhaustedScan : dense.boundary.unassumed threeBits { remaining := 1#usize } =
    ok (.Err (.Refused Intuit.workRefusal)) := by
  obtain ⟨result, run, outcome⟩ := Certify.unassumed threeBits { remaining := 1#usize }
  cases result with
  | Ok rest =>
    have impossible := outcome.2
    change rest.remaining.val + 3 = 1 at impossible
    omega
  | Err failure =>
    cases failure with
    | Assumption position =>
      obtain ⟨_, _, assumed, charged⟩ := outcome
      change position.val + 1 ≤ 1 at charged
      have zero : position.val = 0 := by omega
      simp [threeBits, zero] at assumed
    | Refused refusal =>
      cases refusal with
      | Budget kind =>
        cases kind <;> simp only [Certify.AssumptionOutcome] at outcome
        exact run
      | Overflow => cases outcome
      | Storage _ _ => cases outcome
    | Encoding _ => cases outcome
    | Proof _ => cases outcome
    | AssumptionLength _ _ => cases outcome

theorem assumption_length_before_work (self : dense.boundary.BoundaryFormula)
    (candidate : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (storage : dense.boundary.BoundaryScratch) (allowance : error.Limits)
    (different : Slice.len assumptions ≠ self.layout.atoms) :
    intuit_boundary_certify_extraction_root self candidate assumptions storage allowance =
      ok (.Err (.AssumptionLength self.layout.atoms (Slice.len assumptions)), storage, storage, storage) := by
  have unequal : (Slice.len assumptions != self.layout.atoms) = true := by simpa using different
  rw [intuit_boundary_certify_extraction_root, dense.boundary.BoundaryFormula.certify]
  simp only [unequal, ite_true, bind_tc_ok]
  rfl

theorem first_true_before_encoding (subject : frontier.FrontierQuery) (claim : dense.universal.DenseClaim)
    (storage : dense.boundary.BoundaryScratch) :
    intuit_boundary_certify_extraction_root (threeBoundary subject claim) malformed threeBits storage
      (scanLimits 2#usize) = ok (.Err (.Assumption 1#usize), storage, storage, storage) := by
  have same : Slice.len threeBits = (threeBoundary subject claim).layout.atoms := rfl
  rw [intuit_boundary_certify_extraction_root, dense.boundary.BoundaryFormula.certify]
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [show (scanLimits 2#usize).work = 2#usize from rfl, firstScan]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  rfl

theorem work_charge_before_true (subject : frontier.FrontierQuery) (claim : dense.universal.DenseClaim)
    (storage : dense.boundary.BoundaryScratch) :
    intuit_boundary_certify_extraction_root (threeBoundary subject claim) malformed threeBits storage
      (scanLimits 1#usize) = ok (.Err (.Refused Intuit.workRefusal), storage, storage, storage) := by
  have same : Slice.len threeBits = (threeBoundary subject claim).layout.atoms := rfl
  rw [intuit_boundary_certify_extraction_root, dense.boundary.BoundaryFormula.certify]
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rw [show (scanLimits 1#usize).work = 1#usize from rfl, exhaustedScan]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  rfl

theorem empty_assumptions_free : dense.boundary.unassumed empty { remaining := 0#usize } =
    ok (.Ok { remaining := 0#usize }) := by
  rw [dense.boundary.unassumed, dense.boundary.unassumed_loop, loop]
  rfl

private theorem malformedRun (assignments : Intuit.Rup.Assignments) (trail : Slice Std.Usize) :
    dense.boundary.certify_encoded base malformed empty assignments trail proofLimits =
      ok (.Err (.Proof (.Rejected .EmptyProof)), assignments, trail) := by
  obtain ⟨result, dimensionsRun, dimensionsOutcome⟩ :=
    Intuit.Rup.dimensions_run base 0#usize 0#usize 0#usize proofLimits
  cases result with
  | Err refusal =>
    exact False.elim (dimensionsOutcome (by constructor <;> decide))
  | Ok done =>
    cases done
    change rup.admit.dimensions base (Slice.len malformed.steps) (Slice.len malformed.literals)
      (Slice.len malformed.hints) proofLimits = _ at dimensionsRun
    rw [dense.boundary.certify_encoded, rup.Cnf.rup_proof, rup.admit.proof, dimensionsRun]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.is_empty]
    rfl

theorem malformed_proof_preserves_replay_scratch (assignments : Intuit.Rup.Assignments)
    (trail : Slice Std.Usize) :
    dense.boundary.certify_encoded base malformed empty assignments trail proofLimits =
      ok (.Err (.Proof (.Rejected .EmptyProof)), assignments, trail) := malformedRun assignments trail

theorem encoding_before_malformed_proof (subject : frontier.FrontierQuery) (claim : dense.universal.DenseClaim)
    (assignments : Intuit.Rup.Assignments) (trail : Slice Std.Usize) :
    intuit_boundary_certify_extraction_root (boundary subject claim) malformed empty (scratch assignments trail)
      { limits with work := 0#usize } =
        ok (.Err (.Encoding (.Refused Intuit.workRefusal)), scratch assignments trail,
          scratch assignments trail, scratch assignments trail) := by
  rw [intuit_boundary_certify_extraction_root, dense.boundary.BoundaryFormula.certify]
  have same : Slice.len empty = (boundary subject claim).layout.atoms := rfl
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false, empty_assumptions_free, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem shared_admission_replay_allowance (assignments : Intuit.Rup.Assignments) (trail : Slice Std.Usize)
    (assignmentCapacity : 1 ≤ assignments.val.length) (trailCapacity : 1 ≤ trail.val.length) :
    ∃ after,
      dense.boundary.certify_encoded base proof empty assignments trail { limits with work := 3#usize } =
        ok (.Err (.Proof (.Refused Intuit.workRefusal)), after, trail) := by
  let allowance : error.Limits := { limits with work := 3#usize }
  have admittedReady : Intuit.Rup.AdmissionReady
      (Intuit.Rup.rawProof base proof.steps proof.literals proof.hints) allowance := by
    obtain ⟨dimensions, admittedSyntax, _⟩ := proof_ready
    obtain ⟨atoms, nodes, count, baseEnds, baseLiterals, steps, candidates, hints, clauses⟩ := dimensions
    exact ⟨⟨atoms, nodes, count, baseEnds, baseLiterals, steps, candidates, hints, clauses⟩, admittedSyntax, by decide⟩
  obtain ⟨rp, admitted⟩ := (Intuit.Rup.construct_accept_iff base proof.steps proof.literals proof.hints allowance).mpr admittedReady
  have built := Intuit.Rup.constructed base proof.steps proof.literals proof.hints allowance rp admitted
  have admissionWork : rp.admission_work = 3#usize := UScalar.eq_of_val_eq built.work
  have encodingEq := built.encoding
  have replayReady : Intuit.Rup.ReplayReady rp (Slice.len empty) (Slice.len assignments) (Slice.len trail)
      { allowance with work := 0#usize } := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [encodingEq, built.steps, built.literals, built.hints]
      obtain ⟨atoms, nodes, count, baseEnds, baseLiterals, steps, candidates, hints, clauses⟩ := built.dimensions
      exact ⟨atoms, nodes, count, baseEnds, baseLiterals, steps, candidates, hints, clauses⟩
    · rw [encodingEq]; rfl
    · rw [encodingEq]; exact assignmentCapacity
    · rw [encodingEq]; exact trailCapacity
  obtain ⟨replayAdmission, replayAdmissionRun, replayAdmissionOutcome⟩ :=
    Intuit.Rup.replay_admit rp (Slice.len empty) (Slice.len assignments) (Slice.len trail)
      { allowance with work := 0#usize }
  cases replayAdmission with
  | Err failure => exact False.elim (replayAdmissionOutcome replayReady)
  | Ok done =>
    cases done
    obtain ⟨initialized, after, initializationRun, _, initializationOutcome⟩ :=
      Intuit.Rup.initialize_run rp.encoding.«variables» empty assignments { remaining := 0#usize }
        (by rw [encodingEq]; exact assignmentCapacity) (by rw [encodingEq]; decide)
    cases initialized with
    | Ok state =>
      have impossible := initializationOutcome.2.1
      rw [encodingEq] at impossible
      change state.budget.remaining.val + 1 + 0 = 0 at impossible
      omega
    | Err refusal =>
      have refusalEq := initializationOutcome.1
      cases refusalEq
      have replayRun : rup.replay.check rp empty assignments trail 0#usize =
          ok (.Err (.Refused Intuit.workRefusal), after, trail) := by
        rw [rup.replay.check]
        simp only [cnf.Cnf.impl.variables, bind_tc_ok]
        rw [initializationRun]
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
        rfl
      have checkRun : rup.RupProof.check rp empty assignments trail { allowance with work := 0#usize } =
          ok (.Err (.Refused Intuit.workRefusal), after, trail) := by
        rw [rup.RupProof.check, replayAdmissionRun]
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        rw [replayRun]
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
        rfl
      refine ⟨after, ?_⟩
      change rup.Cnf.rup_proof base proof.steps proof.literals proof.hints allowance = _ at admitted
      rw [dense.boundary.certify_encoded, admitted]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, rup.RupProof.impl.admission_work]
      rw [admissionWork]
      have subtraction : allowance.work - 3#usize = ok 0#usize := by
        obtain ⟨remaining, subtracted, spec⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := 3#usize) (y := 3#usize) (by decide))
        have zero : remaining = 0#usize := UScalar.eq_of_val_eq spec.1
        exact zero ▸ subtracted
      rw [subtraction]
      simp only [bind_tc_ok]
      change rup.RupProof.check rp empty assignments trail { limits with work := 0#usize } = _ at checkRun
      rw [checkRun]
      simp only [bind_tc_ok]
      rfl

private def dirtyAssignments : Intuit.Rup.Assignments := ⟨[some true, some false], by scalar_tac⟩
private def dirtyTrail : Slice Std.Usize := ⟨[41#usize, 43#usize], by scalar_tac⟩

theorem dirty_scratch_tails (subject : frontier.FrontierQuery) (claim : dense.universal.DenseClaim) :
    ∃ conclusion encoding assignment rollback,
      intuit_boundary_certify_extraction_root (boundary subject claim) proof empty
        (scratch dirtyAssignments dirtyTrail) limits = ok (.Ok conclusion, encoding, assignment, rollback) ∧
      encoding.ends.val.getD 2 0#usize = 29#usize ∧
      encoding.literals.val.getD 2 (.Positive 0#usize) = .Negative 13#usize ∧
      assignment.assignments.val.getD 1 none = some false ∧ rollback.trail.val.getD 1 0#usize = 43#usize ∧
      encoding.ends.val.length = 3 ∧ encoding.literals.val.length = 3 ∧
      assignment.assignments.val.length = 2 ∧ rollback.trail.val.length = 2 := by
  obtain ⟨conclusion, encoding, assignment, rollback, run, frames, _⟩ :=
    bottom_accepts subject claim dirtyAssignments dirtyTrail (by decide) (by decide)
  obtain ⟨_, _, _, endFrame, literalFrame, assignmentFrame, trailFrame⟩ := frames
  refine ⟨conclusion, encoding, assignment, rollback, run, ?_, ?_, ?_, ?_,
    endFrame.1, literalFrame.1, assignmentFrame.1, trailFrame.1⟩
  · exact endFrame.2 2 (by change (Intuit.Cnf.asserted bottom).length ≤ 2; decide)
  · exact literalFrame.2 2 (by change (Intuit.Cnf.asserted bottom).flatten.length ≤ 2; decide)
  · exact assignmentFrame.2 1 (by change bottom.atoms.val + bottom.nodes.val.length ≤ 1; decide)
  · exact trailFrame.2 1 (by change bottom.atoms.val + bottom.nodes.val.length ≤ 1; decide)

end Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.direct_bottom_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.direct_bottom_forced

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.direct_bottom_notForced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.direct_bottom_notForced

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.assumption_length_before_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.assumption_length_before_work

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.first_true_before_encoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.first_true_before_encoding

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.work_charge_before_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.work_charge_before_true

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.empty_assumptions_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.empty_assumptions_free

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.malformed_proof_preserves_replay_scratch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.malformed_proof_preserves_replay_scratch

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.encoding_before_malformed_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.encoding_before_malformed_proof

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.shared_admission_replay_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.shared_admission_replay_allowance

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.dirty_scratch_tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples.dirty_scratch_tails
