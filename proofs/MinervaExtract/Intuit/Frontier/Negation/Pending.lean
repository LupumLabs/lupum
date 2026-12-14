import Intuit.Frontier.Negation.Profile

/-! One allowance pays actual admission and replay, including every failure frame. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result WP intuit

abbrev admission (encoding : cnf.Cnf) (evidence : frontier.negation.Evidence)
    (limits : error.Limits) :=
  intuit_rup_proof_extraction_root encoding evidence.steps evidence.literals evidence.hints limits

def PendingReturned (encoding : cnf.Cnf) (evidence : frontier.negation.Evidence)
    (assumptions : Slice Bool) (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize)
    (limits : error.Limits) (used : Std.Usize) (afterStorage : Intuit.Rup.Assignments)
    (afterTrail : Slice Std.Usize) : Prop :=
  used.val ≤ limits.work.val ∧ ∃ proof remaining refutation,
    admission encoding evidence limits = ok (.Ok proof) ∧
    remaining.val + proof.admission_work.val = limits.work.val ∧
    intuit_rup_check_extraction_root proof assumptions storage trail { limits with work := remaining } =
      ok (.Ok refutation, afterStorage, afterTrail) ∧
    used.val = proof.admission_work.val + refutation.work.val

def PendingFailure (encoding : cnf.Cnf) (evidence : frontier.negation.Evidence)
    (assumptions : Slice Bool) (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize)
    (limits : error.Limits) (failure : rup.RupError) (afterStorage : Intuit.Rup.Assignments)
    (afterTrail : Slice Std.Usize) : Prop :=
  (admission encoding evidence limits = ok (.Err failure) ∧
    afterStorage = storage ∧ afterTrail = trail) ∨
  ∃ proof remaining,
    admission encoding evidence limits = ok (.Ok proof) ∧
    remaining.val + proof.admission_work.val = limits.work.val ∧
    intuit_rup_check_extraction_root proof assumptions storage trail { limits with work := remaining } =
      ok (.Err failure, afterStorage, afterTrail)

def PendingOutcome (encoding : cnf.Cnf) (evidence : frontier.negation.Evidence)
    (assumptions : Slice Bool) (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize)
    (limits : error.Limits) (result : core.result.Result Std.Usize rup.RupError)
    (afterStorage : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize) : Prop :=
  Intuit.Rup.Frame none storage afterStorage encoding.«variables».val ∧
    Intuit.Rup.Frame 0#usize trail afterTrail encoding.«variables».val ∧
    match result with
    | .Err failure => PendingFailure encoding evidence assumptions storage trail limits failure afterStorage afterTrail
    | .Ok used => PendingReturned encoding evidence assumptions storage trail limits used afterStorage afterTrail

variable {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits} {F : formula.Formula}
  {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
  {encodingLimits : error.Limits} {encoding : cnf.Cnf}

theorem pending_run
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (evidence : frontier.negation.Evidence) (assumptions : Slice Bool)
    (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (limits : error.Limits) :
    ∃ result afterStorage afterTrail,
      frontier.negation.pending encoding evidence assumptions storage trail limits = ok (result, afterStorage, afterTrail) ∧
      PendingOutcome encoding evidence assumptions storage trail limits result afterStorage afterTrail := by
  obtain ⟨result, admitted, construction⟩ :=
    Intuit.Rup.construct encoding evidence.steps evidence.literals evidence.hints limits
  have admittedOperation := admitted
  rw [intuit_rup_proof_extraction_root] at admittedOperation
  rw [frontier.negation.pending, admittedOperation]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, _, _, rfl, Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl .., Or.inl ⟨admitted, rfl, rfl⟩⟩
  | Ok proof =>
    have admittedBound := construction.budget
    obtain ⟨remaining, subtractAdmission, admissionValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := limits.work) (y := proof.admission_work) (by scalar_tac))
    have admissionCost : remaining.val + proof.admission_work.val = limits.work.val := by
      have difference := admissionValue.1
      omega
    obtain ⟨replayed, afterStorage, afterTrail, replay, checked⟩ :=
      Intuit.Rup.constructed_check_run formed encoded admitted assumptions storage trail { limits with work := remaining }
    have replayOperation := replay
    rw [intuit_rup_check_extraction_root] at replayOperation
    simp only [rup.RupProof.impl.admission_work, bind_tc_ok, subtractAdmission, replayOperation]
    have assignmentFrame := checked.1
    have trailFrame := checked.2.1
    rw [construction.encoding] at assignmentFrame trailFrame
    cases replayed with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, _, _, rfl, assignmentFrame, trailFrame, Or.inr ⟨proof, remaining, admitted, admissionCost, replay⟩⟩
    | Ok refutation =>
      have usedBound : refutation.work.val ≤ remaining.val := checked.2.2.work
      obtain ⟨rest, subtractReplay, replayValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := remaining) (y := refutation.work) (by scalar_tac))
      have replayCost : rest.val + refutation.work.val = remaining.val := by
        have difference := replayValue.1
        omega
      obtain ⟨used, subtractUsed, usedValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := limits.work) (y := rest) (by scalar_tac))
      have totalCost : used.val = proof.admission_work.val + refutation.work.val := by
        have difference := usedValue.1
        omega
      refine ⟨.Ok used, afterStorage, afterTrail, ?_, assignmentFrame, trailFrame, ?_, proof, remaining, refutation,
        admitted, admissionCost, replay, totalCost⟩
      · change (do
          let rest ← remaining - refutation.work
          let used ← limits.work - rest
          ok (core.result.Result.Ok used, afterStorage, afterTrail)) = _
        rw [subtractReplay]
        simp only [bind_tc_ok, subtractUsed]
      · omega

theorem pending_refuted
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    {P : presentation.Presentation} {world : Std.Usize}
    (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    (evidence : frontier.negation.Evidence) (source : Encoding.World P) (assumptions : Slice Bool)
    (bound : Rup.SourceAssumptions P source assumptions)
    (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (used : Std.Usize) (afterStorage : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize)
    (success : frontier.negation.pending encoding evidence assumptions storage trail limits =
      ok (.Ok used, afterStorage, afterTrail)) :
    used.val ≤ limits.work.val ∧
      Intuit.Rup.Frame none storage afterStorage encoding.«variables».val ∧
      Intuit.Rup.Frame 0#usize trail afterTrail encoding.«variables».val ∧
      MinervaOrder.Intuitionistic.Finite.CNF.Unsatisfiable (Encoding.pendingCNF subject source) := by
  obtain ⟨result, finalStorage, finalTrail, actual, outcome⟩ :=
    pending_run formed encoded evidence assumptions storage trail limits
  rw [success] at actual
  cases Result.ok.inj actual
  obtain ⟨bounded, proof, remaining, refutation, admitted, _, replayed, _⟩ := outcome.2.2
  exact ⟨bounded, outcome.1, outcome.2.1,
    Rup.returned_pending_refuted subject formed encoded admitted source assumptions bound storage trail
      { limits with work := remaining } refutation afterStorage afterTrail replayed⟩

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.pending_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.pending_run

/-- info: 'Intuit.Frontier.Negation.pending_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.pending_refuted
