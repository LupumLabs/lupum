import Intuit.Frontier.Negation.Pending

/-! Independent syntax, semantics, and a sufficient bound guarantee useful acceptance. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result intuit

abbrev candidate (encoding : cnf.Cnf) (evidence : frontier.negation.Evidence) : rup.RupProof :=
  Intuit.Rup.rawProof encoding evidence.steps evidence.literals evidence.hints

def admissionWork (evidence : frontier.negation.Evidence) : ℕ :=
  evidence.steps.val.length + evidence.literals.val.length + evidence.hints.val.length

def pendingWork (encoding : cnf.Cnf) (evidence : frontier.negation.Evidence) (assumptions : Slice Bool) : ℕ :=
  admissionWork evidence + Intuit.Rup.checkWork (candidate encoding evidence) assumptions

structure PendingReady (encoding : cnf.Cnf) (evidence : frontier.negation.Evidence)
    (assumptions : Slice Bool) (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize)
    (limits : error.Limits) : Prop where
  admission : Intuit.Rup.AdmissionReady (candidate encoding evidence) limits
  replay : Intuit.Rup.ReplayReady (candidate encoding evidence) (Slice.len assumptions)
    (Slice.len storage) (Slice.len trail) limits
  accepted : Intuit.Rup.AdditionsAccepted (candidate encoding evidence) (Intuit.Rup.baseline assumptions)
  work : pendingWork encoding evidence assumptions ≤ limits.work.val

private theorem replay_work_receipt (proof : rup.RupProof) (used : Std.Usize) (count : ℕ) :
    Intuit.Rup.replayWork { proof with admission_work := used } count = Intuit.Rup.replayWork proof count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [Intuit.Rup.replayWork, ih]
    rfl

private theorem check_work_receipt (proof : rup.RupProof) (used : Std.Usize) (assumptions : Slice Bool) :
    Intuit.Rup.checkWork { proof with admission_work := used } assumptions = Intuit.Rup.checkWork proof assumptions := by
  simp only [Intuit.Rup.checkWork, replay_work_receipt]

private theorem constructed_candidate {encoding : cnf.Cnf} {evidence : frontier.negation.Evidence}
    {limits : error.Limits} {proof : rup.RupProof}
    (built : Intuit.Rup.Constructed encoding evidence.steps evidence.literals evidence.hints limits proof) :
    proof = { candidate encoding evidence with admission_work := proof.admission_work } := by
  cases proof with
  | mk retained steps literals hints used =>
    obtain ⟨rfl, rfl, rfl, rfl, _⟩ := built
    rfl

private theorem replay_ready_work {proof : rup.RupProof} {assumptions assignments trail : Std.Usize}
    {limits : error.Limits} (ready : Intuit.Rup.ReplayReady proof assumptions assignments trail limits)
    (work : Std.Usize) : Intuit.Rup.ReplayReady proof assumptions assignments trail { limits with work } := by
  rcases ready with ⟨⟨a, n, v, be, bl, s, l, h, c⟩, same, capacity, rollback⟩
  exact ⟨⟨a, n, v, be, bl, s, l, h, c⟩, same, capacity, rollback⟩

theorem pending_accepts
    {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits} {F : formula.Formula}
    {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
    {encodingLimits : error.Limits} {encoding : cnf.Cnf}
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (evidence : frontier.negation.Evidence) (assumptions : Slice Bool)
    (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (ready : PendingReady encoding evidence assumptions storage trail limits) :
    ∃ used afterStorage afterTrail,
      frontier.negation.pending encoding evidence assumptions storage trail limits = ok (.Ok used, afterStorage, afterTrail) ∧
      PendingOutcome encoding evidence assumptions storage trail limits (.Ok used) afterStorage afterTrail := by
  obtain ⟨result, afterStorage, afterTrail, run, outcome⟩ :=
    pending_run formed encoded evidence assumptions storage trail limits
  cases result with
  | Ok used => exact ⟨used, afterStorage, afterTrail, run, outcome⟩
  | Err failure =>
    rcases outcome.2.2 with ⟨rejected, _, _⟩ | ⟨proof, remaining, admitted, admissionCost, replayed⟩
    · obtain ⟨proof, existsProof⟩ := (Intuit.Rup.construct_accept_iff encoding evidence.steps evidence.literals evidence.hints limits).mpr ready.admission
      have impossible := rejected.symm.trans existsProof
      cases impossible
    · have built := Intuit.Rup.constructed encoding evidence.steps evidence.literals evidence.hints limits proof admitted
      have same := constructed_candidate built
      have replayReady : Intuit.Rup.ReplayReady proof (Slice.len assumptions) (Slice.len storage) (Slice.len trail)
          { limits with work := remaining } := by
        apply replay_ready_work
        rw [same]
        exact ⟨ready.replay.dimensions, ready.replay.assumptions, ready.replay.assignments, ready.replay.trail⟩
      have sufficient : Intuit.Rup.checkWork proof assumptions ≤ remaining.val := by
        rw [same, check_work_receipt]
        have bound := ready.work
        have cost := built.work
        change admissionWork evidence + Intuit.Rup.checkWork (candidate encoding evidence) assumptions ≤ limits.work.val at bound
        change proof.admission_work.val = admissionWork evidence at cost
        omega
      have accepted : Intuit.Rup.AdditionsAccepted proof (Intuit.Rup.baseline assumptions) := by
        rw [same]
        exact ready.accepted
      obtain ⟨refutation, finalStorage, finalTrail, available, _⟩ :=
        Intuit.Rup.constructed_check_accepts formed encoded admitted assumptions storage trail
          { limits with work := remaining } replayReady sufficient accepted
      rw [replayed] at available
      cases available

theorem PendingReady.more_work {encoding : cnf.Cnf} {evidence : frontier.negation.Evidence}
    {assumptions : Slice Bool} {storage : Intuit.Rup.Assignments} {trail : Slice Std.Usize} {limits : error.Limits}
    (ready : PendingReady encoding evidence assumptions storage trail limits)
    (work : Std.Usize) (larger : limits.work.val ≤ work.val) :
    PendingReady encoding evidence assumptions storage trail { limits with work } := by
  obtain ⟨dimensions, wellFormed, admission⟩ := ready.admission
  rcases dimensions with ⟨a, n, v, be, bl, s, l, h, c⟩
  exact ⟨⟨⟨a, n, v, be, bl, s, l, h, c⟩, wellFormed, admission.trans larger⟩,
    replay_ready_work ready.replay work, ready.accepted, ready.work.trans larger⟩

theorem PendingReady.same_lengths {encoding : cnf.Cnf} {evidence : frontier.negation.Evidence}
    {assumptions : Slice Bool} {storage : Intuit.Rup.Assignments} {trail : Slice Std.Usize} {limits : error.Limits}
    (ready : PendingReady encoding evidence assumptions storage trail limits)
    (nextStorage : Intuit.Rup.Assignments) (nextTrail : Slice Std.Usize)
    (storageLength : nextStorage.val.length = storage.val.length) (trailLength : nextTrail.val.length = trail.val.length) :
    PendingReady encoding evidence assumptions nextStorage nextTrail limits := by
  have storageSame : Slice.len nextStorage = Slice.len storage := UScalar.eq_of_val_eq storageLength
  have trailSame : Slice.len nextTrail = Slice.len trail := UScalar.eq_of_val_eq trailLength
  refine ⟨ready.admission, ?_, ready.accepted, ready.work⟩
  rw [storageSame, trailSame]
  exact ready.replay

theorem pending_bounded
    {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits} {F : formula.Formula}
    {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
    {encodingLimits : error.Limits} {encoding : cnf.Cnf}
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (evidence : frontier.negation.Evidence) (assumptions : Slice Bool)
    (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (used : Std.Usize) (afterStorage : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize)
    (returned : PendingReturned encoding evidence assumptions storage trail limits used afterStorage afterTrail) :
    used.val ≤ pendingWork encoding evidence assumptions := by
  obtain ⟨_, proof, remaining, refutation, admitted, _, replayed, cost⟩ := returned
  obtain ⟨result, finalStorage, finalTrail, actual, outcome⟩ :=
    Intuit.Rup.constructed_check_run formed encoded admitted assumptions storage trail { limits with work := remaining }
  rw [replayed] at actual
  cases Result.ok.inj actual
  have bounded := outcome.2.2.boundedWork
  have built := Intuit.Rup.constructed encoding evidence.steps evidence.literals evidence.hints limits proof admitted
  have admissionCost : proof.admission_work.val = admissionWork evidence := built.work
  rw [constructed_candidate built, check_work_receipt] at bounded
  change used.val ≤ admissionWork evidence + Intuit.Rup.checkWork (candidate encoding evidence) assumptions
  omega

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.pending_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.pending_accepts

/-- info: 'Intuit.Frontier.Negation.PendingReady.more_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.PendingReady.more_work

/-- info: 'Intuit.Frontier.Negation.PendingReady.same_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.PendingReady.same_lengths

/-- info: 'Intuit.Frontier.Negation.pending_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.pending_bounded
