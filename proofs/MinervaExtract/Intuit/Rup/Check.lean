import Intuit.Rup.AdmissionLimits
import Intuit.Rup.Tables

/-! The generated public result retains its exact subject and positive assumption slice. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result WP intuit MinervaOrder.Intuitionistic.Finite

structure Checked (proof : rup.RupProof) (sourceAssumptions : Slice Bool) (limits : error.Limits)
    (result : rup.RupRefutation) (storage : Assignments) (trail : Slice Std.Usize) : Prop where
  encoding : result.encoding = proof.encoding
  assumptions : result.assumptions = sourceAssumptions
  work : result.work.val ≤ limits.work.val
  restored : Trail proof.encoding.«variables».val (baseline sourceAssumptions) 0 storage trail
  refuted : Refuted proof sourceAssumptions
  accepted : AdditionsAccepted proof (baseline sourceAssumptions)
  boundedWork : result.work.val ≤ checkWork proof sourceAssumptions

def CheckOutcome (proof : rup.RupProof) (assumptions : Slice Bool) (storage : Assignments)
    (trail : Slice Std.Usize) (limits : error.Limits) (result : core.result.Result rup.RupRefutation rup.RupError)
    (afterStorage : Assignments) (afterTrail : Slice Std.Usize) : Prop :=
  Frame none storage afterStorage proof.encoding.«variables».val ∧
    Frame 0#usize trail afterTrail proof.encoding.«variables».val ∧
    match result with
    | .Err error =>
        (ReplayReady proof (Slice.len assumptions) (Slice.len storage) (Slice.len trail) limits →
          ReplayOutcome proof assumptions limits.work.val (checkWork proof assumptions) afterStorage afterTrail (.Err error)) ∧
        (¬ReplayReady proof (Slice.len assumptions) (Slice.len storage) (Slice.len trail) limits →
          afterStorage = storage ∧ afterTrail = trail)
    | .Ok refutation => Checked proof assumptions limits refutation afterStorage afterTrail

theorem check_run (proof : rup.RupProof) (assumptions : Slice Bool) (storage : Assignments)
    (trail : Slice Std.Usize) (limits : error.Limits)
    (shape : ReplayShape proof) (terminal : FinalEmpty proof)
    (originals : proof.encoding.formula.atoms.val ≤ proof.encoding.«variables».val) :
    ∃ result afterStorage afterTrail,
      intuit_rup_check_extraction_root proof assumptions storage trail limits = ok (result, afterStorage, afterTrail) ∧
      CheckOutcome proof assumptions storage trail limits result afterStorage afterTrail := by
  unfold CheckOutcome
  obtain ⟨result, admitted, ready⟩ := replay_admit proof (Slice.len assumptions) (Slice.len storage) (Slice.len trail) limits
  rw [intuit_rup_check_extraction_root, rup.RupProof.check, admitted]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact ⟨_, _, _, rfl, frame_refl .., frame_refl ..,
      fun valid => False.elim (ready valid), fun _ => ⟨rfl, rfl⟩⟩
  | Ok value =>
    cases value
    have vocabulary : assumptions.val.length ≤ proof.encoding.«variables».val := by
      have same := congrArg UScalar.val ready.assumptions
      change assumptions.val.length = proof.encoding.formula.atoms.val at same
      omega
    obtain ⟨result, afterStorage, afterTrail, replayed, framed, trailFrame, outcome⟩ :=
      replay_run proof assumptions storage trail limits.work shape terminal vocabulary ready.assignments ready.trail
    rw [replayed]
    simp only [bind_tc_ok]
    cases result with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, _, _, rfl, framed, trailFrame, fun _ => outcome, fun invalid => False.elim (invalid ready)⟩
    | Ok budget =>
      change ∃ result finalStorage finalTrail,
        (do
          let used ← limits.work - budget.remaining
          ok (core.result.Result.Ok ({ encoding := proof.encoding, assumptions, work := used } : rup.RupRefutation),
            afterStorage, afterTrail)) =
          ok (result, finalStorage, finalTrail) ∧ _
      have budgetBound : budget.remaining.val ≤ limits.work.val := outcome.1
      obtain ⟨used, subtracted, usedSpec⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := limits.work) (y := budget.remaining) (by scalar_tac))
      rw [subtracted]
      simp only [bind_tc_ok]
      have usedWork : used.val = limits.work.val - budget.remaining.val := usedSpec.1
      refine ⟨_, _, _, rfl, framed, trailFrame, rfl, rfl, ?_, outcome.2.1, outcome.2.2.1, outcome.2.2.2.1, ?_⟩
      · change used.val ≤ limits.work.val
        omega
      · have bounded := outcome.2.2.2.2
        change used.val ≤ checkWork proof assumptions
        omega

theorem check_sufficient {proof : rup.RupProof} {assumptions : Slice Bool} {before after : Assignments}
    {beforeTrail afterTrail : Slice Std.Usize} {limits : error.Limits}
    {result : core.result.Result rup.RupRefutation rup.RupError}
    (outcome : CheckOutcome proof assumptions before beforeTrail limits result after afterTrail)
    (ready : ReplayReady proof (Slice.len assumptions) (Slice.len before) (Slice.len beforeTrail) limits)
    (sufficient : checkWork proof assumptions ≤ limits.work.val)
    (accepted : AdditionsAccepted proof (baseline assumptions)) :
    ∃ refutation, result = .Ok refutation := by
  cases result with
  | Ok refutation => exact ⟨refutation, rfl⟩
  | Err error =>
    obtain ⟨_, impossible⟩ := replay_sufficient (outcome.2.2.1 ready) sufficient accepted
    cases impossible

theorem checked_refuted {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {proof : rup.RupProof} {encodingLimits limits : error.Limits}
    {assumptions : Slice Bool} {refutation : rup.RupRefutation} {storage : Assignments} {trail : Slice Std.Usize}
    (encoded : Cnf.Encoded F ends literals proof.encoding afterEnds afterLiterals)
    (ready : Cnf.Ready F ends literals encodingLimits)
    (checked : Checked proof assumptions limits refutation storage trail) :
    ¬∃ values, CNF.Rup.Compatible (baseline refutation.assumptions) values ∧
      CNF.Satisfies (Cnf.clauses refutation.encoding) values := by
  rw [checked.encoding, checked.assumptions]
  exact encoded_refuted encoded ready assumptions checked.refuted

end Intuit.Rup

/-- info: 'Intuit.Rup.check_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.check_run

/-- info: 'Intuit.Rup.check_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.check_sufficient

/-- info: 'Intuit.Rup.checked_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.checked_refuted
