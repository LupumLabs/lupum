import Intuit.Cnf.Soundness
import Intuit.Rup.Construction
import Intuit.Rup.Check

/-! Ordered certification of a valid directly written boundary circuit. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Certify

open Aeneas Aeneas.Std Result ControlFlow WP intuit
open MinervaOrder.Intuitionistic.Finite

def ClearPrefix (assumptions : Slice Bool) (stop : Nat) : Prop :=
  ∀ index, index < stop → assumptions.val.getD index false = false

def AssumptionOutcome (assumptions : Slice Bool) (budget : error.Budget) :
    core.result.Result error.Budget dense.boundary.BoundaryError → Prop
  | .Ok rest => ClearPrefix assumptions assumptions.val.length ∧
      rest.remaining.val + assumptions.val.length = budget.remaining.val
  | .Err (.Assumption position) => position.val < assumptions.val.length ∧
      ClearPrefix assumptions position.val ∧ assumptions.val.getD position.val false = true ∧
      position.val + 1 ≤ budget.remaining.val
  | .Err (.Refused (.Budget .Work)) => ∃ index : Fin assumptions.val.length,
      ClearPrefix assumptions index.val ∧ index.val = budget.remaining.val
  | .Err _ => False

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every bit is charged before it is tested; the first true bit or exhausted charge wins. -/
theorem unassumed (assumptions : Slice Bool) (budget : error.Budget) :
    ∃ result, dense.boundary.unassumed assumptions budget = ok result ∧
      AssumptionOutcome assumptions budget result := by
  let inv := fun state : error.Budget × Std.Usize =>
    state.2.val ≤ assumptions.val.length ∧ ClearPrefix assumptions state.2.val ∧
      state.1.remaining.val + state.2.val = budget.remaining.val
  unfold dense.boundary.unassumed dense.boundary.unassumed_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun state => assumptions.val.length - state.2.val)
  · rintro ⟨current, position⟩ ⟨bound, prior, account⟩
    dsimp at bound prior account ⊢
    rw [dense.boundary.unassumed_loop.body]
    by_cases inside : position < Slice.len assumptions
    · have active : position.val < assumptions.val.length := inside
      simp only [if_pos inside]
      obtain ⟨spent, spendRun, spendOutcome⟩ := Intuit.spend current
      rw [spendRun]
      simp only [bind_tc_ok]
      cases spent with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          dense.boundary.BoundaryError.Insts.CoreConvertFromRefusal.from,
          bind_tc_ok, spendOutcome.1, Intuit.workRefusal, spec_ok, AssumptionOutcome]
        exact ⟨⟨position.val, active⟩, prior, by dsimp; omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [Intuit.slice_index assumptions position false active]
        simp only [bind_tc_ok]
        by_cases assumed : assumptions.val.getD position.val false = true
        · simp only [assumed, ite_true, spec_ok, AssumptionOutcome]
          exact ⟨active, prior, trivial, by omega⟩
        · have clear : assumptions.val.getD position.val false = false := by
            cases value : assumptions.val.getD position.val false <;> simp_all
          simp only [clear, Bool.false_eq_true, ite_false]
          have lengthBound := Slice.length_ineq assumptions
          obtain ⟨next, nextRun, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          rw [nextRun]
          simp only [bind_tc_ok, spec_ok]
          refine ⟨⟨by scalar_tac, ?_, by dsimp; scalar_tac⟩, by scalar_tac⟩
          intro index before
          by_cases earlier : index < position.val
          · exact prior index earlier
          · have same : index = position.val := by scalar_tac
            exact same ▸ clear
    · simp only [if_neg inside, spec_ok, AssumptionOutcome]
      have finished : position.val = assumptions.val.length := by scalar_tac
      exact ⟨finished ▸ prior, by omega⟩
  · change 0 ≤ assumptions.val.length ∧ ClearPrefix assumptions 0 ∧
      budget.remaining.val + 0 = budget.remaining.val
    exact ⟨Nat.zero_le _, fun _ impossible => by omega, by simp⟩

/-- A complete clear scan leaves the positive RUP baseline empty at every index. -/
theorem clear_baseline (assumptions : Slice Bool)
    (clear : ClearPrefix assumptions assumptions.val.length) :
    Intuit.Rup.baseline assumptions = fun _ => none := by
  funext index
  unfold Intuit.Rup.baseline
  by_cases inside : index < assumptions.val.length
  · rw [clear index inside]
    rfl
  · have absent : assumptions.val[index]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD, absent, Option.getD_none, Bool.false_eq_true, ite_false]

def EncodedOutcome (encoding : cnf.Cnf) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (before : Intuit.Rup.Assignments) (beforeTrail : Slice Std.Usize)
    (limits : error.Limits) (result : core.result.Result Std.Usize dense.boundary.BoundaryError)
    (after : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize) : Prop :=
  Intuit.Rup.Frame none before after encoding.«variables».val ∧
    Intuit.Rup.Frame 0#usize beforeTrail afterTrail encoding.«variables».val ∧
    ∃ admitted,
      intuit_rup_proof_extraction_root encoding proof.steps proof.literals proof.hints limits = ok admitted ∧
      Intuit.Rup.ConstructionOutcome encoding proof.steps proof.literals proof.hints limits admitted ∧
      match admitted with
      | .Err failure => result = .Err (.Proof failure) ∧ after = before ∧ afterTrail = beforeTrail
      | .Ok rp => ∃ remaining,
          remaining.val + rp.admission_work.val = limits.work.val ∧
          ∃ checked,
            intuit_rup_check_extraction_root rp assumptions before beforeTrail
              { limits with work := remaining } = ok (checked, after, afterTrail) ∧
            Intuit.Rup.CheckOutcome rp assumptions before beforeTrail { limits with work := remaining }
              checked after afterTrail ∧
            match checked with
            | .Err failure => result = .Err (.Proof failure)
            | .Ok rr => ∃ used, result = .Ok used ∧
                used.val = rp.admission_work.val + rr.work.val ∧ used.val ≤ limits.work.val

set_option maxHeartbeats 800000 in
/-- Admission and replay consume successive portions of the same encoding-stage allowance. -/
theorem certify_encoded {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {baseLiterals afterLiterals : Slice cnf.Literal} {encoding : cnf.Cnf} {encodingLimits : error.Limits}
    (encoded : Intuit.Cnf.Encoded F ends baseLiterals encoding afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends baseLiterals encodingLimits)
    (valid : Intuit.Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length)
    (proof : dense.boundary.BoundaryProof) (assumptions : Slice Bool)
    (before : Intuit.Rup.Assignments) (beforeTrail : Slice Std.Usize) (limits : error.Limits) :
    ∃ result after afterTrail,
      dense.boundary.certify_encoded encoding proof assumptions before beforeTrail limits =
        ok (result, after, afterTrail) ∧
      EncodedOutcome encoding proof assumptions before beforeTrail limits result after afterTrail := by
  obtain ⟨admitted, admissionRun, admissionOutcome⟩ :=
    Intuit.Rup.construct encoding proof.steps proof.literals proof.hints limits
  unfold dense.boundary.certify_encoded
  change rup.Cnf.rup_proof encoding proof.steps proof.literals proof.hints limits = _ at admissionRun
  rw [admissionRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases admitted with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      dense.boundary.BoundaryError.Insts.CoreConvertFromRupError.from, bind_tc_ok]
    exact ⟨_, _, _, rfl, Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl ..,
      .Err failure, admissionRun, admissionOutcome, rfl, rfl, rfl⟩
  | Ok rp =>
    have built : Intuit.Rup.Constructed encoding proof.steps proof.literals proof.hints limits rp :=
      admissionOutcome
    simp only [rup.RupProof.impl.admission_work, bind_tc_ok]
    obtain ⟨remaining, subtractionRun, subtractionValue⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := limits.work) (y := rp.admission_work) (by have := built.budget; scalar_tac))
    have remainder : remaining.val + rp.admission_work.val = limits.work.val := by
      have := built.budget
      have := subtractionValue.1
      omega
    rw [subtractionRun]
    simp only [bind_tc_ok]
    have retained : Intuit.Cnf.Encoded F ends baseLiterals rp.encoding afterEnds afterLiterals :=
      built.encoding.symm ▸ encoded
    obtain ⟨checked, after, afterTrail, checkRun, checkOutcome⟩ :=
      Intuit.Rup.check_run rp assumptions before beforeTrail { limits with work := remaining }
        (built.admitted.replay_shape retained ready valid nonempty) built.admitted.final_empty (by
          rw [retained.formula, retained.variables]
          omega)
    have assignmentsFrame : Intuit.Rup.Frame none before after encoding.«variables».val := by
      simpa only [built.encoding] using checkOutcome.1
    have trailFrame : Intuit.Rup.Frame 0#usize beforeTrail afterTrail encoding.«variables».val := by
      simpa only [built.encoding] using checkOutcome.2.1
    change rup.RupProof.check rp assumptions before beforeTrail { limits with work := remaining } = _ at checkRun
    rw [checkRun]
    simp only [bind_tc_ok]
    cases checked with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        dense.boundary.BoundaryError.Insts.CoreConvertFromRupError.from, bind_tc_ok]
      exact ⟨_, _, _, rfl, assignmentsFrame, trailFrame, .Ok rp, admissionRun, built,
        remaining, remainder, .Err failure, checkRun, checkOutcome, rfl⟩
    | Ok rr =>
      change ∃ result finalAssignments finalTrail,
        (do
          let i1 ← rup.RupRefutation.impl.work rr
          let i2 ← rp.admission_work + i1
          ok (core.result.Result.Ok i2, after, afterTrail)) =
            ok (result, finalAssignments, finalTrail) ∧ _
      have accepted : Intuit.Rup.Checked rp assumptions { limits with work := remaining } rr after afterTrail :=
        checkOutcome.2.2
      simp only [rup.RupRefutation.impl.work, bind_tc_ok]
      have usedBound : rp.admission_work.val + rr.work.val ≤ limits.work.val := by
        have := accepted.work
        dsimp only at this
        omega
      obtain ⟨used, additionRun, additionValue⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := rp.admission_work) (y := rr.work) (by
          have := limits.work.hBounds
          scalar_tac))
      rw [additionRun]
      simp only [bind_tc_ok]
      exact ⟨_, _, _, rfl, assignmentsFrame, trailFrame, .Ok rp, admissionRun, built,
        remaining, remainder, .Ok rr, checkRun, checkOutcome, used, rfl, additionValue, by
          omega⟩

/-- A successful encoded stage exposes the admitted proof and actual checked refutation. -/
theorem encoded_success {encoding : cnf.Cnf} {proof : dense.boundary.BoundaryProof}
    {assumptions : Slice Bool} {before after : Intuit.Rup.Assignments}
    {beforeTrail afterTrail : Slice Std.Usize} {limits : error.Limits} {used : Std.Usize}
    (outcome : EncodedOutcome encoding proof assumptions before beforeTrail limits (.Ok used) after afterTrail) :
    ∃ rp remaining rr,
      Intuit.Rup.Constructed encoding proof.steps proof.literals proof.hints limits rp ∧
      remaining.val + rp.admission_work.val = limits.work.val ∧
      intuit_rup_proof_extraction_root encoding proof.steps proof.literals proof.hints limits = ok (.Ok rp) ∧
      intuit_rup_check_extraction_root rp assumptions before beforeTrail { limits with work := remaining } =
        ok (.Ok rr, after, afterTrail) ∧
      Intuit.Rup.Checked rp assumptions { limits with work := remaining } rr after afterTrail ∧
      used.val = rp.admission_work.val + rr.work.val ∧ used.val ≤ limits.work.val := by
  obtain ⟨_, _, admitted, admissionRun, admissionOutcome, stage⟩ := outcome
  cases admitted with
  | Err failure => cases stage.1
  | Ok rp =>
    obtain ⟨remaining, remainder, checked, checkRun, checkOutcome, final⟩ := stage
    cases checked with
    | Err failure => cases final
    | Ok rr =>
      obtain ⟨actualUsed, same, work, bounded⟩ := final
      cases core.result.Result.Ok.inj same
      exact ⟨rp, remaining, rr, admissionOutcome, remainder, admissionRun, checkRun,
        checkOutcome.2.2, work, bounded⟩

/-- With a clear row, the checked RUP consequence is unsatisfiability of the actual asserted CNF. -/
theorem encoded_unsatisfiable {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {baseLiterals afterLiterals : Slice cnf.Literal} {encoding : cnf.Cnf} {encodingLimits : error.Limits}
    {proof : dense.boundary.BoundaryProof} {assumptions : Slice Bool}
    {before after : Intuit.Rup.Assignments} {beforeTrail afterTrail : Slice Std.Usize}
    {limits : error.Limits} {used : Std.Usize}
    (encoded : Intuit.Cnf.Encoded F ends baseLiterals encoding afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends baseLiterals encodingLimits)
    (clear : ClearPrefix assumptions assumptions.val.length)
    (outcome : EncodedOutcome encoding proof assumptions before beforeTrail limits (.Ok used) after afterTrail) :
    ¬∃ values, CNF.Satisfies (Intuit.Cnf.asserted F) values := by
  obtain ⟨rp, remaining, rr, built, _, _, _, checked, _, _⟩ := encoded_success outcome
  have retained : Intuit.Cnf.Encoded F ends baseLiterals rp.encoding afterEnds afterLiterals :=
    built.encoding.symm ▸ encoded
  have refuted := Intuit.Rup.checked_refuted retained ready checked
  rw [checked.encoding, built.encoding, checked.assumptions, encoded.clauses ready,
    clear_baseline assumptions clear] at refuted
  intro satisfied
  obtain ⟨values, model⟩ := satisfied
  apply refuted
  refine ⟨values, ?_, model⟩
  intro _ _ impossible
  cases impossible

/-- Independent admission and sufficient accepted replay conditions exclude a proof-stage failure. -/
theorem encoded_sufficient {encoding : cnf.Cnf} {proof : dense.boundary.BoundaryProof}
    {assumptions : Slice Bool} {before after : Intuit.Rup.Assignments}
    {beforeTrail afterTrail : Slice Std.Usize} {limits : error.Limits}
    {result : core.result.Result Std.Usize dense.boundary.BoundaryError}
    (outcome : EncodedOutcome encoding proof assumptions before beforeTrail limits result after afterTrail)
    (admission : Intuit.Rup.AdmissionReady
      (Intuit.Rup.rawProof encoding proof.steps proof.literals proof.hints) limits)
    (replay : ∀ rp,
      Intuit.Rup.Constructed encoding proof.steps proof.literals proof.hints limits rp →
      ∀ remaining : Std.Usize, remaining.val + rp.admission_work.val = limits.work.val →
        Intuit.Rup.ReplayReady rp (Slice.len assumptions) (Slice.len before) (Slice.len beforeTrail)
          { limits with work := remaining } ∧
        Intuit.Rup.checkWork rp assumptions ≤ remaining.val ∧
        Intuit.Rup.AdditionsAccepted rp (Intuit.Rup.baseline assumptions)) :
    ∃ used, result = .Ok used := by
  obtain ⟨_, _, admitted, _, admissionOutcome, stage⟩ := outcome
  cases admitted with
  | Err failure => exact False.elim (admissionOutcome admission)
  | Ok rp =>
    obtain ⟨remaining, residual, checked, _, checkOutcome, final⟩ := stage
    obtain ⟨ready, sufficient, accepted⟩ := replay rp admissionOutcome remaining residual
    obtain ⟨rr, rfl⟩ := Intuit.Rup.check_sufficient checkOutcome ready sufficient accepted
    exact ⟨final.choose, final.choose_spec.1⟩

structure ScratchFrames (self : dense.boundary.BoundaryFormula) (before encoding assignment trail :
    dense.boundary.BoundaryScratch) : Prop where
  encodingState : encoding = { before with ends := encoding.ends, literals := encoding.literals }
  assignmentState : assignment = { before with assignments := assignment.assignments }
  trailState : trail = { before with trail := trail.trail }
  ends : Intuit.Rup.Frame 0#usize before.ends encoding.ends (Intuit.Cnf.asserted self.formula).length
  literals : Intuit.Rup.Frame (.Positive 0#usize) before.literals encoding.literals
    (Intuit.Cnf.asserted self.formula).flatten.length
  assignments : Intuit.Rup.Frame none before.assignments assignment.assignments
    (self.formula.atoms.val + self.formula.nodes.val.length)
  trail : Intuit.Rup.Frame 0#usize before.trail trail.trail
    (self.formula.atoms.val + self.formula.nodes.val.length)

theorem scratch_refl (self : dense.boundary.BoundaryFormula) (scratch : dense.boundary.BoundaryScratch) :
    ScratchFrames self scratch scratch scratch scratch :=
  ⟨rfl, rfl, rfl, Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl ..,
    Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl ..⟩

theorem encoding_frames {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {encoding : cnf.Cnf} {limits : error.Limits}
    (encoded : Intuit.Cnf.Encoded F ends literals encoding afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends literals limits) :
    Intuit.Rup.Frame 0#usize ends afterEnds (Intuit.Cnf.asserted F).length ∧
      Intuit.Rup.Frame (.Positive 0#usize) literals afterLiterals (Intuit.Cnf.asserted F).flatten.length := by
  obtain ⟨cursor, written⟩ := encoded.emitted
  have lengths := written.lengths
  have capacityE : (Intuit.Cnf.asserted F).length ≤ ends.val.length := by
    rw [(Intuit.Cnf.asserted_size F).1]
    exact ready.ends
  have capacityL : (Intuit.Cnf.asserted F).flatten.length ≤ literals.val.length := by
    rw [(Intuit.Cnf.asserted_size F).2]
    exact ready.literals
  have tails := written.tails rfl rfl capacityE capacityL
  exact ⟨⟨lengths.1, tails.1⟩, ⟨lengths.2, tails.2⟩⟩

/-- Each failure retains the successful earlier stages and the exact next typed error. -/
inductive Failure (self : dense.boundary.BoundaryFormula) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits) :
    dense.boundary.BoundaryError → dense.boundary.BoundaryScratch →
      dense.boundary.BoundaryScratch → dense.boundary.BoundaryScratch → Prop
  | length (different : Slice.len assumptions ≠ self.layout.atoms) :
      Failure self proof assumptions scratch limits
        (.AssumptionLength self.layout.atoms (Slice.len assumptions)) scratch scratch scratch
  | assumptions (same : Slice.len assumptions = self.layout.atoms) (failure : dense.boundary.BoundaryError)
      (scanRun : dense.boundary.unassumed assumptions { remaining := limits.work } = ok (.Err failure))
      (scan : AssumptionOutcome assumptions { remaining := limits.work } (.Err failure)) :
      Failure self proof assumptions scratch limits failure scratch scratch scratch
  | encoding (same : Slice.len assumptions = self.layout.atoms) (rest : error.Budget)
      (scanRun : dense.boundary.unassumed assumptions { remaining := limits.work } = ok (.Ok rest))
      (scan : AssumptionOutcome assumptions { remaining := limits.work } (.Ok rest))
      (failure : cnf.EncodingError)
      (encodingRun : intuit_cnf_encode_extraction_root self.formula scratch.ends scratch.literals
        { limits with work := rest.remaining } = ok (.Err failure, scratch.ends, scratch.literals))
      (refused : ¬Intuit.Cnf.Ready self.formula scratch.ends scratch.literals
        { limits with work := rest.remaining }) :
      Failure self proof assumptions scratch limits (.Encoding failure) scratch scratch scratch
  | proof (same : Slice.len assumptions = self.layout.atoms) (rest : error.Budget)
      (scanRun : dense.boundary.unassumed assumptions { remaining := limits.work } = ok (.Ok rest))
      (scan : AssumptionOutcome assumptions { remaining := limits.work } (.Ok rest))
      (encoding : cnf.Cnf) (afterEnds : Slice Std.Usize) (afterLiterals : Slice cnf.Literal)
      (encodingRun : intuit_cnf_encode_extraction_root self.formula scratch.ends scratch.literals
        { limits with work := rest.remaining } = ok (.Ok encoding, afterEnds, afterLiterals))
      (encoded : Intuit.Cnf.Encoded self.formula scratch.ends scratch.literals encoding afterEnds afterLiterals)
      (ready : Intuit.Cnf.Ready self.formula scratch.ends scratch.literals { limits with work := rest.remaining })
      (remaining : Std.Usize) (residual : remaining.val + encoding.work.val = rest.remaining.val)
      (failure : dense.boundary.BoundaryError) (after : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize)
      (proofRun : dense.boundary.certify_encoded encoding proof assumptions scratch.assignments scratch.trail
        { limits with work := remaining } = ok (.Err failure, after, afterTrail))
      (checked : EncodedOutcome encoding proof assumptions scratch.assignments scratch.trail
        { limits with work := remaining } (.Err failure) after afterTrail) :
      Failure self proof assumptions scratch limits failure
        { scratch with ends := afterEnds, literals := afterLiterals }
        { scratch with assignments := after } { scratch with trail := afterTrail }

structure Success (self : dense.boundary.BoundaryFormula) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits)
    (conclusion : dense.boundary.BoundaryConclusion)
    (encodingScratch assignmentScratch trailScratch : dense.boundary.BoundaryScratch) : Prop where
  subject : conclusion.subject = self.subject
  claim : conclusion.claim = self.claim
  records : conclusion.records = self.layout.records
  assumptionsLength : Slice.len assumptions = self.layout.atoms
  assumptionsAtoms : Slice.len assumptions = self.formula.atoms
  clear : ClearPrefix assumptions assumptions.val.length
  trace : ∃ rest encoding remaining used,
    dense.boundary.unassumed assumptions { remaining := limits.work } = ok (.Ok rest) ∧
    AssumptionOutcome assumptions { remaining := limits.work } (.Ok rest) ∧
    intuit_cnf_encode_extraction_root self.formula scratch.ends scratch.literals
      { limits with work := rest.remaining } = ok (.Ok encoding, encodingScratch.ends, encodingScratch.literals) ∧
    Intuit.Cnf.Encoded self.formula scratch.ends scratch.literals encoding encodingScratch.ends encodingScratch.literals ∧
    Intuit.Cnf.Ready self.formula scratch.ends scratch.literals { limits with work := rest.remaining } ∧
    remaining.val + encoding.work.val = rest.remaining.val ∧
    dense.boundary.certify_encoded encoding proof assumptions scratch.assignments scratch.trail
      { limits with work := remaining } = ok (.Ok used, assignmentScratch.assignments, trailScratch.trail) ∧
    EncodedOutcome encoding proof assumptions scratch.assignments scratch.trail
      { limits with work := remaining } (.Ok used) assignmentScratch.assignments trailScratch.trail ∧
    conclusion.work.val = limits.work.val - remaining.val + used.val
  budget : conclusion.work.val ≤ limits.work.val
  unsatisfiable : ¬∃ values, CNF.Satisfies (Intuit.Cnf.asserted self.formula) values

def Outcome (self : dense.boundary.BoundaryFormula) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits)
    (output : core.result.Result dense.boundary.BoundaryConclusion dense.boundary.BoundaryError ×
      dense.boundary.BoundaryScratch × dense.boundary.BoundaryScratch × dense.boundary.BoundaryScratch) : Prop :=
  ScratchFrames self scratch output.2.1 output.2.2.1 output.2.2.2 ∧
    match output.1 with
    | .Err failure => Failure self proof assumptions scratch limits failure output.2.1 output.2.2.1 output.2.2.2
    | .Ok conclusion => Success self proof assumptions scratch limits conclusion output.2.1 output.2.2.1 output.2.2.2

set_option maxHeartbeats 1000000 in
/-- The actual certifier has a normal ordered outcome for arbitrary tables and allowances. -/
theorem certify (self : dense.boundary.BoundaryFormula) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits)
    (valid : Intuit.Formula.Valid self.formula.atoms.val self.formula.nodes)
    (nonempty : 0 < self.formula.nodes.val.length) (atoms : self.formula.atoms = self.layout.atoms) :
    ∃ output, dense.boundary.BoundaryFormula.certify self proof assumptions scratch limits = ok output ∧
      Outcome self proof assumptions scratch limits output := by
  unfold dense.boundary.BoundaryFormula.certify
  by_cases same : Slice.len assumptions = self.layout.atoms
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
    obtain ⟨scan, scanRun, scanOutcome⟩ := unassumed assumptions { remaining := limits.work }
    rw [scanRun]
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    cases scan with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, rfl, scratch_refl self scratch, .assumptions same failure scanRun scanOutcome⟩
    | Ok rest =>
      simp only [bind_tc_ok]
      obtain ⟨⟨encodingResult, afterEnds, afterLiterals⟩, encodingRun, encodingOutcome⟩ :=
        Intuit.Cnf.encode self.formula scratch.ends scratch.literals { limits with work := rest.remaining }
          valid nonempty
      rw [encodingRun]
      simp only [bind_tc_ok]
      cases encodingResult with
      | Err failure =>
        obtain ⟨rfl, rfl, refused⟩ := encodingOutcome
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          dense.boundary.BoundaryError.Insts.CoreConvertFromEncodingError.from, bind_tc_ok]
        exact ⟨_, rfl, scratch_refl self scratch,
          .encoding same rest scanRun scanOutcome failure encodingRun refused⟩
      | Ok encoding =>
        obtain ⟨encoded, ready⟩ := encodingOutcome
        change ∃ output,
          (do
            let encodingWork ← cnf.Cnf.impl.work encoding
            let afterEncoding ← rest.remaining - encodingWork
            let (result, after, afterTrail) ← dense.boundary.certify_encoded encoding proof assumptions
              scratch.assignments scratch.trail { limits with work := afterEncoding }
            let flow ← core.result.Result.Insts.CoreOpsTry.branch result
            match flow with
            | core.ops.control_flow.ControlFlow.Continue used => do
              let previous ← limits.work - afterEncoding
              let total ← previous + used
              ok (core.result.Result.Ok
                ({ subject := self.subject, claim := self.claim, records := self.layout.records,
                   work := total } : dense.boundary.BoundaryConclusion),
                { scratch with ends := afterEnds, literals := afterLiterals },
                { scratch with assignments := after }, { scratch with trail := afterTrail })
            | core.ops.control_flow.ControlFlow.Break residual => do
              let failure ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                dense.boundary.BoundaryConclusion (core.convert.FromSame dense.boundary.BoundaryError) residual
              ok (failure, { scratch with ends := afterEnds, literals := afterLiterals },
                { scratch with assignments := after }, { scratch with trail := afterTrail })) = ok output ∧ _
        simp only [cnf.Cnf.impl.work, bind_tc_ok]
        have encodingBound : encoding.work.val ≤ rest.remaining.val := by
          rw [encoded.work]
          exact ready.work
        obtain ⟨remaining, subtractionRun, subtractionValue⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := rest.remaining) (y := encoding.work) (by scalar_tac))
        have residual : remaining.val + encoding.work.val = rest.remaining.val := by
          have := subtractionValue.1
          omega
        have scanAccount : rest.remaining.val + assumptions.val.length = limits.work.val := scanOutcome.2
        have remainingBound : remaining.val ≤ limits.work.val := by omega
        rw [subtractionRun]
        simp only [bind_tc_ok]
        obtain ⟨result, after, afterTrail, proofRun, proofOutcome⟩ :=
          certify_encoded encoded ready valid nonempty proof assumptions scratch.assignments scratch.trail
            { limits with work := remaining }
        have frames : ScratchFrames self scratch
            { scratch with ends := afterEnds, literals := afterLiterals }
            { scratch with assignments := after } { scratch with trail := afterTrail } := by
          have cnfFrames := encoding_frames encoded ready
          refine ⟨rfl, rfl, rfl, cnfFrames.1, cnfFrames.2, ?_, ?_⟩
          · simpa only [encoded.variables] using proofOutcome.1
          · simpa only [encoded.variables] using proofOutcome.2.1
        rw [proofRun]
        simp only [bind_tc_ok]
        cases result with
        | Err failure =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          exact ⟨_, rfl, frames, .proof same rest scanRun scanOutcome encoding afterEnds afterLiterals
            encodingRun encoded ready remaining residual failure after afterTrail proofRun proofOutcome⟩
        | Ok used =>
          change ∃ output,
            (do
              let previous ← limits.work - remaining
              let total ← previous + used
              ok (core.result.Result.Ok
                ({ subject := self.subject, claim := self.claim, records := self.layout.records,
                   work := total } : dense.boundary.BoundaryConclusion),
                { scratch with ends := afterEnds, literals := afterLiterals },
                { scratch with assignments := after }, { scratch with trail := afterTrail })) = ok output ∧ _
          obtain ⟨previous, previousRun, previousValue⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := limits.work) (y := remaining) (by scalar_tac))
          have previousAccount : previous.val + remaining.val = limits.work.val := by
            have := previousValue.1
            omega
          obtain ⟨rp, replayRemaining, rr, _, _, _, _, _, usedWork, usedBound⟩ := encoded_success proofOutcome
          have totalBound : previous.val + used.val ≤ limits.work.val := by
            dsimp only at usedBound
            omega
          obtain ⟨total, totalRun, totalValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := previous) (y := used) (by
              have := limits.work.hBounds
              scalar_tac))
          rw [previousRun]
          simp only [bind_tc_ok, totalRun]
          refine ⟨_, rfl, frames, rfl, rfl, rfl, same, same.trans atoms.symm, scanOutcome.1, ?_, ?_, ?_⟩
          · exact ⟨rest, encoding, remaining, used, scanRun, scanOutcome, encodingRun, encoded, ready,
              residual, proofRun, proofOutcome, by change total.val = _; omega⟩
          · change total.val ≤ limits.work.val
            omega
          · exact encoded_unsatisfiable encoded ready scanOutcome.1 proofOutcome
  · have different : (Slice.len assumptions != self.layout.atoms) = true := by simpa using same
    simp only [different, ite_true]
    exact ⟨_, rfl, scratch_refl self scratch, .length same⟩

/-- The captured public root preserves the same result and caller-owned scratch frames. -/
theorem root (self : dense.boundary.BoundaryFormula) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits)
    (valid : Intuit.Formula.Valid self.formula.atoms.val self.formula.nodes)
    (nonempty : 0 < self.formula.nodes.val.length) (atoms : self.formula.atoms = self.layout.atoms) :
    ∃ output, intuit_boundary_certify_extraction_root self proof assumptions scratch limits = ok output ∧
      Outcome self proof assumptions scratch limits output := by
  obtain ⟨⟨result, encoding, assignment, trail⟩, run, outcome⟩ :=
    certify self proof assumptions scratch limits valid nonempty atoms
  refine ⟨(result, encoding, assignment, trail), ?_, outcome⟩
  rw [intuit_boundary_certify_extraction_root, run]
  simp only [bind_tc_ok]
  obtain ⟨encodingState, assignmentState, trailState, _, _, _, _⟩ := outcome.1
  change ok (result, { scratch with ends := encoding.ends, literals := encoding.literals },
    { scratch with assignments := assignment.assignments }, { scratch with trail := trail.trail }) = _
  rw [←encodingState, ←assignmentState, ←trailState]

/-- An actual successful return supplies identity, total-work bounds, frames and CNF unsatisfiability. -/
theorem returned (self : dense.boundary.BoundaryFormula) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits)
    (valid : Intuit.Formula.Valid self.formula.atoms.val self.formula.nodes)
    (nonempty : 0 < self.formula.nodes.val.length) (atoms : self.formula.atoms = self.layout.atoms)
    (conclusion : dense.boundary.BoundaryConclusion) (encoding assignment trail : dense.boundary.BoundaryScratch)
    (run : intuit_boundary_certify_extraction_root self proof assumptions scratch limits =
      ok (.Ok conclusion, encoding, assignment, trail)) :
    ScratchFrames self scratch encoding assignment trail ∧
      Success self proof assumptions scratch limits conclusion encoding assignment trail := by
  obtain ⟨output, actual, outcome⟩ := root self proof assumptions scratch limits valid nonempty atoms
  rw [run] at actual
  cases Result.ok.inj actual
  exact outcome

/-- Successful work is exactly the bit scan, CNF encoding, admission and actual replay work. -/
theorem successful_work {self : dense.boundary.BoundaryFormula} {proof : dense.boundary.BoundaryProof}
    {assumptions : Slice Bool} {scratch : dense.boundary.BoundaryScratch} {limits : error.Limits}
    {conclusion : dense.boundary.BoundaryConclusion} {encoding assignment trail : dense.boundary.BoundaryScratch}
    (success : Success self proof assumptions scratch limits conclusion encoding assignment trail) :
    ∃ (rp : rup.RupProof) (rr : rup.RupRefutation),
      rp.steps = proof.steps ∧ rp.literals = proof.literals ∧ rp.hints = proof.hints ∧
      rr.encoding = rp.encoding ∧ rr.assumptions = assumptions ∧
      conclusion.work.val = assumptions.val.length + Intuit.Cnf.work self.formula.nodes.val +
        rp.admission_work.val + rr.work.val := by
  obtain ⟨_, _, _, _, _, _, trace, _, _⟩ := success
  obtain ⟨rest, encodedTable, remaining, used, _, scan, _, encoded, _, residual, _, checked, work⟩ := trace
  obtain ⟨rp, replayRemaining, rr, built, _, _, _, replayed, usedWork, _⟩ := encoded_success checked
  refine ⟨rp, rr, built.steps, built.literals, built.hints, replayed.encoding, replayed.assumptions, ?_⟩
  have account : rest.remaining.val + assumptions.val.length = limits.work.val := scan.2
  have encodedWork := encoded.work
  omega

/-- Successful component returns at the residual allowances yield an actual receipt. -/
theorem accepts_of_stages (self : dense.boundary.BoundaryFormula) (proof : dense.boundary.BoundaryProof)
    (assumptions : Slice Bool) (scratch : dense.boundary.BoundaryScratch) (limits : error.Limits)
    (valid : Intuit.Formula.Valid self.formula.atoms.val self.formula.nodes)
    (nonempty : 0 < self.formula.nodes.val.length) (atoms : self.formula.atoms = self.layout.atoms)
    (same : Slice.len assumptions = self.layout.atoms)
    (rest : error.Budget)
    (scanRun : dense.boundary.unassumed assumptions { remaining := limits.work } = ok (.Ok rest))
    (encoding : cnf.Cnf) (afterEnds : Slice Std.Usize) (afterLiterals : Slice cnf.Literal)
    (encodingRun : intuit_cnf_encode_extraction_root self.formula scratch.ends scratch.literals
      { limits with work := rest.remaining } = ok (.Ok encoding, afterEnds, afterLiterals))
    (remaining : Std.Usize) (residual : remaining.val + encoding.work.val = rest.remaining.val)
    (used : Std.Usize) (after : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize)
    (proofRun : dense.boundary.certify_encoded encoding proof assumptions scratch.assignments scratch.trail
      { limits with work := remaining } = ok (.Ok used, after, afterTrail)) :
    ∃ conclusion encodingScratch assignmentScratch trailScratch,
      intuit_boundary_certify_extraction_root self proof assumptions scratch limits =
        ok (.Ok conclusion, encodingScratch, assignmentScratch, trailScratch) ∧
      ScratchFrames self scratch encodingScratch assignmentScratch trailScratch ∧
      Success self proof assumptions scratch limits conclusion encodingScratch assignmentScratch trailScratch := by
  obtain ⟨⟨result, encodingScratch, assignmentScratch, trailScratch⟩, run, frames, outcome⟩ :=
    root self proof assumptions scratch limits valid nonempty atoms
  cases result with
  | Ok conclusion => exact ⟨conclusion, encodingScratch, assignmentScratch, trailScratch, run, frames, outcome⟩
  | Err failure =>
    cases outcome with
    | length different => exact False.elim (different same)
    | assumptions _ _ failed _ => rw [scanRun] at failed; cases failed
    | encoding _ actualRest actualScan _ _ failed _ =>
      rw [scanRun] at actualScan
      cases core.result.Result.Ok.inj (Result.ok.inj actualScan)
      rw [encodingRun] at failed
      cases failed
    | proof _ actualRest actualScan _ actualEncoding actualEnds actualLiterals actualRun _ _
        actualRemaining actualResidual _ actualAfter actualTrail failed _ =>
      rw [scanRun] at actualScan
      cases core.result.Result.Ok.inj (Result.ok.inj actualScan)
      rw [encodingRun] at actualRun
      cases Result.ok.inj actualRun
      have remainingEq : actualRemaining = remaining := by
        apply UScalar.eq_of_val_eq
        omega
      cases remainingEq
      rw [proofRun] at failed
      cases failed

end Minerva.Verification.Intuit.BoundaryFormula.Certify

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.ClearPrefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.ClearPrefix

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.AssumptionOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.AssumptionOutcome

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.unassumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.unassumed

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.clear_baseline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.clear_baseline

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.EncodedOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.EncodedOutcome

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.certify_encoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.certify_encoded

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.encoded_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.encoded_success

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.encoded_unsatisfiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.encoded_unsatisfiable

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.encoded_sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.encoded_sufficient

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.ScratchFrames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.ScratchFrames

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.scratch_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.scratch_refl

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.encoding_frames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.encoding_frames

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.Failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.Failure

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.Success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.Success

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.Outcome

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.certify

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.root

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.returned

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.successful_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.successful_work

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Certify.accepts_of_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Certify.accepts_of_stages
