import Intuit.Rup.Admission

/-! The actual public constructor retains its inputs and establishes the replay syntax. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result WP intuit

def rawProof (encoding : cnf.Cnf) (steps : Slice rup.RupStep)
    (literals : Slice cnf.Literal) (hints : Slice Std.Usize) : rup.RupProof :=
  { encoding, steps, literals, hints, admission_work := 0#usize }

structure Constructed (source : cnf.Cnf) (sourceSteps : Slice rup.RupStep)
    (sourceLiterals : Slice cnf.Literal) (sourceHints : Slice Std.Usize)
    (limits : error.Limits) (proof : rup.RupProof) : Prop where
  encoding : proof.encoding = source
  steps : proof.steps = sourceSteps
  literals : proof.literals = sourceLiterals
  hints : proof.hints = sourceHints
  admitted : Syntax proof
  dimensions : Dimensions source (Slice.len sourceSteps) (Slice.len sourceLiterals) (Slice.len sourceHints) limits
  work : proof.admission_work.val = sourceSteps.val.length + sourceLiterals.val.length + sourceHints.val.length
  budget : proof.admission_work.val ≤ limits.work.val

def ConstructionOutcome (encoding : cnf.Cnf) (steps : Slice rup.RupStep)
    (literals : Slice cnf.Literal) (hints : Slice Std.Usize) (limits : error.Limits) :
    core.result.Result rup.RupProof rup.RupError → Prop
  | .Err _ => ¬AdmissionReady (rawProof encoding steps literals hints) limits
  | .Ok proof => Constructed encoding steps literals hints limits proof

theorem construct (encoding : cnf.Cnf) (steps : Slice rup.RupStep)
    (literals : Slice cnf.Literal) (hints : Slice Std.Usize) (limits : error.Limits) :
    ∃ result, intuit_rup_proof_extraction_root encoding steps literals hints limits = ok result ∧
      ConstructionOutcome encoding steps literals hints limits result := by
  obtain ⟨result, admitted, outcome⟩ := admission_run (rawProof encoding steps literals hints) limits
  rw [intuit_rup_proof_extraction_root, rup.Cnf.rup_proof]
  change rup.admit.proof encoding steps literals hints limits = _ at admitted
  rw [admitted]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    intro ready
    obtain ⟨_, impossible⟩ := (admission_accepts outcome).mpr ready
    cases impossible
  | Ok rest =>
    simp only [bind_tc_ok]
    have exactCost : rest.remaining.val + (steps.val.length + literals.val.length + hints.val.length) = limits.work.val := outcome.2.2
    obtain ⟨used, subtracted, usedSpec⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := limits.work) (y := rest.remaining) (by scalar_tac))
    rw [subtracted]
    simp only [bind_tc_ok]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, outcome.1, ?_, ?_⟩
    · exact outcome.2.1.with_work used
    · change used.val = steps.val.length + literals.val.length + hints.val.length
      have cost : used.val = limits.work.val - rest.remaining.val := usedSpec.1
      omega
    · change used.val ≤ limits.work.val
      have cost : used.val = limits.work.val - rest.remaining.val := usedSpec.1
      omega

theorem constructed (encoding : cnf.Cnf) (steps : Slice rup.RupStep)
    (literals : Slice cnf.Literal) (hints : Slice Std.Usize) (limits : error.Limits)
    (proof : rup.RupProof)
    (run : intuit_rup_proof_extraction_root encoding steps literals hints limits = ok (.Ok proof)) :
    Constructed encoding steps literals hints limits proof := by
  obtain ⟨result, actual, outcome⟩ := construct encoding steps literals hints limits
  rw [run] at actual
  cases Result.ok.inj actual
  exact outcome

theorem construct_accept_iff (encoding : cnf.Cnf) (steps : Slice rup.RupStep)
    (literals : Slice cnf.Literal) (hints : Slice Std.Usize) (limits : error.Limits) :
    (∃ proof, intuit_rup_proof_extraction_root encoding steps literals hints limits = ok (.Ok proof)) ↔
      AdmissionReady (rawProof encoding steps literals hints) limits := by
  obtain ⟨result, actual, outcome⟩ := construct encoding steps literals hints limits
  rw [actual]
  cases result with
  | Err error =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro ready; exact False.elim (outcome ready)
  | Ok proof =>
    constructor
    · intro _
      refine ⟨outcome.dimensions, ?_, ?_⟩
      · cases proof with
        | mk retained retainedSteps retainedLiterals retainedHints used =>
          obtain ⟨rfl, rfl, rfl, rfl, admitted, _⟩ := outcome
          exact admitted.with_work 0#usize
      · have cost := outcome.work
        have budget := outcome.budget
        change steps.val.length + literals.val.length + hints.val.length ≤ limits.work.val
        omega
    · intro _; exact ⟨proof, rfl⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.construct

/-- info: 'Intuit.Rup.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.constructed

/-- info: 'Intuit.Rup.construct_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.construct_accept_iff
