import Intuit.Rup.AdmissionStep

/-! Generated admission establishes complete syntax and succeeds at its exact structural cost. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result ControlFlow WP intuit

abbrev admissionLoop (proof : rup.RupProof) (budget : error.Budget) :=
  rup.admit.proof_loop proof.encoding.formula.atoms proof.encoding.formula.nodes
    proof.encoding.ends proof.encoding.literals proof.encoding.«variables» proof.encoding.work
    proof.steps proof.literals proof.hints budget 0#usize 0#usize 0#usize

theorem admission_loop (proof : rup.RupProof) (budget : error.Budget)
    (nonempty : 0 < proof.steps.val.length)
    (representable : proof.encoding.ends.val.length + proof.steps.val.length ≤ Std.Usize.max) :
    ∃ result, admissionLoop proof budget = ok result ∧
      AdmissionScanOutcome (Syntax proof) budget.remaining.val (admissionWork proof) result := by
  unfold admissionLoop rup.admit.proof_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := AdmissionPrefix proof budget.remaining.val)
    (measure := fun state => proof.steps.val.length - state.2.1.val)
  · rintro ⟨current, position, literalCursor, hintCursor⟩ admitted
    dsimp only [Prod.fst, Prod.snd]
    apply spec_mono (admission_body proof budget.remaining.val current position literalCursor hintCursor nonempty representable admitted)
    intro result post
    cases result <;> exact post
  · exact ⟨Nat.zero_le _, rfl, rfl, Nat.zero_le _, Nat.zero_le _, by simp, fun _ bound => by cases bound⟩

def AdmissionReady (proof : rup.RupProof) (limits : error.Limits) : Prop :=
  Dimensions proof.encoding (Slice.len proof.steps) (Slice.len proof.literals) (Slice.len proof.hints) limits ∧
    Syntax proof ∧ admissionWork proof ≤ limits.work.val

def AdmissionOutcome (proof : rup.RupProof) (limits : error.Limits) :
    core.result.Result error.Budget rup.RupError → Prop
  | .Err (.Rejected _) => ¬Syntax proof
  | .Err (.Refused _) =>
      ¬Dimensions proof.encoding (Slice.len proof.steps) (Slice.len proof.literals) (Slice.len proof.hints) limits ∨
        limits.work.val < admissionWork proof
  | .Err (.Storage ..) => False
  | .Ok budget =>
      Dimensions proof.encoding (Slice.len proof.steps) (Slice.len proof.literals) (Slice.len proof.hints) limits ∧
        Syntax proof ∧ budget.remaining.val + admissionWork proof = limits.work.val

theorem admission_run (proof : rup.RupProof) (limits : error.Limits) :
    ∃ result, rup.admit.proof proof.encoding proof.steps proof.literals proof.hints limits = ok result ∧
      AdmissionOutcome proof limits result := by
  obtain ⟨result, checked, dimension⟩ := dimensions_run proof.encoding
    (Slice.len proof.steps) (Slice.len proof.literals) (Slice.len proof.hints) limits
  rw [rup.admit.proof, checked]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      rup.RupError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    exact ⟨_, rfl, Or.inl dimension⟩
  | Ok value =>
    cases value
    simp only [core.slice.Slice.is_empty, bind_tc_ok]
    by_cases empty : proof.steps.val.length = 0
    · simp only [empty, core.convert.IntoFrom.into,
        rup.RupError.Insts.CoreConvertFromRupRejection.from, bind_tc_ok]
      exact ⟨_, rfl, fun valid => by have := valid.nonempty; omega⟩
    · have nonempty : 0 < proof.steps.val.length := Nat.pos_of_ne_zero empty
      have representable : proof.encoding.ends.val.length + proof.steps.val.length ≤ Std.Usize.max := by
        have clauseBound := dimension.clauses
        scalar_tac
      obtain ⟨result, checked, outcome⟩ := admission_loop proof { remaining := limits.work } nonempty representable
      dsimp only [admissionLoop] at checked
      simp only [Slice.length, empty, decide_false, Bool.false_eq_true, ite_false]
      rw [checked]
      refine ⟨result, rfl, ?_⟩
      cases result with
      | Err error =>
        cases error with
        | Rejected _ => exact outcome
        | Refused _ => exact Or.inr outcome.2
        | Storage _ _ _ => exact outcome
      | Ok budget => exact ⟨dimension, outcome.2, outcome.1⟩

theorem admission_accepts {proof : rup.RupProof} {limits : error.Limits}
    {result : core.result.Result error.Budget rup.RupError}
    (outcome : AdmissionOutcome proof limits result) :
    (∃ budget, result = .Ok budget) ↔ AdmissionReady proof limits := by
  cases result with
  | Err error =>
    constructor
    · rintro ⟨_, impossible⟩; cases impossible
    · intro ready
      cases error with
      | Rejected _ => exact False.elim (outcome ready.2.1)
      | Refused _ => exact False.elim (outcome.elim (fun invalid => invalid ready.1) (fun short => by have := ready.2.2; omega))
      | Storage _ _ _ => exact False.elim outcome
  | Ok budget =>
    constructor
    · intro _
      exact ⟨outcome.1, outcome.2.1, by have := outcome.2.2; omega⟩
    · intro _; exact ⟨budget, rfl⟩

end Intuit.Rup

/-- info: 'Intuit.Rup.admission_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.admission_loop

/-- info: 'Intuit.Rup.admission_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.admission_run

/-- info: 'Intuit.Rup.admission_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.admission_accepts
