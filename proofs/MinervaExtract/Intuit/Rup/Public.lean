import Intuit.Rup.Construction
import Intuit.Rup.Check

/-! Safe constructor returns discharge every public replay premise. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

variable {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits} {F : formula.Formula}
  {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
  {encodingLimits : error.Limits} {encoding : cnf.Cnf}
  {steps : Slice rup.RupStep} {literals : Slice cnf.Literal} {hints : Slice Std.Usize}
  {admissionLimits : error.Limits} {proof : rup.RupProof}

theorem constructed_check_run
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (admitted : intuit_rup_proof_extraction_root encoding steps literals hints admissionLimits = ok (.Ok proof))
    (assumptions : Slice Bool) (storage : Assignments) (trail : Slice Std.Usize) (limits : error.Limits) :
    ∃ result afterStorage afterTrail,
      intuit_rup_check_extraction_root proof assumptions storage trail limits = ok (result, afterStorage, afterTrail) ∧
      CheckOutcome proof assumptions storage trail limits result afterStorage afterTrail := by
  obtain ⟨rfl, formulaReady⟩ := (Formula.new_eq_ok_iff atoms nodes formulaLimits F).mp formed
  have valid := formulaReady.2.2.2.1
  have nonempty : 0 < nodes.val.length := Nat.pos_of_ne_zero formulaReady.2.2.1
  obtain ⟨written, ready⟩ := Cnf.returned _ ends baseLiterals encodingLimits valid nonempty
    encoding afterEnds afterLiterals encoded
  have built := constructed encoding steps literals hints admissionLimits proof admitted
  have retained : Cnf.Encoded _ ends baseLiterals proof.encoding afterEnds afterLiterals := built.encoding.symm ▸ written
  apply check_run proof assumptions storage trail limits (built.admitted.replay_shape retained ready valid nonempty)
    built.admitted.final_empty
  rw [retained.formula, retained.variables]
  omega

theorem constructed_check_accepts
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (admitted : intuit_rup_proof_extraction_root encoding steps literals hints admissionLimits = ok (.Ok proof))
    (assumptions : Slice Bool) (storage : Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (ready : ReplayReady proof (Slice.len assumptions) (Slice.len storage) (Slice.len trail) limits)
    (sufficient : checkWork proof assumptions ≤ limits.work.val)
    (accepted : AdditionsAccepted proof (baseline assumptions)) :
    ∃ refutation afterStorage afterTrail,
      intuit_rup_check_extraction_root proof assumptions storage trail limits = ok (.Ok refutation, afterStorage, afterTrail) ∧
      CheckOutcome proof assumptions storage trail limits (.Ok refutation) afterStorage afterTrail := by
  obtain ⟨result, afterStorage, afterTrail, run, outcome⟩ :=
    constructed_check_run formed encoded admitted assumptions storage trail limits
  obtain ⟨refutation, rfl⟩ := check_sufficient outcome ready sufficient accepted
  exact ⟨refutation, afterStorage, afterTrail, run, outcome⟩

theorem public_refutation
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (admitted : intuit_rup_proof_extraction_root encoding steps literals hints admissionLimits = ok (.Ok proof))
    (assumptions : Slice Bool) (storage : Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (refutation : rup.RupRefutation) (afterStorage : Assignments) (afterTrail : Slice Std.Usize)
    (checked : intuit_rup_check_extraction_root proof assumptions storage trail limits =
      ok (.Ok refutation, afterStorage, afterTrail)) :
    refutation.encoding = encoding ∧ refutation.assumptions = assumptions ∧ refutation.work.val ≤ limits.work.val ∧
      Trail proof.encoding.«variables».val (baseline assumptions) 0 afterStorage afterTrail ∧
      Frame none storage afterStorage proof.encoding.«variables».val ∧
      Frame 0#usize trail afterTrail proof.encoding.«variables».val ∧
      ¬∃ values, CNF.Rup.Compatible (baseline refutation.assumptions) values ∧
        CNF.Satisfies (Cnf.clauses refutation.encoding) values := by
  obtain ⟨result, finalStorage, finalTrail, actual, outcome⟩ :=
    constructed_check_run formed encoded admitted assumptions storage trail limits
  rw [checked] at actual
  cases Result.ok.inj actual
  have accepted : Checked proof assumptions limits refutation afterStorage afterTrail := outcome.2.2
  have built := constructed encoding steps literals hints admissionLimits proof admitted
  refine ⟨accepted.encoding.trans built.encoding, accepted.assumptions, accepted.work,
    accepted.restored, outcome.1, outcome.2.1, ?_⟩
  obtain ⟨rfl, formulaReady⟩ := (Formula.new_eq_ok_iff atoms nodes formulaLimits F).mp formed
  obtain ⟨written, ready⟩ := Cnf.returned _ ends baseLiterals encodingLimits formulaReady.2.2.2.1
    (Nat.pos_of_ne_zero formulaReady.2.2.1) encoding afterEnds afterLiterals encoded
  exact checked_refuted (built.encoding.symm ▸ written) ready accepted

end Intuit.Rup

/-- info: 'Intuit.Rup.constructed_check_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.constructed_check_run

/-- info: 'Intuit.Rup.constructed_check_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.constructed_check_accepts

/-- info: 'Intuit.Rup.public_refutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.public_refutation
