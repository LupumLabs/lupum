import Intuit.Frontier.Cover
import Intuit.Frontier.RuntimeRup

/-! Transfer an actual contextual refutation along checked positive inclusion. -/

namespace Intuit.Frontier.Cover

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

variable {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}

theorem returned_refuted (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits}
    {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
    {encoding : cnf.Cnf} {encodingLimits : error.Limits}
    {steps : Slice rup.RupStep} {literals : Slice cnf.Literal} {hints : Slice Std.Usize}
    {admissionLimits : error.Limits} {proof : rup.RupProof}
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (admitted : intuit_rup_proof_extraction_root encoding steps literals hints admissionLimits = ok (.Ok proof))
    (representative source : Encoding.World P) (covers : Covers P representative source)
    (assumptions : Slice Bool) (sourceCells : Rup.SourceAssumptions P representative assumptions)
    (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (refutation : rup.RupRefutation) (afterStorage : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize)
    (checked : intuit_rup_check_extraction_root proof assumptions storage trail limits =
      ok (.Ok refutation, afterStorage, afterTrail)) :
    CNF.Unsatisfiable (Encoding.pendingCNF subject source) :=
  refuted subject covers (Rup.returned_pending_refuted subject formed encoded admitted representative
    assumptions sourceCells storage trail limits refutation afterStorage afterTrail checked)

end Intuit.Frontier.Cover

/-- info: 'Intuit.Frontier.Cover.returned_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cover.returned_refuted
