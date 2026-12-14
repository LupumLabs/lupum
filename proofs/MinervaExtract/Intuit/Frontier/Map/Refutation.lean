import Intuit.Frontier.Map.Public
import Intuit.Frontier.RuntimeCover

/-! Compose actual map admission and actual contextual replay before transferring a refutation. -/

namespace Intuit.Frontier.Map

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
    (proofAdmitted : intuit_rup_proof_extraction_root encoding steps literals hints admissionLimits = ok (.Ok proof))
    {mapping : Table} {mapLimits : error.Limits} {cover : frontier.cover.FrontierCover}
    (valid : Presentation.Valid P)
    (coverReturned : intuit_cover_extraction_root P world mapping mapLimits = ok (.Ok cover))
    (representative : Std.Usize) (inside : representative.val < P.reachability.frame.worlds.val)
    (source : Encoding.World P) (selected : mapping.val.getD source.val none = some representative)
    (assumptions : Slice Bool) (sourceCells : Rup.SourceAssumptions P ⟨representative.val, inside⟩ assumptions)
    (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (refutation : rup.RupRefutation) (afterStorage : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize)
    (checked : intuit_rup_check_extraction_root proof assumptions storage trail limits =
      ok (.Ok refutation, afterStorage, afterTrail)) :
    CNF.Unsatisfiable (Encoding.pendingCNF subject source) := by
  obtain ⟨_, _, _, ⟨_, admitted, _⟩, _⟩ := public_returned valid coverReturned
  have entry := admitted.2 source
  simp only [Entry, selected] at entry
  exact Cover.returned_refuted subject formed encoded proofAdmitted ⟨representative.val, inside⟩ source
    entry.choose_spec.2.2.2 assumptions sourceCells storage trail limits refutation afterStorage afterTrail checked

end Intuit.Frontier.Map

/-- info: 'Intuit.Frontier.Map.returned_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.returned_refuted
