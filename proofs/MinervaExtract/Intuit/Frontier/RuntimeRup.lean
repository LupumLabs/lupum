import Intuit.Frontier.Rup
import Intuit.Rup.Public

/-! A returned runtime refutation discharges only its exact source's pending obligation. -/

namespace Intuit.Frontier.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

structure SourceAssumptions (P : presentation.Presentation) (source : Encoding.World P)
    (assumptions : Slice Bool) : Prop where
  length : assumptions.val.length = P.atoms.val
  cells : ∀ atom : Encoding.Atom P, assumptions.val.getD atom.val false = Encoding.known P source atom

theorem SourceAssumptions.baseline_eq {P : presentation.Presentation} {source : Encoding.World P}
    {assumptions : Slice Bool} (bound : SourceAssumptions P source assumptions) :
    Intuit.Rup.baseline assumptions = baseline P source := by
  funext index
  by_cases inside : index < P.atoms.val
  · simp only [Intuit.Rup.baseline, baseline, dif_pos inside, bound.cells ⟨index, inside⟩]
  · have beyond : assumptions.val.length ≤ index := by rw [bound.length]; omega
    simp only [Intuit.Rup.baseline, List.getD, List.getElem?_eq_none beyond, Option.getD_none,
      Bool.false_eq_true, ite_false, baseline, dif_neg inside]

variable {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}

theorem bound_pending_refuted (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {ends afterEnds : Slice Std.Usize} {literals afterLiterals : Slice cnf.Literal}
    {encoding : cnf.Cnf} {limits : error.Limits} {refutation : rup.RupRefutation}
    (encoded : Intuit.Cnf.Encoded F ends literals encoding afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends literals limits) (source : Encoding.World P)
    (retained : refutation.encoding = encoding)
    (assumptions : SourceAssumptions P source refutation.assumptions)
    (refuted : ¬∃ values, CNF.Rup.Compatible (Intuit.Rup.baseline refutation.assumptions) values ∧
      CNF.Satisfies (Intuit.Cnf.clauses refutation.encoding) values) :
    CNF.Unsatisfiable (Encoding.pendingCNF subject source) := by
  rw [retained, assumptions.baseline_eq] at refuted
  apply (Encoding.pending_unsat_iff subject source).mpr
  intro values compatible
  apply Bool.eq_false_iff.mpr
  intro positive
  obtain ⟨outputs, satisfied⟩ := (Cnf.pending_extension_iff subject encoded ready source values).mpr ⟨positive, compatible⟩
  exact refuted ⟨Intuit.Cnf.assignment values outputs,
    (baseline_compatible P source values outputs).mpr compatible, ((CNF.satisfies_append _ _ _).mp satisfied).1⟩

theorem returned_pending_refuted (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {atoms : Std.Usize} {nodes : Slice formula.Node} {formulaLimits : error.Limits}
    {ends afterEnds : Slice Std.Usize} {baseLiterals afterLiterals : Slice cnf.Literal}
    {encoding : cnf.Cnf} {encodingLimits : error.Limits}
    {steps : Slice rup.RupStep} {literals : Slice cnf.Literal} {hints : Slice Std.Usize}
    {admissionLimits : error.Limits} {proof : rup.RupProof}
    (formed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (encoded : intuit_cnf_encode_extraction_root F ends baseLiterals encodingLimits =
      ok (.Ok encoding, afterEnds, afterLiterals))
    (admitted : intuit_rup_proof_extraction_root encoding steps literals hints admissionLimits = ok (.Ok proof))
    (source : Encoding.World P) (assumptions : Slice Bool)
    (sourceCells : SourceAssumptions P source assumptions)
    (storage : Intuit.Rup.Assignments) (trail : Slice Std.Usize) (limits : error.Limits)
    (refutation : rup.RupRefutation) (afterStorage : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize)
    (checked : intuit_rup_check_extraction_root proof assumptions storage trail limits =
      ok (.Ok refutation, afterStorage, afterTrail)) :
    CNF.Unsatisfiable (Encoding.pendingCNF subject source) := by
  obtain ⟨retained, sameAssumptions, _, _, _, _, refuted⟩ :=
    Intuit.Rup.public_refutation formed encoded admitted assumptions storage trail limits refutation afterStorage afterTrail checked
  have valid : Intuit.Formula.Valid F.atoms.val F.nodes := by
    rw [subject.vocabulary]
    exact subject.nodes
  obtain ⟨written, ready⟩ := Intuit.Cnf.returned F ends baseLiterals encodingLimits valid
    (Nat.pos_of_ne_zero subject.nonempty) encoding afterEnds afterLiterals encoded
  exact bound_pending_refuted subject written ready source retained (sameAssumptions.symm ▸ sourceCells) refuted

end Intuit.Frontier.Rup

/-- info: 'Intuit.Frontier.Rup.SourceAssumptions.baseline_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Rup.SourceAssumptions.baseline_eq

/-- info: 'Intuit.Frontier.Rup.bound_pending_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Rup.bound_pending_refuted

/-- info: 'Intuit.Frontier.Rup.returned_pending_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Rup.returned_pending_refuted
