import Intuit.Frontier.Encoding
import Intuit.Cnf.Shape

/-! The generated encoder supplies the exact shared base for frontier obligations. -/

namespace Intuit.Frontier.Cnf

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

variable {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}

theorem encoded_base (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {ends afterEnds : Slice Std.Usize} {literals afterLiterals : Slice cnf.Literal}
    {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Intuit.Cnf.Encoded F ends literals table afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends literals limits) :
    Intuit.Cnf.clauses table = CNF.rename Intuit.Cnf.number (Encoding.base subject) := by
  rw [encoded.clauses ready]
  rcases F with ⟨atoms, nodes⟩
  have vocabulary : atoms = P.atoms := subject.vocabulary
  cases vocabulary
  exact (Intuit.Cnf.numbered_asserted _ subject.nodes (by have := subject.nonempty; omega)).symm

theorem pending_extension_iff (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {ends afterEnds : Slice Std.Usize} {literals afterLiterals : Slice cnf.Literal}
    {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Intuit.Cnf.Encoded F ends literals table afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends literals limits) (source : Encoding.World P)
    (values : Encoding.Atom P → Bool) :
    (∃ outputs : Fin F.nodes.val.length → Bool,
      CNF.Satisfies (Intuit.Cnf.clauses table ++
        CNF.rename Intuit.Cnf.number (Encoding.assumptions P source F.nodes.val.length))
        (Intuit.Cnf.assignment values outputs)) ↔
      (Evaluation.rootFormula subject).classicalValue values = true ∧ Encoding.Extends P source values := by
  simp only [encoded_base subject encoded ready, ←Intuit.Cnf.rename_append,
    CNF.satisfies_rename, Intuit.Cnf.assignment_number]
  simpa only [Encoding.pendingCNF, and_comm] using Encoding.pending_extension_iff subject source values

end Intuit.Frontier.Cnf

/-- info: 'Intuit.Frontier.Cnf.encoded_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cnf.encoded_base

/-- info: 'Intuit.Frontier.Cnf.pending_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Cnf.pending_extension_iff
