import Intuit.Frontier.Cnf
import MinervaOrder.IntuitionisticRUP

/-! Per-source RUP refutations compose with the exact generated frontier encoding. -/

namespace Intuit.Frontier.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

abbrev Evidence := List CNF.Rup.Addition

def baseline (P : presentation.Presentation) (source : Encoding.World P) : CNF.Rup.Partial :=
  fun index => if inside : index < P.atoms.val then
    if Encoding.known P source ⟨index, inside⟩ then some true else none
  else none

theorem baseline_compatible (P : presentation.Presentation) (source : Encoding.World P)
    (values : Encoding.Atom P → Bool) {count : ℕ} (outputs : Fin count → Bool) :
    CNF.Rup.Compatible (baseline P source) (Intuit.Cnf.assignment values outputs) ↔
      Encoding.Extends P source values := by
  constructor
  · intro agrees atom known
    have truth := agrees atom.val true (by simp [baseline, atom.isLt, known])
    simpa [Intuit.Cnf.assignment, atom.isLt] using truth
  · intro compatible index value stored
    unfold baseline at stored
    split at stored
    · rename_i inside
      split at stored
      · rename_i known
        cases Option.some.inj stored
        simp [Intuit.Cnf.assignment, inside, compatible _ known]
      · contradiction
    · contradiction

variable {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}

theorem pending_refuted (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {ends afterEnds : Slice Std.Usize} {literals afterLiterals : Slice cnf.Literal}
    {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Intuit.Cnf.Encoded F ends literals table afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends literals limits) (source : Encoding.World P) (evidence : Evidence)
    (accepted : CNF.Rup.check (Intuit.Cnf.clauses table) (baseline P source) evidence = true) :
    CNF.Unsatisfiable (Encoding.pendingCNF subject source) := by
  apply (Encoding.pending_unsat_iff subject source).mpr
  intro values compatible
  apply Bool.eq_false_iff.mpr
  intro positive
  obtain ⟨outputs, satisfied⟩ := (Cnf.pending_extension_iff subject encoded ready source values).mpr ⟨positive, compatible⟩
  have baseModels := (CNF.satisfies_append _ _ _).mp satisfied
  exact CNF.Rup.check_no_model _ _ _ accepted
    ⟨Intuit.Cnf.assignment values outputs, baseModels.1, (baseline_compatible P source values outputs).mpr compatible⟩

theorem negation (valid : Presentation.Valid P)
    (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {ends afterEnds : Slice Std.Usize} {literals afterLiterals : Slice cnf.Literal}
    {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Intuit.Cnf.Encoded F ends literals table afterEnds afterLiterals)
    (ready : Intuit.Cnf.Ready F ends literals limits)
    (evidence : Encoding.World P → Evidence)
    (pending : ∀ source, Encoding.Pending P ⟨world.val, subject.world⟩ source →
      CNF.Rup.check (Intuit.Cnf.clauses table) (baseline P source) (evidence source) = true)
    (sealed : ∀ source, Encoding.Sealed P ⟨world.val, subject.world⟩ source →
      (Evaluation.rootFormula subject).classicalValue (Encoding.known P source) = false) :
    (exploration valid).Forces ⟨world.val, subject.world⟩ (Evaluation.rootFormula subject).neg := by
  apply (Encoding.negation_iff valid subject).mpr
  exact ⟨fun source eligible => pending_refuted subject encoded ready source (evidence source) (pending source eligible), sealed⟩

theorem returned_negation (valid : Presentation.Valid P)
    (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    (ends afterEnds : Slice Std.Usize) (literals afterLiterals : Slice cnf.Literal)
    (table : cnf.Cnf) (limits : error.Limits)
    (encoded : intuit_cnf_encode_extraction_root F ends literals limits =
      ok (.Ok table, (afterEnds, afterLiterals)))
    (evidence : Encoding.World P → Evidence)
    (pending : ∀ source, Encoding.Pending P ⟨world.val, subject.world⟩ source →
      CNF.Rup.check (Intuit.Cnf.clauses table) (baseline P source) (evidence source) = true)
    (sealed : ∀ source, Encoding.Sealed P ⟨world.val, subject.world⟩ source →
      (Evaluation.rootFormula subject).classicalValue (Encoding.known P source) = false) :
    (exploration valid).Forces ⟨world.val, subject.world⟩ (Evaluation.rootFormula subject).neg := by
  have nodes : Intuit.Formula.Valid F.atoms.val F.nodes := by
    rw [subject.vocabulary]
    exact subject.nodes
  obtain ⟨construction, ready⟩ := Intuit.Cnf.returned F ends literals limits nodes
    (Nat.pos_of_ne_zero subject.nonempty) table afterEnds afterLiterals encoded
  exact negation valid subject construction ready evidence pending sealed

end Intuit.Frontier.Rup

/-- info: 'Intuit.Frontier.Rup.baseline_compatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Rup.baseline_compatible

/-- info: 'Intuit.Frontier.Rup.pending_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Rup.pending_refuted

/-- info: 'Intuit.Frontier.Rup.negation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Rup.negation

/-- info: 'Intuit.Frontier.Rup.returned_negation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Rup.returned_negation
