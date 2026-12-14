import Intuit.Frontier.Encoding

/-! Encoding controls retain roots, assumptions, sharing, and exact observed subjects. -/

namespace Intuit.Frontier.EncodingExamples

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic
open MinervaOrder.Intuitionistic.Finite CNF Encoding

private def bottom : Program Empty 1 := .snoc .nil .bot
private def top : Program Empty 1 := .snoc .nil .top

theorem empty_vocabulary_top_has_extension :
    ∃ outputs, Satisfies (top.asserted 0) (Sum.elim Empty.elim outputs) :=
  (top.extension_iff 0 Empty.elim).mpr rfl

theorem root_assertion_is_required :
    Satisfies bottom.clauses (Sum.elim Empty.elim (fun _ => false)) ∧
      ¬∃ outputs, Satisfies (bottom.asserted 0) (Sum.elim Empty.elim outputs) := by
  refine ⟨(bottom.clauses_iff _ _).mpr ?_, ?_⟩
  · apply funext
    intro i
    fin_cases i
    rfl
  · rw [bottom.extension_iff]
    decide

private def nested : Program Unit 5 :=
  .snoc (.snoc (.snoc (.snoc (.snoc .nil (.atom ())) .bot) (.imp 0 1)) (.imp 2 1)) (.imp 3 0)

theorem nested_implication_has_extension (atoms : Unit → Bool) :
    ∃ outputs, Satisfies (nested.asserted 4) (Sum.elim atoms outputs) := by
  apply (nested.extension_iff 4 atoms).mpr
  change (!(!(!(atoms ()) || false) || false) || atoms ()) = true
  cases atoms () <;> rfl

private def shared : (steps : ℕ) → Program Empty (steps + 1)
  | 0 => top
  | steps + 1 => .snoc (shared steps) (.and (Fin.last steps) (Fin.last steps))

theorem shared_dag_stays_linear (steps : ℕ) :
    (shared steps).clauses.length = 1 + 3 * steps ∧
      literalCount (shared steps).clauses = 1 + 7 * steps := by
  induction steps with
  | zero => simp [shared, top, Program.clauses, rename, Instruction.clauses, literalCount]
  | succ steps ih =>
    simp only [shared, Program.clauses, List.length_append, literalCount_append, literalCount_rename]
    simp only [rename, List.length_map, Instruction.clauses, List.length_cons, List.length_nil]
    change _ ∧ literalCount (shared steps).clauses + 7 = _
    omega

private def point (closed first second : Bool) : presentation.Presentation :=
  ⟨⟨⟨⟨[⟨0#usize, closed⟩], by scalar_tac⟩, ⟨[], by simp⟩⟩,
    ⟨1#usize, ⟨[true], by scalar_tac⟩⟩⟩,
    2#usize, ⟨[first, second], by scalar_tac⟩⟩

theorem unused_true_atom_is_an_assumption :
    assumptions (point false false true) ⟨0, by decide⟩ 1 = [[.pos (.inl ⟨1, by decide⟩)]] := by decide

theorem pending_false_atoms_are_unconstrained :
    Extends (point false false true) ⟨0, by decide⟩ (fun _ => true) := by
  intro _ _
  rfl

private def notSecond : formula.Formula :=
  ⟨2#usize, ⟨[.Atom 1#usize, .Bottom, .Imp 0#usize 1#usize], by scalar_tac⟩⟩

private def subject (second : Bool) :
    Intuit.Query.Subject (Presentation.rawModel (point false false second)) notSecond 0#usize := by
  refine ⟨rfl, ?_, by decide, by change (0 : ℕ) < 1; decide⟩
  change Intuit.Formula.Valid 2 notSecond.nodes
  intro i
  fin_cases i <;> simp [notSecond, Intuit.Formula.NodeValid]

theorem source_assumptions_cannot_be_reused :
    Unsatisfiable (pendingCNF (subject true) ⟨0, by decide⟩) ∧ ¬Unsatisfiable (pendingCNF (subject false) ⟨0, by decide⟩) := by
  constructor
  · rw [pending_unsat_iff]
    intro values compatible
    have present := compatible ⟨1, by decide⟩ rfl
    change (!values ⟨1, by decide⟩ || false) = false
    simp [present]
  · rw [pending_unsat_iff]
    intro absent
    have contradiction := absent (fun _ => false) (by unfold Extends known; decide)
    change true = false at contradiction
    cases contradiction

theorem sealed_profiles_retain_false_atoms :
    Sealed (point true false true) ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
      known (point true false true) ⟨0, by decide⟩ ⟨0, by decide⟩ = false ∧ known (point true false true) ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
  unfold Sealed
  decide

private def cycle (closed : Bool) : presentation.Presentation :=
  ⟨⟨⟨⟨[⟨1#usize, true⟩, ⟨2#usize, closed⟩], by scalar_tac⟩,
      ⟨[some 1#usize, some 0#usize], by scalar_tac⟩⟩,
    ⟨2#usize, ⟨[true, true, true, true], by scalar_tac⟩⟩⟩,
    0#usize, ⟨[], by simp⟩⟩

theorem sealed_cycles_require_every_row :
    Sealed (cycle true) ⟨0, by decide⟩ ⟨1, by decide⟩ ∧ ¬Sealed (cycle false) ⟨0, by decide⟩ ⟨0, by decide⟩ ∧ Pending (cycle false) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  unfold Sealed Pending
  decide

example (P other : presentation.Presentation) (_valid : Presentation.Valid P)
    (_otherValid : Presentation.Valid other) (F otherFormula : formula.Formula)
    (_nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (_nonempty : F.nodes.val.length ≠ 0)
    (_otherNodes : Intuit.Formula.Valid otherFormula.atoms.val otherFormula.nodes)
    (_otherNonempty : otherFormula.nodes.val.length ≠ 0) (world _otherWorld : Std.Usize)
    (Q _otherQuery : frontier.FrontierQuery)
    (_constructed : frontier.Presentation.frontier_query P F world = ok (.Ok Q)) : True := by
  have _bound := Encoding.constructed_query P _valid F _nodes _nonempty world Q _constructed
  fail_if_success
    have wrong := Encoding.constructed_query other _otherValid F _nodes _nonempty world Q _constructed
  fail_if_success
    have wrong := Encoding.constructed_query P _valid otherFormula _otherNodes _otherNonempty world Q _constructed
  fail_if_success
    have wrong := Encoding.constructed_query P _valid F _nodes _nonempty _otherWorld Q _constructed
  fail_if_success
    have wrong := Encoding.constructed_query P _valid F _nodes _nonempty world _otherQuery _constructed
  trivial

end Intuit.Frontier.EncodingExamples

/-- info: 'Intuit.Frontier.EncodingExamples.empty_vocabulary_top_has_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.empty_vocabulary_top_has_extension

/-- info: 'Intuit.Frontier.EncodingExamples.root_assertion_is_required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.root_assertion_is_required

/-- info: 'Intuit.Frontier.EncodingExamples.nested_implication_has_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.nested_implication_has_extension

/-- info: 'Intuit.Frontier.EncodingExamples.shared_dag_stays_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.shared_dag_stays_linear

/-- info: 'Intuit.Frontier.EncodingExamples.unused_true_atom_is_an_assumption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.unused_true_atom_is_an_assumption

/-- info: 'Intuit.Frontier.EncodingExamples.pending_false_atoms_are_unconstrained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.pending_false_atoms_are_unconstrained

/-- info: 'Intuit.Frontier.EncodingExamples.source_assumptions_cannot_be_reused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.source_assumptions_cannot_be_reused

/-- info: 'Intuit.Frontier.EncodingExamples.sealed_profiles_retain_false_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.sealed_profiles_retain_false_atoms

/-- info: 'Intuit.Frontier.EncodingExamples.sealed_cycles_require_every_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.EncodingExamples.sealed_cycles_require_every_row
