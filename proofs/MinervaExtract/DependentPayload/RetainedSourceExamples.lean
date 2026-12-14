import DependentPayload.RetainedSource
import DependentPayload.ContinuationExamples
import Vav.SequentialNormalization

/-! Mixed joins and full-outcome correspondence retain actual dependent rows. -/

namespace DependentPayload.RetainedSource.Examples

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State Vav.Sequential Vav.Indexed

private def one : Command 2 .start .advanced := caller .One 5#usize 0#usize
private def two : Command 2 .start .advanced := caller .Two 5#usize 4#usize

/-- Both old parameters are identified with the same new parameter. -/
def collapse : Substitution 2 1 := fun _ => .param 0

def guarded : Command 2 .start .advanced :=
  .branch (.param 0) one (.branch (.param 1) one two)

theorem collapsing_substitution (env : Env 1) (remaining : Usize) :
    execute env (guarded.substitute collapse) () remaining =
      execute (collapse.inputs env) guarded () remaining :=
  execute_substitute collapse env guarded () remaining

theorem substituted_last_fibre :
    Chronological.map observe id
      (execute (arity := 1) (false, ()) (guarded.substitute collapse) () 8#usize) =
    ok (.Ok ⟨⟨.Two, Collection.vector .Two⟩, .Two .Two, ⟨2, by decide⟩, ⟨3, by decide⟩⟩, 2#usize) := by
  rw [collapsing_substitution]
  change Chronological.map observe id (execute _ (caller .Two 5#usize 4#usize) () 8#usize) = _
  rw [caller_interprets, Continuation.Examples.last_fibre]
  rfl

theorem substituted_tail_refusal :
    Chronological.map observe id
      (execute (arity := 1) (false, ()) (guarded.substitute collapse) () 5#usize) =
      ok (.Err (.Tail ⟨.Two, Collection.vector .Two⟩ (.Two .Two)), 0#usize) := by
  rw [collapsing_substitution]
  change Chronological.map observe id (execute _ (caller .Two 5#usize 4#usize) () 5#usize) = _
  rw [caller_interprets, Continuation.Examples.tail_refusal_keeps_selection]
  rfl

theorem caller_reassociated {arity : Nat} (env : Env arity) (input : Input)
    (capacity index remaining : Usize) :
    Chronological.map observe id
      (execute env (.seq (.atom (.collect input capacity))
        (.seq (.atom (.select index)) (.atom .advance))) () remaining) =
    Chronological.map Continuation.observe id (run input capacity index remaining) := by
  have reduced : Step (caller (arity := arity) input capacity index)
      (.seq (.atom (.collect input capacity)) (.seq (.atom (.select index)) (.atom .advance))) :=
    .associate _ _ _
  exact (congrArg (Chronological.map observe id)
    (step_execute env reduced () remaining)).symm.trans
      (caller_interprets env input capacity index remaining)

theorem normalized_caller {arity : Nat} (env : Env arity) (input : Input)
    (capacity index remaining : Usize) :
    Chronological.map observe id
      (execute env (normal (caller input capacity index)) () remaining) =
      Chronological.map Continuation.observe id (run input capacity index remaining) := by
  exact (congrArg (Chronological.map observe id)
    (Source.steps_execute @atom env (normal_reachable (caller input capacity index)) () remaining)).symm.trans
      (caller_interprets env input capacity index remaining)

theorem equal_branch_sequence_peak {arity : Nat} {i j : Stage}
    (g : Term arity) (p : Command arity i j) :
    ∃ joined, Steps (.seq .identity p) joined ∧
      Steps (.branch g p (.seq .identity p)) joined :=
  local_join (.same g (.seq .identity p))
    (.branch_left g (.seq .identity p) (.identity_left p))

theorem association_identity_peak {arity : Nat} {i j k : Stage}
    (p : Command arity i j) (q : Command arity j k) :
    ∃ joined, Steps (.seq .identity (.seq p q)) joined ∧ Steps (.seq p q) joined :=
  local_join (.associate .identity p q) (.seq_left q (.identity_left p))

theorem guard_sequence_peak {arity : Nat} {i j : Stage}
    (g : Term arity) (p q : Command arity i j) :
    ∃ joined, Steps (.branch g (.seq .identity p) q) joined ∧
      Steps (.branch (.branch (.lit true) g g) p q) joined :=
  local_join (.guard (.seq .identity p) q (.yes g g))
    (.branch_left (.branch (.lit true) g g) q (.identity_left p))

/-- Every payload is in the fibre of the retained selection, without a readiness premise. -/
theorem returned_payload_bound (h : AdvancedHistory) :
    h.2.val < (Collection.decode h.1.2.val).1.val + 2 := h.2.isLt

theorem no_start_selection_operation (op : Operation .start .selected) : False := by cases op

theorem no_backwards_operation (op : Operation .advanced .start) : False := by cases op

end DependentPayload.RetainedSource.Examples

/-- info: 'DependentPayload.RetainedSource.Examples.collapse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.collapse

/-- info: 'DependentPayload.RetainedSource.Examples.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.guarded

/-- info: 'DependentPayload.RetainedSource.Examples.collapsing_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.collapsing_substitution

/-- info: 'DependentPayload.RetainedSource.Examples.substituted_last_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.substituted_last_fibre

/-- info: 'DependentPayload.RetainedSource.Examples.substituted_tail_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.substituted_tail_refusal

/-- info: 'DependentPayload.RetainedSource.Examples.caller_reassociated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.caller_reassociated

/-- info: 'DependentPayload.RetainedSource.Examples.normalized_caller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.normalized_caller

/-- info: 'DependentPayload.RetainedSource.Examples.equal_branch_sequence_peak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.equal_branch_sequence_peak

/-- info: 'DependentPayload.RetainedSource.Examples.association_identity_peak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.association_identity_peak

/-- info: 'DependentPayload.RetainedSource.Examples.guard_sequence_peak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.guard_sequence_peak

/-- info: 'DependentPayload.RetainedSource.Examples.returned_payload_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.returned_payload_bound

/-- info: 'DependentPayload.RetainedSource.Examples.no_start_selection_operation' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.no_start_selection_operation

/-- info: 'DependentPayload.RetainedSource.Examples.no_backwards_operation' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Examples.no_backwards_operation
