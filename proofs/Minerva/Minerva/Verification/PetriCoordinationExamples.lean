import Minerva.Process.Scoped.CoordinationInterpretation
import Minerva.Verification.PetriAttempt
import Minerva.Verification.PetriPreparation
import Petri.Firing
import Mathlib.Data.Fin.VecNotation

/-! Exact returned state across publication, provider refusal and selection refusal. -/

namespace Minerva.Verification.PetriCoordination.Examples

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Minerva.Process Scoped PetriAttempt

private def one (value : Std.U64) : Slice Std.U64 := ⟨[value], by simp; scalar_tac⟩

private def vector (value : Std.U64) : alloc.vec.Vec Std.U64 := ⟨[value], by simp; scalar_tac⟩

private def row : PetriTransition := ⟨one 1#u64, one 0#u64⟩

private def net : PetriNet := ⟨one 2#u64, ⟨[row], by simp; scalar_tac⟩⟩

private def before : execution.PetriExecution (Nat × List Nat) :=
  ⟨net, ⟨vector 2#u64, vector 9#u64, (7, [10, 20]), 2#u64⟩⟩

private def published : execution.PetriExecution (Nat × List Nat) :=
  ⟨net, ⟨vector 1#u64, vector 2#u64, (7, [30, 40, 50]), 1#u64⟩⟩

private def refused : execution.PetriExecution (Nat × List Nat) :=
  ⟨net, ⟨vector 1#u64, vector 0#u64, (7, [30, 40, 50]), 1#u64⟩⟩

private def provider : core.ops.function.FnOnce Bool
    ((Slice Std.U64) × (Nat × List Nat) × Std.Usize) (core.result.Result (Nat × List Nat) Unit) where
  call_once accept _ := if accept then ok (.Ok (7, [30, 40, 50])) else ok (.Err ())

private theorem prepare_one (mark scratch output : Std.U64) (budget : Std.U64)
    (available : 1 ≤ mark.val) (budgeted : budget ≠ 0#u64)
    (amount : output.val = mark.val - 1) :
    firing.prepare (one mark) row.pre row.post budget (one scratch) = ok (.Ok (), one output) := by
  obtain ⟨next, actual, written⟩ := Petri.prepare_success (one mark) row.pre row.post
    (one scratch) budget rfl rfl rfl (by
      intro i hi
      have eq : i = 0 := by change i < 1 at hi; omega
      subst i
      simpa [Petri.Available, Petri.count, one, row] using available)
    budgeted (by
      intro i hi
      have eq : i = 0 := by change i < 1 at hi; omega
      subst i
      simp only [Petri.balance, Petri.count, one, row, List.getElem?_cons_zero,
        Option.getD_some, UScalar.ofNatCore_val_eq, Nat.add_zero]
      rw [← amount]
      scalar_tac)
  have values : next.val = [output] := by
    apply List.ext_getElem
    · exact written.width
    · intro i hi hj
      have eq : i = 0 := by change i < 1 at hj; omega
      subst i
      have count := written.before 0 (by simp [one])
      have equal : next.val[0].val = output.val := by
        simpa [Petri.count, Petri.balance, one, row, List.getElem?_eq_getElem hi, amount] using count
      exact UScalar.eq_of_val_eq equal
  have same : next = one output := Subtype.ext values
  simpa [same] using actual

private theorem selected (source : execution.PetriExecution (Nat × List Nat))
    (same : source.net = net) : PetriNet.transition source.net 0#usize = ok (.Ok row) := by
  rw [same]
  exact PetriPreparation.transition_inside net 0#usize (by decide)

theorem publication :
    Step provider before ⟨0#usize, true, .application (.Ok (7, [10, 20]))⟩ published := by
  have prepare := PetriPreparation.prepare_ready before 0#usize row (one 1#u64)
    (selected before rfl) (prepare_one 2#u64 9#u64 1#u64 2#u64 (by decide) (by decide) rfl)
  apply Step.application _ _ _ _ { state := published.state, action := 0#usize } _ _ prepare
  rfl

theorem provider_refusal :
    Step provider published ⟨0#usize, false, .application (.Err ())⟩ refused := by
  have prepare := PetriPreparation.prepare_ready published 0#usize row (one 0#u64)
    (selected published rfl) (prepare_one 1#u64 2#u64 0#u64 1#u64 (by decide) (by decide) rfl)
  apply Step.application _ _ _ _ { state := refused.state, action := 0#usize } _ _ prepare
  rfl

theorem selection_refusal :
    Step provider refused ⟨1#usize, true, .selection .Action⟩ refused :=
  .selection _ _ _ _ _ (PetriPreparation.prepare_outside refused 1#usize (by decide))

private def graph : CoordinationGraph.Graph 4 3 where
  initial := 0
  source := ![0, 1, 2]
  target := ![1, 2, 3]
  rank vertex := 3 - vertex.val
  decreases edge := by fin_cases edge <;> decide

private def meaning : CoordinationGraph.Interpretation graph (PetriAttempt.system provider) where
  endpoint := ![before, published, refused, refused]
  event := ![⟨0#usize, true, .application (.Ok (7, [10, 20]))⟩,
    ⟨0#usize, false, .application (.Err ())⟩, ⟨1#usize, true, .selection .Action⟩]
  steps edge := by
    fin_cases edge
    · exact publication
    · exact provider_refusal
    · exact selection_refusal

private theorem graph_path : graph.system.Path [0, 1, 2] 0 3 :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _)))

theorem complete_return_trace :
    (PetriAttempt.system provider).Path ([0, 1, 2].map meaning.event) before refused :=
  meaning.path_project graph_path

theorem process_realization :
    ∃ after, Scoped.system.Path
      (CoordinationGraph.entryAction graph .initial :: [0, 1, 2].flatMap (CoordinationGraph.edgeWord graph))
      (CoordinationGraph.source graph).initial (CoordinationGraph.state graph after) ∧
      after.phase = .done 3 ∧
      (PetriAttempt.system provider).Path ([0, 1, 2].map meaning.event) before refused := by
  obtain ⟨after, run, phase, _, calls⟩ := meaning.realize graph_path
  exact ⟨after, run, phase, calls⟩

theorem stale_scratch_rejected :
    ¬Step provider published ⟨0#usize, false, .application (.Err ())⟩ published := by
  intro stale
  have same := (provider_refusal.deterministic provider stale rfl rfl).2
  have scratch := congrArg (fun owner => owner.state.candidate.val) same
  change [0#u64] = [2#u64] at scratch
  contradiction

theorem wrong_association_rejected :
    ¬Step provider published ⟨0#usize, false, .application (.Err ())⟩
      { refused with state := { refused.state with «local» := (8, [30, 40, 50]) } } := by
  intro wrong
  have same := (provider_refusal.deterministic provider wrong rfl rfl).2
  have association := congrArg (fun owner => owner.state.«local».1) same
  contradiction

theorem truncated_retired_payload_rejected :
    ¬Step provider before ⟨0#usize, true, .application (.Ok (7, [10]))⟩ published := by
  intro truncated
  have reply := (publication.deterministic provider truncated rfl rfl).1
  have payload := core.result.Result.Ok.inj (Reply.application.inj reply)
  simp at payload

theorem failed_provider_returns_no_owner :
    let failed : core.ops.function.FnOnce Unit
      ((Slice Std.U64) × (Nat × List Nat) × Std.Usize) (core.result.Result (Nat × List Nat) Unit) :=
      ⟨fun _ _ => fail .panic⟩
    ∀ reply next, ¬Step failed before ⟨0#usize, (), reply⟩ next := by
  intro failed reply next
  have prepare := PetriPreparation.prepare_ready before 0#usize row (one 1#u64)
    (selected before rfl) (prepare_one 2#u64 9#u64 1#u64 2#u64 (by decide) (by decide) rfl)
  exact no_return_of_apply_failure failed _ _ .panic prepare rfl next

theorem divergent_provider_returns_no_owner :
    let diverging : core.ops.function.FnOnce Unit
      ((Slice Std.U64) × (Nat × List Nat) × Std.Usize) (core.result.Result (Nat × List Nat) Unit) :=
      ⟨fun _ _ => div⟩
    ∀ reply next, ¬Step diverging before ⟨0#usize, (), reply⟩ next := by
  intro diverging reply next
  have prepare := PetriPreparation.prepare_ready before 0#usize row (one 1#u64)
    (selected before rfl) (prepare_one 2#u64 9#u64 1#u64 2#u64 (by decide) (by decide) rfl)
  exact no_return_of_apply_divergence diverging _ _ prepare rfl next

end Minerva.Verification.PetriCoordination.Examples

/-- info: 'Minerva.Verification.PetriCoordination.Examples.publication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.publication

/-- info: 'Minerva.Verification.PetriCoordination.Examples.provider_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.provider_refusal

/-- info: 'Minerva.Verification.PetriCoordination.Examples.selection_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.selection_refusal

/-- info: 'Minerva.Verification.PetriCoordination.Examples.complete_return_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.complete_return_trace

/-- info: 'Minerva.Verification.PetriCoordination.Examples.process_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.process_realization

/-- info: 'Minerva.Verification.PetriCoordination.Examples.stale_scratch_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.stale_scratch_rejected

/-- info: 'Minerva.Verification.PetriCoordination.Examples.wrong_association_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.wrong_association_rejected

/-- info: 'Minerva.Verification.PetriCoordination.Examples.truncated_retired_payload_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.truncated_retired_payload_rejected

/-- info: 'Minerva.Verification.PetriCoordination.Examples.failed_provider_returns_no_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.failed_provider_returns_no_owner

/-- info: 'Minerva.Verification.PetriCoordination.Examples.divergent_provider_returns_no_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCoordination.Examples.divergent_provider_returns_no_owner
