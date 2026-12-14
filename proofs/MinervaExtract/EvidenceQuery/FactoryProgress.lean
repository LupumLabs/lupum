import EvidenceQuery.FactoryPresentation

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std Result evidence_query
open MinervaExtract.ResultModel

/-- A pending selection contributes one occurrence beyond the current written prefix. -/
theorem insertion_pending (rows : Slice Predecessor) (requests : Slice factory.Request)
    (buffer : Slice factory.Occurrence) (used : Std.Usize) (token : factory.Token)
    (cursor : Std.Usize) (evidence : factory.Evidence)
    (valid : OutputValid rows requests (⟨.Insert token cursor evidence, used⟩, buffer)) :
    used.val < (requestPrefix rows requests requests.val.length).length := by
  obtain ⟨tokenValid, inside, selection⟩ := valid.1.2
  have selected : select token.witness rows.val[cursor.val].seed = some evidence := by
    simpa only [select_eq, Result.ok.injEq] using selection
  have pending := activePrefix_prefix rows requests token (cursor.val + 1) tokenValid
  have bound := pending.length_le
  rw [childPrefix_next rows token cursor.val inside] at bound
  simp only [selected, Option.map_some, Option.toList_some, List.length_append,
    List.length_singleton] at bound
  have count := congrArg List.length valid.2
  simp only [List.length_take, Nat.min_eq_left valid.1.1, expectedPrefix, List.length_append] at count
  omega

theorem stop_complete (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config)
    (capacity : (requestPrefix rows requests requests.val.length).length ≤ config.2.val.length)
    (stop : factory.Stop) (stopped : (machine rows requests).classify config = some stop) :
    stop = .Complete := by
  rcases config with ⟨⟨phase, used⟩, buffer⟩
  cases phase with
  | Producer cursor => simp [machine, classification] at stopped
  | Factory token remaining => simp [machine, classification] at stopped
  | Child token cursor => simp [machine, classification] at stopped
  | Retire token => simp [machine, classification] at stopped
  | Complete => simpa [machine, classification] using stopped.symm
  | Insert token cursor evidence =>
    have pending := insertion_pending rows requests buffer used token cursor evidence valid
    have room : used.val ≠ buffer.val.length := by dsimp only at capacity; omega
    simp [machine, classification, room] at stopped

theorem classification_complete (state : factory.State) (capacity : Nat) :
    classification state capacity = some .Complete ↔ state.phase = .Complete := by
  cases phase : state.phase <;> simp [classification, phase]

/-- Capacity excludes refusing stops; the phase rank covers preparation and every child transition. -/
theorem poll_exhausts (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config)
    (capacity : (requestPrefix rows requests requests.val.length).length ≤ config.2.val.length) :
    ∃ fuel out, Poll.run (machine rows requests) fuel config = ok out ∧
      out.status = some .Complete ∧ out.state.1.phase = .Complete ∧
      OutputValid rows requests out.state ∧ out.state.2.val.length = config.2.val.length ∧
      Frame config out.state ∧ ∀ extra, Poll.run (machine rows requests) (fuel + extra) config = ok out := by
  let inv := fun next : Configuration => OutputValid rows requests next ∧
    next.2.val.length = config.2.val.length ∧ Frame config next
  obtain ⟨fuel, out, stop, returned, stopped, finalValid, complete, stable⟩ := Poll.run_exhausts
    (machine rows requests) inv (fun stop => stop = .Complete)
    (InvImage (WorkLess rows requests) Prod.fst)
    (InvImage.wf _ (work_wellFounded rows requests))
    (by
      intro state valid running
      obtain ⟨label, next, step, wf, length, frame, smaller⟩ := step_output rows requests state valid.1 running
      exact ⟨label, next, step, ⟨wf, length.trans valid.2.1, valid.2.2.trans frame⟩, smaller⟩)
    (by
      intro state stop valid stopped
      exact stop_complete rows requests state valid.1 (by rw [valid.2.1]; exact capacity) stop stopped)
    config ⟨valid, rfl, Frame.refl _⟩
  subst stop
  have phase : out.state.1.phase = .Complete := (classification_complete _ _).mp
    ((Poll.run_classifies _ _ _ _ returned).symm.trans stopped)
  exact ⟨fuel, out, returned, stopped, phase, finalValid.1, finalValid.2.1, finalValid.2.2, stable⟩

/-- Natural budget sums are ghost data; each generated invocation receives its own machine word. -/
theorem run_many_poll_returned (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config) (budgets : List Std.Usize)
    (out : Poll.Checkpoint Configuration factory.Stop factory.Action)
    (returned : Poll.run (machine rows requests) (budgets.map UScalar.val).sum config = ok out) :
    ∃ reports, runMany rows requests config.2 config.1 budgets =
      ok ((reports, out.state.1), out.state.2) := by
  induction budgets generalizing config out with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Poll.run_zero, Result.ok.injEq] at returned
    subst out
    exact ⟨[], rfl⟩
  | cons budget budgets ih =>
    obtain ⟨head, first, wf, _, _⟩ := poll_output_total rows requests config valid budget.val
    obtain ⟨charge, source, _, _, _⟩ := run_returned rows requests config budget head first
    simp only [List.map_cons, List.sum_cons, Poll.run_add, first, bind_tc_ok, Poll.resume] at returned
    cases rest : Poll.run (machine rows requests) (budgets.map UScalar.val).sum head.state with
    | fail _ => simp [rest] at returned
    | div => simp [rest] at returned
    | ok tail =>
      simp only [rest, bind_tc_ok, Result.ok.injEq] at returned
      subst out
      obtain ⟨reports, tailSource⟩ := ih head.state wf tail rest
      exact ⟨report head.status charge :: reports, by simp [runMany, source, tailSource]⟩

theorem run_many_partition (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config) (first second : List Std.Usize)
    (equal : (first.map UScalar.val).sum = (second.map UScalar.val).sum) :
    ∃ reports₁ reports₂ final buffer,
      runMany rows requests config.2 config.1 first = ok ((reports₁, final), buffer) ∧
      runMany rows requests config.2 config.1 second = ok ((reports₂, final), buffer) := by
  obtain ⟨out, returned, _, _, _⟩ := poll_output_total rows requests config valid (first.map UScalar.val).sum
  obtain ⟨reports₁, firstRun⟩ := run_many_poll_returned rows requests config valid first out returned
  obtain ⟨reports₂, secondRun⟩ := run_many_poll_returned rows requests config valid second out (by rwa [← equal])
  exact ⟨reports₁, reports₂, out.state.1, out.state.2, firstRun, secondRun⟩

/-- Sufficient continued credit reaches the same complete state, independently of its partition. -/
theorem run_many_exhausts (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config)
    (capacity : (requestPrefix rows requests requests.val.length).length ≤ config.2.val.length) :
    ∃ fuel final buffer, final.phase = factory.Phase.Complete ∧
      OutputValid rows requests (final, buffer) ∧ buffer.val.length = config.2.val.length ∧
      Frame config (final, buffer) ∧ ∀ budgets : List Std.Usize, fuel ≤ (budgets.map UScalar.val).sum →
        ∃ reports, runMany rows requests config.2 config.1 budgets = ok ((reports, final), buffer) := by
  obtain ⟨fuel, out, returned, stopped, complete, wf, length, frame, stable⟩ :=
    poll_exhausts rows requests config valid capacity
  refine ⟨fuel, out.state.1, out.state.2, complete, wf, length, frame, ?_⟩
  intro budgets sufficient
  apply run_many_poll_returned rows requests config valid budgets out
  simpa only [Nat.add_sub_of_le sufficient] using stable ((budgets.map UScalar.val).sum - fuel)
theorem finite_execution (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config)
    (capacity : (requestPrefix rows requests requests.val.length).length ≤ config.2.val.length) :
    ∃ budgets reports final buffer,
      runMany rows requests config.2 config.1 budgets = ok ((reports, final), buffer) ∧
      final.phase = .Complete ∧ OutputValid rows requests (final, buffer) ∧
      buffer.val.length = config.2.val.length ∧ Frame config (final, buffer) := by
  obtain ⟨fuel, final, buffer, complete, wf, length, frame, sufficient⟩ :=
    run_many_exhausts rows requests config valid capacity
  obtain ⟨reports, returned⟩ := sufficient (List.replicate fuel 1#usize) (by simp)
  exact ⟨_, reports, final, buffer, returned, complete, wf, length, frame⟩

/-- The threshold is existential; a concrete one-batch size or machine-cost bound is separate. -/
theorem resume_many_exhausts (presentation : Presentation) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence)
    (capacity : (requestPrefix presentation.rows requests requests.val.length).length ≤ output.val.length) :
    ∃ fuel used buffer,
      buffer.val = requestPrefix presentation.rows requests requests.val.length ++ output.val.drop used.val ∧
      used.val = (requestPrefix presentation.rows requests requests.val.length).length ∧
      buffer.val.length = output.val.length ∧
      ∀ budgets : Slice Std.Usize, fuel ≤ (budgets.val.map UScalar.val).sum →
        ∃ last, factory.controls.resume_many presentation requests output budgets = ok ((last, some used), buffer) := by
  obtain ⟨fuel, final, buffer, complete, wf, length, frame, sufficient⟩ :=
    run_many_exhausts presentation.rows requests (initial, output) (initial_outputValid _ _ _) capacity
  have shape : final = ⟨.Complete, final.used⟩ := by cases final; cases complete; rfl
  have finalValid := wf
  rw [shape] at finalValid
  obtain ⟨written, count⟩ := completed_output _ _ _ _ finalValid
  refine ⟨fuel, final.used, buffer, ?_, count, length, ?_⟩
  · rw [← written, ← frame.2]
    exact (List.take_append_drop _ _).symm
  · intro budgets bound
    obtain ⟨reports, returned⟩ := sufficient budgets.val bound
    refine ⟨reports.getLast?, ?_⟩
    simpa only [complete, ite_true] using
      resume_many_returned presentation requests output buffer budgets reports final returned wf.1.1

end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.insertion_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.insertion_pending

/-- info: 'EvidenceQuery.Factory.stop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.stop_complete

/-- info: 'EvidenceQuery.Factory.classification_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.classification_complete

/-- info: 'EvidenceQuery.Factory.poll_exhausts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.poll_exhausts

/-- info: 'EvidenceQuery.Factory.run_many_poll_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_many_poll_returned

/-- info: 'EvidenceQuery.Factory.run_many_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_many_partition

/-- info: 'EvidenceQuery.Factory.run_many_exhausts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_many_exhausts

/-- info: 'EvidenceQuery.Factory.finite_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.finite_execution

/-- info: 'EvidenceQuery.Factory.resume_many_exhausts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_exhausts
