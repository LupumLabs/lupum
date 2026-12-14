import EvidenceQuery.FactorySchedule
import EvidenceQuery.Validation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std Result WP evidence_query
open MinervaExtract.ResultModel

def select (witness : factory.Witness) (seed : Seed) : Option factory.Evidence :=
  match witness, seed with
  | .Merged, seed => some (.Merged (origin seed))
  | .Left, .Left => some .Left
  | .Left, .Right | .Empty, _ => none

theorem select_eq (token : factory.Token) (seed : Seed) :
    factory.Token.select token seed = ok (select token.witness seed) := by
  cases witness : token.witness <;> cases seed <;>
    simp [factory.Token.select, select, origin_eq, witness]

def childPrefix (rows : Slice Predecessor) (token : factory.Token) (cursor : Nat) :
    List factory.Occurrence :=
  (rows.val.take cursor).filterMap fun row =>
    (select token.witness row.seed).map fun evidence => ⟨token.position, evidence⟩

def tokenAt (requests : Slice factory.Request) (position : Fin requests.val.length) : factory.Token :=
  ⟨UScalar.ofNatCore position.val (Nat.lt_trans position.isLt (Slice.len requests).hmax),
    requests.val[position.val].witness⟩

/-- Producer positions remain distinct even when their requests and outputs are equal. -/
def requestPrefix (rows : Slice Predecessor) (requests : Slice factory.Request) (cursor : Nat) :
    List factory.Occurrence :=
  ((List.finRange requests.val.length).take cursor).flatMap fun position =>
    childPrefix rows (tokenAt requests position) rows.val.length

def expectedPrefix (rows : Slice Predecessor) (requests : Slice factory.Request) :
    factory.Phase → List factory.Occurrence
  | .Producer cursor => requestPrefix rows requests cursor.val
  | .Factory token _ => requestPrefix rows requests token.position.val
  | .Child token cursor | .Insert token cursor _ =>
      requestPrefix rows requests token.position.val ++ childPrefix rows token cursor.val
  | .Retire token =>
      requestPrefix rows requests token.position.val ++ childPrefix rows token rows.val.length
  | .Complete => requestPrefix rows requests requests.val.length

def OutputValid (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) : Prop :=
  WellFormed rows requests config ∧
    config.2.val.take config.1.used.val = expectedPrefix rows requests config.1.phase

/-- Writes move the used boundary forward and leave the remaining suffix untouched. -/
def Frame (before after : Configuration) : Prop :=
  before.1.used.val ≤ after.1.used.val ∧
    after.2.val.drop after.1.used.val = before.2.val.drop after.1.used.val

theorem Frame.refl (config : Configuration) : Frame config config := ⟨Nat.le_refl _, rfl⟩

theorem Frame.trans {before middle after : Configuration}
    (first : Frame before middle) (second : Frame middle after) : Frame before after := by
  refine ⟨first.1.trans second.1, second.2.trans ?_⟩
  have suffix := congrArg (List.drop (after.1.used.val - middle.1.used.val)) first.2
  simpa only [List.drop_drop, Nat.add_sub_of_le second.1] using suffix

theorem initial_outputValid (rows : Slice Predecessor) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) : OutputValid rows requests (initial, output) := by
  exact ⟨initial_wellFormed _ _ _, by simp [initial, expectedPrefix, requestPrefix]⟩

theorem childPrefix_next (rows : Slice Predecessor) (token : factory.Token) (cursor : Nat)
    (inside : cursor < rows.val.length) :
    childPrefix rows token (cursor + 1) = childPrefix rows token cursor ++
      ((select token.witness rows.val[cursor].seed).map fun evidence =>
        (⟨token.position, evidence⟩ : factory.Occurrence)).toList := by
  unfold childPrefix
  rw [List.take_succ_eq_append_getElem inside, List.filterMap_append]
  cases selection : select token.witness rows.val[cursor].seed <;> simp [selection]

theorem tokenAt_eq (requests : Slice factory.Request) (token : factory.Token)
    (valid : TokenValid requests token) :
    ∃ position : Fin requests.val.length, position.val = token.position.val ∧
      tokenAt requests position = token := by
  obtain ⟨inside, same⟩ := valid
  refine ⟨⟨token.position.val, inside⟩, rfl, ?_⟩
  cases token
  dsimp only at same
  unfold tokenAt
  congr 1
  exact same.symm

theorem requestPrefix_next (rows : Slice Predecessor) (requests : Slice factory.Request)
    (token : factory.Token) (valid : TokenValid requests token) :
    requestPrefix rows requests (token.position.val + 1) =
      requestPrefix rows requests token.position.val ++ childPrefix rows token rows.val.length := by
  obtain ⟨position, value, same⟩ := tokenAt_eq requests token valid
  have inside : token.position.val < (List.finRange requests.val.length).length := by
    simp [← value]
  have atPosition : (List.finRange requests.val.length)[token.position.val] = position := by
    apply Fin.ext
    simp [List.finRange, ← value]
  simp only [requestPrefix, List.take_succ_eq_append_getElem inside, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, atPosition, same]

theorem childPrefix_prefix (rows : Slice Predecessor) (token : factory.Token) (cursor : Nat) :
    childPrefix rows token cursor <+: childPrefix rows token rows.val.length := by
  simpa only [childPrefix, List.take_length] using
    (List.take_prefix cursor rows.val).filterMap (fun row =>
      (select token.witness row.seed).map fun evidence =>
        (⟨token.position, evidence⟩ : factory.Occurrence))

theorem requestPrefix_prefix (rows : Slice Predecessor) (requests : Slice factory.Request)
    (cursor : Nat) :
    requestPrefix rows requests cursor <+: requestPrefix rows requests requests.val.length := by
  unfold requestPrefix
  have whole : (List.finRange requests.val.length).take requests.val.length =
      List.finRange requests.val.length := List.take_of_length_le (by simp)
  rw [whole]
  exact (List.take_prefix cursor (List.finRange requests.val.length)).flatMap
    (fun position => childPrefix rows (tokenAt requests position) rows.val.length)

theorem activePrefix_prefix (rows : Slice Predecessor) (requests : Slice factory.Request)
    (token : factory.Token) (cursor : Nat) (valid : TokenValid requests token) :
    requestPrefix rows requests token.position.val ++ childPrefix rows token cursor <+:
      requestPrefix rows requests requests.val.length := by
  have child : requestPrefix rows requests token.position.val ++ childPrefix rows token cursor <+:
      requestPrefix rows requests token.position.val ++ childPrefix rows token rows.val.length :=
    List.prefix_self_append_iff.mpr (childPrefix_prefix rows token cursor)
  rw [← requestPrefix_next rows requests token valid] at child
  exact child.trans (requestPrefix_prefix rows requests _)

theorem expectedPrefix_prefix (rows : Slice Predecessor) (requests : Slice factory.Request)
    (phase : factory.Phase) (valid : PhaseValid rows requests phase) :
    expectedPrefix rows requests phase <+: requestPrefix rows requests requests.val.length := by
  cases phase with
  | Producer cursor => exact requestPrefix_prefix rows requests _
  | Factory token remaining => exact requestPrefix_prefix rows requests _
  | Child token cursor => exact activePrefix_prefix rows requests token _ valid.1
  | Insert token cursor evidence => exact activePrefix_prefix rows requests token _ valid.1
  | Retire token => exact activePrefix_prefix rows requests token _ valid
  | Complete => exact ⟨[], List.append_nil _⟩

theorem OutputValid.prefix (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config) :
    config.2.val.take config.1.used.val <+: requestPrefix rows requests requests.val.length := by
  rw [valid.2]
  exact expectedPrefix_prefix rows requests config.1.phase valid.1.2

private theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, returned, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact returned

private theorem increment (i : Std.Usize) (bound : i.val < Usize.max) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨next, run, by simpa using value⟩

/-- The generated write is the only transition that extends the semantic prefix. -/
theorem advance_output (rows : Slice Predecessor) (requests : Slice factory.Request)
    (output buffer : Slice factory.Occurrence) (state next : factory.State)
    (label : factory.Action) (valid : OutputValid rows requests (state, output))
    (running : classification state output.val.length = none)
    (returned : factory.advance rows requests output state = ok ((label, next), buffer)) :
    buffer.val.take next.used.val = expectedPrefix rows requests next.phase ∧
      Frame (state, output) (next, buffer) := by
  rcases state with ⟨phase, used⟩
  rcases valid with ⟨⟨capacity, valid⟩, written⟩
  dsimp only at capacity valid written
  cases phase with
  | Producer cursor =>
    by_cases exhausted : cursor = Slice.len requests
    · simp only [factory.advance, if_pos exhausted, Result.ok.injEq, Prod.mk.injEq] at returned
      rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨?_, ⟨Nat.le_refl _, rfl⟩⟩
      simpa [expectedPrefix, exhausted] using written
    · have inside : cursor.val < requests.val.length := by
        have ne : cursor.val ≠ requests.val.length := fun h => exhausted (UScalar.eq_of_val_eq h)
        change cursor.val ≤ requests.val.length at valid
        omega
      simp only [factory.advance, if_neg exhausted, slice_index requests cursor inside, bind_tc_ok,
        Result.ok.injEq, Prod.mk.injEq] at returned
      rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨written, Nat.le_refl _, rfl⟩
  | Factory token remaining =>
    by_cases ready : remaining = 0#usize
    · simp only [factory.advance, if_pos ready, Result.ok.injEq, Prod.mk.injEq] at returned
      rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨?_, Nat.le_refl _, rfl⟩
      simpa [expectedPrefix, childPrefix] using written
    · have positive : remaining.val ≠ 0 := by
        intro h; apply ready; exact UScalar.eq_of_val_eq (by simpa using h)
      obtain ⟨rest, sub, _⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
      simp only [factory.advance, if_neg ready, sub, bind_tc_ok, Result.ok.injEq,
        Prod.mk.injEq] at returned
      rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨written, Nat.le_refl _, rfl⟩
  | Child token cursor =>
    obtain ⟨tokenValid, cursorBound⟩ := valid
    by_cases exhausted : cursor = Slice.len rows
    · simp only [factory.advance, if_pos exhausted, Result.ok.injEq, Prod.mk.injEq] at returned
      rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
      refine ⟨?_, Nat.le_refl _, rfl⟩
      simpa [expectedPrefix, exhausted] using written
    · have inside : cursor.val < rows.val.length := by
        have ne : cursor.val ≠ rows.val.length := fun h => exhausted (UScalar.eq_of_val_eq h)
        omega
      cases selection : select token.witness rows.val[cursor.val].seed with
      | none =>
        obtain ⟨cursor', add, value⟩ := increment cursor (by have := rows.length_ineq; omega)
        simp only [factory.advance, if_neg exhausted, slice_index rows cursor inside, select_eq,
          selection, add, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at returned
        rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
        refine ⟨?_, Nat.le_refl _, rfl⟩
        simpa [expectedPrefix, value, childPrefix_next rows token cursor.val inside, selection]
          using written
      | some evidence =>
        simp only [factory.advance, if_neg exhausted, slice_index rows cursor inside, select_eq,
          selection, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at returned
        rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨written, Nat.le_refl _, rfl⟩
  | Insert token cursor evidence =>
    obtain ⟨tokenValid, inside, selection⟩ := valid
    have selected : select token.witness rows.val[cursor.val].seed = some evidence := by
      simpa only [select_eq, Result.ok.injEq] using selection
    have room : used.val < output.val.length := by
      have ne : used.val ≠ output.val.length := by intro h; simp [classification, h] at running
      omega
    obtain ⟨count, addCount, countValue⟩ := increment used (by have := output.length_ineq; omega)
    obtain ⟨cursor', addCursor, cursorValue⟩ := increment cursor (by have := rows.length_ineq; omega)
    obtain ⟨_, update, rfl⟩ := spec_imp_exists
      (Slice.update_spec output used (⟨token.position, evidence⟩ : factory.Occurrence) room)
    simp only [factory.advance, update, addCount, addCursor, bind_tc_ok, Result.ok.injEq,
      Prod.mk.injEq] at returned
    rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change (output.val.set used.val _).take count.val = _
      rw [countValue, List.take_succ_eq_append_getElem (by simpa using room),
        List.take_set_of_le (Nat.le_refl _), List.getElem_set_self, written]
      simp only [expectedPrefix, cursorValue, childPrefix_next rows token cursor.val inside,
        selected, Option.map_some, Option.toList_some, List.append_assoc]
    · constructor
      · change used.val ≤ count.val
        omega
      · change (output.val.set used.val _).drop count.val = output.val.drop count.val
        exact List.drop_set_of_lt (by omega)
  | Retire token =>
    obtain ⟨inside, same⟩ := valid
    obtain ⟨cursor, add, value⟩ := increment token.position (by have := requests.length_ineq; omega)
    simp only [factory.advance, add, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at returned
    rcases returned with ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨?_, Nat.le_refl _, rfl⟩
    simpa only [expectedPrefix, value, requestPrefix_next rows requests token ⟨inside, same⟩]
      using written
  | Complete => simp [classification] at running

theorem step_output (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config)
    (running : (machine rows requests).classify config = none) :
    ∃ label next, (machine rows requests).step config = ok (label, next) ∧
      OutputValid rows requests next ∧ next.2.val.length = config.2.val.length ∧ Frame config next ∧
      WorkLess rows requests next.1 config.1 := by
  obtain ⟨label, next, returned, wf, length, smaller⟩ := advance_total rows requests config valid.1 running
  have source : factory.advance rows requests config.2 config.1 = ok ((label, next.1), next.2) := by
    cases call : factory.advance rows requests config.2 config.1 with
    | fail _ => simp [machine, call] at returned
    | div => simp [machine, call] at returned
    | ok pair =>
      rcases pair with ⟨⟨tag, state⟩, buffer⟩
      simp! only [machine, call, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at returned
      rcases returned with ⟨rfl, rfl⟩
      rfl
  obtain ⟨written, frame⟩ := advance_output rows requests config.2 next.2 config.1 next.1
    label valid running source
  exact ⟨label, next, returned, ⟨wf, written⟩, length, frame, smaller⟩

theorem poll_output_total (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config) (fuel : Nat) :
    ∃ out, Poll.run (machine rows requests) fuel config = ok out ∧
      OutputValid rows requests out.state ∧ out.state.2.val.length = config.2.val.length ∧
      Frame config out.state := by
  obtain ⟨out, returned, ⟨valid, length, frame⟩, _, _, _⟩ := Poll.run_total
    (machine rows requests)
    (fun next => OutputValid rows requests next ∧ next.2.val.length = config.2.val.length ∧
      Frame config next)
    (by
      intro state valid running
      obtain ⟨label, next, returned, wf, length, frame, _⟩ := step_output rows requests state valid.1 running
      exact ⟨label, next, returned, wf, length.trans valid.2.1, valid.2.2.trans frame⟩)
    fuel config ⟨valid, rfl, Frame.refl _⟩
  exact ⟨out, returned, valid, length, frame⟩

theorem run_output_total (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : OutputValid rows requests config) (budget : Std.Usize) :
    ∃ result final buffer, factory.run rows requests config.2 config.1 budget =
      ok ((result, final), buffer) ∧ OutputValid rows requests (final, buffer) ∧
      buffer.val.length = config.2.val.length ∧ Frame config (final, buffer) := by
  obtain ⟨out, returned, valid, length, frame⟩ := poll_output_total rows requests config valid budget.val
  obtain ⟨charge, source, _, _, _⟩ := run_returned rows requests config budget out returned
  exact ⟨report out.status charge, out.state.1, out.state.2, source, valid, length, frame⟩

theorem run_many_output_total (rows : Slice Predecessor) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) (state : factory.State) (budgets : List Std.Usize)
    (valid : OutputValid rows requests (state, output)) :
    ∃ reports final buffer, runMany rows requests output state budgets = ok ((reports, final), buffer) ∧
      OutputValid rows requests (final, buffer) ∧ buffer.val.length = output.val.length ∧
      Frame (state, output) (final, buffer) := by
  induction budgets generalizing output state with
  | nil => exact ⟨[], state, output, rfl, valid, rfl, Frame.refl _⟩
  | cons budget budgets ih =>
    obtain ⟨result, next, middle, step, wf, length, frame⟩ :=
      run_output_total rows requests (state, output) valid budget
    obtain ⟨reports, final, buffer, rest, valid, finalLength, finalFrame⟩ := ih middle next wf
    refine ⟨result :: reports, final, buffer, ?_, valid, finalLength.trans length,
      frame.trans finalFrame⟩
    simp [runMany, step, rest]

/-- The certificate describes the buffer returned after the caller closes every output loan. -/
theorem resume_many_output_total (presentation : Presentation) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) (budgets : Slice Std.Usize) :
    ∃ (reports : List (core.result.Result factory.Report factory.Refusal)) (final : factory.State)
      (buffer : Slice factory.Occurrence),
      factory.controls.resume_many presentation requests output budgets =
        ok ((reports.getLast?, if final.phase matches .Complete then some final.used else none), buffer) ∧
      OutputValid presentation.rows requests (final, buffer) ∧ buffer.val.length = output.val.length ∧
      Frame (initial, output) (final, buffer) := by
  obtain ⟨reports, final, buffer, returned, valid, length, frame⟩ :=
    run_many_output_total presentation.rows requests output initial budgets.val (initial_outputValid _ _ _)
  exact ⟨reports, final, buffer,
    resume_many_returned presentation requests output buffer budgets reports final returned valid.1.1,
    valid, length, frame⟩

theorem completed_output (rows : Slice Predecessor) (requests : Slice factory.Request)
    (buffer : Slice factory.Occurrence) (used : Std.Usize)
    (valid : OutputValid rows requests (⟨.Complete, used⟩, buffer)) :
    buffer.val.take used.val = requestPrefix rows requests requests.val.length ∧
      used.val = (requestPrefix rows requests requests.val.length).length := by
  refine ⟨valid.2, ?_⟩
  have length := congrArg List.length valid.2
  simpa only [List.length_take, Nat.min_eq_left valid.1.1, expectedPrefix] using length

theorem resume_many_completed_output (presentation : Presentation) (requests : Slice factory.Request)
    (output buffer : Slice factory.Occurrence) (budgets : Slice Std.Usize)
    (last : Option (core.result.Result factory.Report factory.Refusal)) (used : Std.Usize)
    (returned : factory.controls.resume_many presentation requests output budgets =
      ok ((last, some used), buffer)) :
    buffer.val.take used.val = requestPrefix presentation.rows requests requests.val.length ∧
      used.val = (requestPrefix presentation.rows requests requests.val.length).length ∧
      buffer.val = requestPrefix presentation.rows requests requests.val.length ++ output.val.drop used.val ∧
      buffer.val.length = output.val.length := by
  obtain ⟨reports, final, storage, caller, valid, length, frame⟩ :=
    resume_many_output_total presentation requests output budgets
  have same := Result.ok.inj (caller.symm.trans returned)
  cases phase : final.phase <;> simp [phase] at same
  obtain ⟨_, rfl, rfl⟩ := same
  have complete : final = ⟨.Complete, final.used⟩ := by cases final; cases phase; rfl
  rw [complete] at valid frame
  obtain ⟨written, count⟩ := completed_output _ _ _ _ valid
  refine ⟨written, count, ?_, length⟩
  rw [← written, ← frame.2]
  exact (List.take_append_drop _ _).symm

end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.select' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.select

/-- info: 'EvidenceQuery.Factory.select_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.select_eq

/-- info: 'EvidenceQuery.Factory.childPrefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.childPrefix

/-- info: 'EvidenceQuery.Factory.tokenAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.tokenAt

/-- info: 'EvidenceQuery.Factory.requestPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.requestPrefix

/-- info: 'EvidenceQuery.Factory.expectedPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.expectedPrefix

/-- info: 'EvidenceQuery.Factory.OutputValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.OutputValid

/-- info: 'EvidenceQuery.Factory.Frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.Frame

/-- info: 'EvidenceQuery.Factory.Frame.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.Frame.refl

/-- info: 'EvidenceQuery.Factory.Frame.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.Frame.trans

/-- info: 'EvidenceQuery.Factory.initial_outputValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.initial_outputValid

/-- info: 'EvidenceQuery.Factory.childPrefix_next' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.childPrefix_next

/-- info: 'EvidenceQuery.Factory.tokenAt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.tokenAt_eq

/-- info: 'EvidenceQuery.Factory.requestPrefix_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.requestPrefix_next

/-- info: 'EvidenceQuery.Factory.childPrefix_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.childPrefix_prefix

/-- info: 'EvidenceQuery.Factory.requestPrefix_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.requestPrefix_prefix

/-- info: 'EvidenceQuery.Factory.activePrefix_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.activePrefix_prefix

/-- info: 'EvidenceQuery.Factory.expectedPrefix_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.expectedPrefix_prefix

/-- info: 'EvidenceQuery.Factory.OutputValid.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.OutputValid.prefix

/-- info: 'EvidenceQuery.Factory.advance_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.advance_output

/-- info: 'EvidenceQuery.Factory.step_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.step_output

/-- info: 'EvidenceQuery.Factory.poll_output_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.poll_output_total

/-- info: 'EvidenceQuery.Factory.run_output_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_output_total

/-- info: 'EvidenceQuery.Factory.run_many_output_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_many_output_total

/-- info: 'EvidenceQuery.Factory.resume_many_output_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_output_total

/-- info: 'EvidenceQuery.Factory.completed_output' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.completed_output

/-- info: 'EvidenceQuery.Factory.resume_many_completed_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.resume_many_completed_output
