import EvidenceQuery.Validation
import ResultModel.State

namespace EvidenceQuery

open Aeneas Aeneas.Std Result ControlFlow WP evidence_query

def evidence (seed : Seed) : Evidence := ⟨.Merged, origin seed⟩

def PhaseValid (rows : Slice Predecessor) (state : evidence_query.State) : Prop :=
  match state.phase with
  | .Producer cursor support => cursor.val ≤ rows.val.length ∧ state.used.val = 0 ∧
      (support = none ↔ cursor.val = 0)
  | .Continuation cursor _ => cursor.val ≤ rows.val.length ∧ state.used = cursor
  | .Complete => state.used.val = rows.val.length

def WellFormed (rows : Slice Predecessor) (output : Slice Evidence) (state : evidence_query.State) : Prop :=
  state.used.val ≤ output.val.length ∧ PhaseValid rows state ∧
    output.val.take state.used.val = (rows.val.take state.used.val).map (fun p => evidence p.seed)

def spent (rows : Slice Predecessor) (state : evidence_query.State) : Nat :=
  match state.phase with
  | .Producer cursor _ => cursor.val
  | .Continuation cursor _ => rows.val.length + cursor.val
  | .Complete => 2 * rows.val.length

/-- The used boundary moves forward while storage beyond it remains unchanged. -/
def PreservesOutput (output : Slice Evidence) (state : evidence_query.State)
    (buffer : Slice Evidence) (final : evidence_query.State) : Prop :=
  state.used.val ≤ final.used.val ∧
    buffer.val.drop final.used.val = output.val.drop final.used.val

theorem PreservesOutput.refl (output : Slice Evidence) (state : evidence_query.State) :
    PreservesOutput output state output state := ⟨Nat.le_refl _, rfl⟩

theorem PreservesOutput.trans {output middle buffer : Slice Evidence}
    {state next final : evidence_query.State}
    (first : PreservesOutput output state middle next)
    (second : PreservesOutput middle next buffer final) :
    PreservesOutput output state buffer final := by
  refine ⟨first.1.trans second.1, second.2.trans ?_⟩
  have suffix := congrArg (List.drop (final.used.val - next.used.val)) first.2
  simpa only [List.drop_drop, Nat.add_sub_of_le second.1] using suffix

private def phaseRank : Phase → Nat
  | .Producer _ _ => 2
  | .Continuation _ _ => 1
  | .Complete => 0

private theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact hr

private theorem seed_transport (seed : Seed) : Seed.transport seed = ok .Merged := by
  cases seed <;> rfl

private theorem seed_continue (seed : Seed) (witness : Witness) :
    Seed.continue_at seed witness = ok (evidence seed) := by
  cases witness
  simp [Seed.continue_at, origin_eq, evidence]

private theorem increment (i : Std.Usize) (bound : i.val < Usize.max) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨next, run, by simpa using value⟩

private theorem decrement (remaining : Std.Usize) (positive : remaining ≠ 0#usize) :
    ∃ next, remaining - 1#usize = ok next ∧ next.val + 1 = remaining.val := by
  have pos : remaining.val ≠ 0 := by
    intro h; apply positive; apply UScalar.eq_of_val_eq; simpa using h
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
  exact ⟨next, run, by scalar_tac⟩

abbrev LoopOutput := (core.result.Result Report QueryError) × Phase × Std.Usize × Slice Evidence

def returnedState (out : LoopOutput) : evidence_query.State := ⟨out.2.1, out.2.2.1⟩

def charged (result : core.result.Result Report QueryError) : Std.Usize :=
  match result with
  | .Ok report => report.charged
  | .Err (.OutputCapacity used) => used

def Pending (rows : Slice Predecessor) : Phase → Prop
  | .Producer cursor _ | .Continuation cursor _ => cursor.val < rows.val.length
  | .Complete => False

private theorem pending_of_ne (rows : Slice Predecessor) (cursor : Std.Usize)
    (bound : cursor.val ≤ rows.val.length) (ne : cursor ≠ Slice.len rows) :
    cursor.val < rows.val.length := by
  have hn : cursor.val ≠ rows.val.length := by
    intro h; apply ne; exact UScalar.eq_of_val_eq h
  omega

def Stopped (rows : Slice Predecessor) (out : LoopOutput) (budget : Std.Usize) : Prop :=
  match out.1 with
  | .Ok report => match report.status with
    | .Complete => out.2.1 = .Complete
    | .Suspended => Pending rows out.2.1 ∧ report.charged = budget
  | .Err (.OutputCapacity _) =>
      Pending rows out.2.1 ∧ out.2.2.1.val = out.2.2.2.val.length

/-- Each invocation terminates; the bound counts raw visits, not physical machine work. -/
theorem run_loop_total (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (budget remaining : Std.Usize)
    (valid : WellFormed rows output state) (remaining_le : remaining.val ≤ budget.val) :
    ∃ out, run_loop rows output state budget remaining = ok out ∧
      WellFormed rows out.2.2.2 (returnedState out) ∧
      out.2.2.2.val.length = output.val.length ∧
      (charged out.1).val ≤ budget.val ∧
      spent rows (returnedState out) + budget.val =
        spent rows state + remaining.val + (charged out.1).val ∧
      Stopped rows out budget ∧
      PreservesOutput output state out.2.2.2 (returnedState out) := by
  let inv := fun (p : Slice Evidence × evidence_query.State × Std.Usize) =>
    WellFormed rows p.1 p.2.1 ∧ p.1.val.length = output.val.length ∧
      p.2.2.val ≤ budget.val ∧
      spent rows p.2.1 + p.2.2.val = spent rows state + remaining.val ∧
      PreservesOutput output state p.1 p.2.1
  apply spec_imp_exists
  unfold run_loop
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun p => 3 * p.2.2.val + phaseRank p.2.1.phase)
  · rintro ⟨buffer, ⟨phase, used⟩, rest⟩ ⟨wf, length, rest_le, account, frame⟩
    dsimp only at wf length rest_le account frame
    rcases wf with ⟨capacity, phase_valid, written⟩
    simp only [run_loop.body]
    cases phase with
    | Producer cursor support =>
      rcases phase_valid with ⟨cursor_le, used_zero, support_zero⟩
      by_cases exhausted : cursor = Slice.len rows
      · simp only [if_pos exhausted]
        have cursor_eq : cursor.val = rows.val.length := by simpa using congrArg UScalar.val exhausted
        cases support with
        | none =>
          have empty : rows.val.length = 0 := by have := support_zero.mp rfl; omega
          simp only [spec_ok]
          refine ⟨⟨⟨capacity, ?_, ?_⟩, length, rest_le, ?_, frame⟩, ?_⟩
          · simpa [PhaseValid, empty] using used_zero
          · exact written
          · simpa [spent, empty, cursor_eq] using account
          · simp [phaseRank]
        | some witness =>
          simp only [spec_ok]
          refine ⟨⟨⟨capacity, ?_, written⟩, length, rest_le, ?_, frame⟩, ?_⟩
          · exact ⟨by simp, UScalar.eq_of_val_eq (by simpa using used_zero)⟩
          · simpa [spent, cursor_eq] using account
          · simp [phaseRank]
      · simp only [exhausted, if_false]
        by_cases empty : rest = 0#usize
        · simp only [empty, if_pos, spec_ok]
          exact ⟨⟨capacity, ⟨cursor_le, used_zero, support_zero⟩, written⟩, length,
            Nat.le_refl _, by simpa [spent, charged, returnedState, empty] using account,
            ⟨pending_of_ne rows cursor cursor_le exhausted, rfl⟩, frame⟩
        · simp only [empty, if_false]
          have inside : cursor.val < rows.val.length := by
            have ne : cursor.val ≠ rows.val.length := by
              intro h; apply exhausted; exact UScalar.eq_of_val_eq h
            omega
          obtain ⟨rest', sub, rest_eq⟩ := decrement rest empty
          obtain ⟨next, add, next_eq⟩ := increment cursor (by have := rows.length_ineq; omega)
          rw [sub, slice_index rows cursor inside]
          simp only [bind_tc_ok, seed_transport, add, spec_ok]
          refine ⟨⟨⟨capacity, ?_, written⟩, length, by change rest'.val ≤ budget.val; omega, ?_, frame⟩, ?_⟩
          · exact ⟨by omega, used_zero, by simp; omega⟩
          · simp only [spent] at account ⊢; omega
          · simp only [phaseRank]; omega
    | Continuation cursor witness =>
      rcases phase_valid with ⟨cursor_le, equal⟩
      change used = cursor at equal
      subst used
      dsimp only at capacity written
      by_cases exhausted : cursor = Slice.len rows
      · simp only [if_pos exhausted, spec_ok]
        have cursor_eq : cursor.val = rows.val.length := by simpa using congrArg UScalar.val exhausted
        refine ⟨⟨⟨capacity, cursor_eq, written⟩, length, rest_le, ?_, frame⟩, ?_⟩
        · simp only [spent] at account ⊢; omega
        · simp [phaseRank]
      · simp only [exhausted, if_false]
        by_cases empty : rest = 0#usize
        · simp only [empty, if_pos, spec_ok]
          exact ⟨⟨capacity, ⟨cursor_le, rfl⟩, written⟩, length, Nat.le_refl _,
            by simpa [spent, charged, returnedState, empty] using account,
            ⟨pending_of_ne rows cursor cursor_le exhausted, rfl⟩, frame⟩
        · simp only [empty, if_false]
          by_cases full : cursor = Slice.len buffer
          · simp only [if_pos full]
            obtain ⟨cost, sub, cost_eq⟩ := spec_imp_exists
              (Std.Usize.sub_spec (x := budget) (y := rest) rest_le)
            rw [sub]
            simp only [bind_tc_ok, spec_ok]
            refine ⟨⟨capacity, ⟨cursor_le, rfl⟩, written⟩, length, ?_, ?_, ?_, frame⟩
            · simp only [charged]; scalar_tac
            · simp only [charged, returnedState, spent] at account ⊢; scalar_tac
            · exact ⟨pending_of_ne rows cursor cursor_le exhausted, congrArg UScalar.val full⟩
          · simp only [full, if_false]
            have inside : cursor.val < rows.val.length := by
              have ne : cursor.val ≠ rows.val.length := by
                intro h; apply exhausted; exact UScalar.eq_of_val_eq h
              omega
            have room : cursor.val < buffer.val.length := by
              have ne : cursor.val ≠ buffer.val.length := by
                intro h; apply full; exact UScalar.eq_of_val_eq h
              omega
            obtain ⟨rest', sub, rest_eq⟩ := decrement rest empty
            obtain ⟨next, add, next_eq⟩ := increment cursor (by have := rows.length_ineq; omega)
            obtain ⟨updated, update, rfl⟩ := spec_imp_exists
              (Slice.update_spec buffer cursor (evidence (rows.val[cursor.val]'inside).seed) room)
            rw [sub, slice_index rows cursor inside]
            simp only [bind_tc_ok, seed_continue, update, add, spec_ok]
            have size : (buffer.set cursor (evidence (rows.val[cursor.val]'inside).seed)).val.length =
                buffer.val.length := by simp [Slice.set, Slice.setAtNat]
            refine ⟨⟨⟨by rw [next_eq, size]; omega, ⟨by omega, rfl⟩, ?_⟩,
              size.trans length, by change rest'.val ≤ budget.val; omega, ?_, ?_⟩, ?_⟩
            · rw [next_eq]
              change (buffer.val.set cursor.val (evidence (rows.val[cursor.val]'inside).seed)).take
                (cursor.val + 1) = _
              rw [List.take_succ_eq_append_getElem (by simpa using room), List.take_set_of_le (Nat.le_refl _),
                List.getElem_set_self, List.take_succ_eq_append_getElem inside,
                List.map_append, written]
              rfl
            · simp only [spent] at account ⊢; omega
            · apply frame.trans
              refine ⟨by change cursor.val ≤ next.val; omega, ?_⟩
              change (buffer.val.set cursor.val _).drop next.val = buffer.val.drop next.val
              exact List.drop_set_of_lt (by omega)
            · simp only [phaseRank]; omega
    | Complete =>
      obtain ⟨cost, sub, cost_eq⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := budget) (y := rest) rest_le)
      rw [sub]
      simp only [bind_tc_ok, spec_ok]
      refine ⟨⟨capacity, phase_valid, written⟩, length, ?_, ?_, rfl, frame⟩
      · simp only [charged]; scalar_tac
      · simp only [charged, returnedState, spent] at account ⊢; scalar_tac
  · exact ⟨valid, rfl, remaining_le, rfl, PreservesOutput.refl _ _⟩

private theorem subtract_self (budget : Std.Usize) : budget - budget = ok 0#usize := by
  obtain ⟨cost, result, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := budget) (y := budget) (Nat.le_refl _))
  have zero : cost = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [zero] using result

theorem run_complete (rows : Slice Predecessor) (output : Slice Evidence)
    (used budget : Std.Usize) :
    run rows output ⟨.Complete, used⟩ budget =
      ok ((.Ok ⟨.Complete, 0#usize⟩, ⟨.Complete, used⟩), output) := by
  unfold run run_loop
  rw [loop.eq_1]
  simp [run_loop.body, subtract_self]

theorem run_pending_zero (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (pending : Pending rows state.phase) :
    run rows output state 0#usize = ok ((.Ok ⟨.Suspended, 0#usize⟩, state), output) := by
  rcases state with ⟨phase, used⟩
  cases phase with
  | Complete => exact False.elim pending
  | Producer cursor support | Continuation cursor witness =>
    have ne : cursor ≠ Slice.len rows := by
      intro same
      have value := congrArg UScalar.val same
      dsimp only [Pending] at pending
      change cursor.val = rows.val.length at value
      omega
    unfold run run_loop
    rw [loop.eq_1]
    simp [run_loop.body, ne]

/-- A capacity retry neither consumes fuel nor changes the blocked cursor or earlier writes. -/
theorem run_full (rows : Slice Predecessor) (output : Slice Evidence)
    (cursor : Std.Usize) (witness : Witness) (budget : Std.Usize)
    (pending : cursor.val < rows.val.length) (full : cursor = Slice.len output)
    (fuel : budget ≠ 0#usize) :
    run rows output ⟨.Continuation cursor witness, cursor⟩ budget =
      ok ((.Err (.OutputCapacity 0#usize), ⟨.Continuation cursor witness, cursor⟩), output) := by
  have ne : cursor ≠ Slice.len rows := by
    intro same
    have value := congrArg UScalar.val same
    change cursor.val = rows.val.length at value
    omega
  unfold run run_loop
  rw [loop.eq_1]
  simp! only [run_loop.body, if_neg ne, if_neg fuel, if_pos full, subtract_self, bind_tc_ok]

theorem initial_wellFormed (rows : Slice Predecessor) (output : Slice Evidence) :
    WellFormed rows output ⟨.Producer 0#usize none, 0#usize⟩ := by
  simp [WellFormed, PhaseValid]

theorem run_total (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (budget : Std.Usize) (valid : WellFormed rows output state) :
    ∃ out, run rows output state budget = ok ((out.1, returnedState out), out.2.2.2) ∧
      WellFormed rows out.2.2.2 (returnedState out) ∧
      out.2.2.2.val.length = output.val.length ∧
      (charged out.1).val ≤ budget.val ∧
      spent rows (returnedState out) = spent rows state + (charged out.1).val ∧
      Stopped rows out budget ∧
      PreservesOutput output state out.2.2.2 (returnedState out) := by
  obtain ⟨out, result, wf, length, bound, cost, stopped, frame⟩ :=
    run_loop_total rows output state budget budget valid (Nat.le_refl _)
  refine ⟨out, ?_, wf, length, bound, by omega, stopped, frame⟩
  rcases out with ⟨r, phase, used, buffer⟩
  simp [run, result, returnedState]

theorem pending_bounds (rows : Slice Predecessor) (state : evidence_query.State)
    (valid : PhaseValid rows state) (pending : Pending rows state.phase) :
    spent rows state < 2 * rows.val.length ∧ state.used.val < rows.val.length := by
  rcases state with ⟨phase, used⟩
  cases phase <;> simp only [PhaseValid, Pending, spent] at valid pending ⊢
  · rcases valid with ⟨_, zero, _⟩; omega
  · rcases valid with ⟨_, rfl⟩; omega

/-- Sufficient occurrence fuel and capacity yield the complete ordered answer. -/
theorem run_completes (rows : Slice Predecessor) (output : Slice Evidence)
    (state : evidence_query.State) (budget : Std.Usize) (valid : WellFormed rows output state)
    (capacity : rows.val.length ≤ output.val.length)
    (fuel : 2 * rows.val.length ≤ spent rows state + budget.val) :
    ∃ cost final buffer, run rows output state budget = ok ((.Ok ⟨.Complete, cost⟩, final), buffer) ∧
      final.phase = .Complete ∧ final.used.val = rows.val.length ∧
      buffer.val.take final.used.val = rows.val.map (fun p => evidence p.seed) ∧
      buffer.val.length = output.val.length ∧
      spent rows state + cost.val = 2 * rows.val.length ∧ cost.val ≤ budget.val ∧
      PreservesOutput output state buffer final := by
  obtain ⟨out, result, wf, length, bound, cost, stopped, frame⟩ := run_total rows output state budget valid
  rcases out with ⟨r, phase, used, buffer⟩
  dsimp only [returnedState] at result wf length bound cost stopped
  cases r with
  | Err error =>
    cases error
    have pending := pending_bounds rows _ wf.2.1 stopped.1
    have full := stopped.2
    change used.val = buffer.val.length at full
    dsimp only at pending
    omega
  | Ok report =>
    rcases report with ⟨status, charge⟩
    cases status with
    | Suspended =>
      have pending := pending_bounds rows _ wf.2.1 stopped.1
      have charged_budget := stopped.2
      change charge = budget at charged_budget
      simp only [charged] at cost
      rw [charged_budget] at cost
      omega
    | Complete =>
      change phase = .Complete at stopped
      subst phase
      have used_eq : used.val = rows.val.length := wf.2.1
      refine ⟨charge, ⟨.Complete, used⟩, buffer, result, rfl, used_eq, ?_, length, ?_, bound, frame⟩
      · simpa [used_eq] using wf.2.2
      · simpa [spent, returnedState, charged] using cost.symm

theorem complete_exact (rows : Slice Predecessor) (buffer : Slice Evidence)
    (state : evidence_query.State) (valid : WellFormed rows buffer state)
    (complete : state.phase = .Complete) :
    state.used.val = rows.val.length ∧
      buffer.val.take state.used.val = rows.val.map (fun p => evidence p.seed) := by
  have count : state.used.val = rows.val.length := by
    have phase := valid.2.1
    simpa [PhaseValid, complete] using phase
  exact ⟨count, by simpa [count] using valid.2.2⟩

/-- Codes are actual returned occurrences; both merged origins remain covered. -/
def completedPresentation (rows : Slice Predecessor) (buffer : Slice Evidence)
    (state : evidence_query.State) (valid : WellFormed rows buffer state)
    (complete : state.phase = .Complete) (covered : Covered rows.val false false) :
    MinervaOrder.FinitePresentation {e // e ∈ buffer.val.take state.used.val} Evidence where
  occurrences := (buffer.val.take state.used.val).attach
  decode e := e.val
  cover e := by
    have exact_output := (complete_exact rows buffer state valid complete).2
    have onto : ∃ seed, evidence seed = e := by
      rcases e with ⟨witness, contribution⟩
      cases witness
      cases contribution
      · exact ⟨.Left, rfl⟩
      · exact ⟨.Right, rfl⟩
    obtain ⟨seed, rfl⟩ := onto
    obtain ⟨p, _, hp⟩ := (presentation rows covered).cover seed
    have mem : evidence seed ∈ buffer.val.take state.used.val := by
      rw [exact_output]
      exact List.mem_map.mpr ⟨p.val, p.property, congrArg evidence hp⟩
    exact ⟨⟨evidence seed, mem⟩, List.mem_attach _ _, rfl⟩

def admittedCompletedPresentation (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (buffer : Slice Evidence) (state : evidence_query.State)
    (valid : WellFormed rows buffer state) (complete : state.phase = .Complete) :
    MinervaOrder.FinitePresentation {e // e ∈ buffer.val.take state.used.val} Evidence :=
  completedPresentation rows buffer state valid complete (admitted_of_returned rows rowBudget accepted).2

end EvidenceQuery

/-- info: 'EvidenceQuery.evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.evidence

/-- info: 'EvidenceQuery.PhaseValid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.PhaseValid

/-- info: 'EvidenceQuery.WellFormed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.WellFormed

/-- info: 'EvidenceQuery.spent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.spent

/-- info: 'EvidenceQuery.LoopOutput' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.LoopOutput

/-- info: 'EvidenceQuery.returnedState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.returnedState

/-- info: 'EvidenceQuery.charged' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.charged

/-- info: 'EvidenceQuery.Pending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Pending

/-- info: 'EvidenceQuery.Stopped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Stopped

/-- info: 'EvidenceQuery.run_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_loop_total

/-- info: 'EvidenceQuery.initial_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.initial_wellFormed

/-- info: 'EvidenceQuery.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_total

/-- info: 'EvidenceQuery.pending_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.pending_bounds

/-- info: 'EvidenceQuery.run_completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_completes

/-- info: 'EvidenceQuery.complete_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.complete_exact

/-- info: 'EvidenceQuery.completedPresentation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.completedPresentation

/-- info: 'EvidenceQuery.admittedCompletedPresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.admittedCompletedPresentation

/-- info: 'EvidenceQuery.PreservesOutput' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.PreservesOutput

/-- info: 'EvidenceQuery.PreservesOutput.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.PreservesOutput.refl

/-- info: 'EvidenceQuery.PreservesOutput.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.PreservesOutput.trans

/-- info: 'EvidenceQuery.run_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_complete

/-- info: 'EvidenceQuery.run_pending_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_pending_zero

/-- info: 'EvidenceQuery.run_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.run_full
