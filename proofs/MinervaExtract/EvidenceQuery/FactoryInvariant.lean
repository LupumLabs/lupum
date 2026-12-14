import EvidenceQuery.FactoryPoll
import EvidenceQuery.FactoryWork

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std Result WP evidence_query
open MinervaExtract.ResultModel

def TokenValid (requests : Slice factory.Request) (token : factory.Token) : Prop :=
  ∃ inside : token.position.val < requests.val.length,
    token.witness = requests.val[token.position.val].witness

/-- Private phases retain the originating request and any pending row selection. -/
def PhaseValid (rows : Slice Predecessor) (requests : Slice factory.Request) :
    factory.Phase → Prop
  | .Producer cursor => cursor.val ≤ requests.val.length
  | .Factory token remaining => ∃ inside : token.position.val < requests.val.length,
      token.witness = requests.val[token.position.val].witness ∧
      remaining.val ≤ requests.val[token.position.val].preparation.val
  | .Child token cursor => TokenValid requests token ∧ cursor.val ≤ rows.val.length
  | .Insert token cursor evidence => TokenValid requests token ∧
      ∃ inside : cursor.val < rows.val.length,
        factory.Token.select token rows.val[cursor.val].seed = ok (some evidence)
  | .Retire token => TokenValid requests token
  | .Complete => True

def WellFormed (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) : Prop :=
  config.1.used.val ≤ config.2.val.length ∧ PhaseValid rows requests config.1.phase

def initial : factory.State := ⟨.Producer 0#usize, 0#usize⟩

theorem initial_wellFormed (rows : Slice Predecessor) (requests : Slice factory.Request)
    (output : Slice factory.Occurrence) : WellFormed rows requests (initial, output) := by
  simp [WellFormed, initial, PhaseValid]

private theorem slice_index {α : Type} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨_, returned, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s i h)
  exact returned

private theorem increment (i : Std.Usize) (bound : i.val < Usize.max) :
    ∃ next, i + 1#usize = ok next ∧ next.val = i.val + 1 := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨next, run, by simpa using value⟩

private theorem select_total (token : factory.Token) (seed : Seed) :
    ∃ selected, factory.Token.select token seed = ok selected := by
  cases witness : token.witness <;> cases seed <;>
    simp [factory.Token.select, Seed.origin, witness]

/-- Each charged transition returns, preserves its invariants, and decreases the rank of remaining work. -/
theorem advance_total (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : WellFormed rows requests config)
    (running : (machine rows requests).classify config = none) :
    ∃ label next, (machine rows requests).step config = ok (label, next) ∧
      WellFormed rows requests next ∧ next.2.val.length = config.2.val.length ∧
      WorkLess rows requests next.1 config.1 := by
  rcases config with ⟨⟨phase, used⟩, output⟩
  rcases valid with ⟨capacity, valid⟩
  dsimp only at capacity valid
  simp only [machine, classification] at running
  simp only [machine]
  cases phase with
  | Producer cursor =>
    by_cases exhausted : cursor = Slice.len requests
    · refine ⟨.Complete, (⟨.Complete, used⟩, output), ?_, ⟨capacity, trivial⟩, rfl, ?_⟩
      · simp [factory.advance, exhausted]
      · simp [WorkLess, InvImage, workRank, exhausted]
    · have inside : cursor.val < requests.val.length := by
        have ne : cursor.val ≠ requests.val.length := fun h => exhausted (UScalar.eq_of_val_eq h)
        change cursor.val ≤ requests.val.length at valid
        omega
      refine ⟨.Start, (⟨.Factory ⟨cursor, requests.val[cursor.val].witness⟩
        requests.val[cursor.val].preparation, used⟩, output), ?_, ?_, rfl, ?_⟩
      · simp [factory.advance, exhausted, slice_index requests cursor inside]
      · exact ⟨capacity, inside, rfl, Nat.le_refl _⟩
      · simp [WorkLess, InvImage, workRank]
  | Factory token remaining =>
    obtain ⟨inside, same, prepared⟩ := valid
    by_cases ready : remaining = 0#usize
    · refine ⟨.Built, (⟨.Child token 0#usize, used⟩, output), ?_, ?_, rfl, ?_⟩
      · simp [factory.advance, ready]
      · exact ⟨capacity, ⟨inside, same⟩, Nat.zero_le _⟩
      · simp [WorkLess, InvImage, workRank]
    · have positive : remaining.val ≠ 0 := by
        intro h; apply ready; exact UScalar.eq_of_val_eq (by simpa using h)
      obtain ⟨next, sub, value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
      refine ⟨.Prepare, (⟨.Factory token next, used⟩, output), ?_, ?_, rfl, ?_⟩
      · simp [factory.advance, ready, sub]
      · exact ⟨capacity, inside, same, by scalar_tac⟩
      · simp only [WorkLess, InvImage, workRank, Prod.lex_def]; scalar_tac
  | Child token cursor =>
    obtain ⟨tokenValid, cursorBound⟩ := valid
    by_cases exhausted : cursor = Slice.len rows
    · refine ⟨.Exhausted, (⟨.Retire token, used⟩, output), ?_, ⟨capacity, tokenValid⟩, rfl, ?_⟩
      · simp [factory.advance, exhausted]
      · simp [WorkLess, InvImage, workRank]
    · have inside : cursor.val < rows.val.length := by
        have ne : cursor.val ≠ rows.val.length := fun h => exhausted (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨selected, selection⟩ := select_total token rows.val[cursor.val].seed
      cases selected with
      | none =>
        obtain ⟨next, add, value⟩ := increment cursor (by have := rows.length_ineq; omega)
        refine ⟨.Scan, (⟨.Child token next, used⟩, output), ?_, ?_, rfl, ?_⟩
        · simp [factory.advance, exhausted, slice_index rows cursor inside, selection, add]
        · exact ⟨capacity, tokenValid, by omega⟩
        · simp only [WorkLess, InvImage, workRank, Prod.lex_def, Nat.lt_irrefl, false_or, true_and]
          omega
      | some evidence =>
        refine ⟨.Scan, (⟨.Insert token cursor evidence, used⟩, output), ?_, ?_, rfl, ?_⟩
        · simp [factory.advance, exhausted, slice_index rows cursor inside, selection]
        · exact ⟨capacity, tokenValid, inside, selection⟩
        · simp only [WorkLess, InvImage, workRank, Prod.lex_def, Nat.lt_irrefl, false_or, true_and]
          omega
  | Insert token cursor evidence =>
    obtain ⟨tokenValid, inside, selection⟩ := valid
    have room : used.val < output.val.length := by
      have ne : used.val ≠ output.val.length := by intro h; simp [h] at running
      omega
    obtain ⟨count, addCount, countValue⟩ := increment used (by have := output.length_ineq; omega)
    obtain ⟨next, addCursor, cursorValue⟩ := increment cursor (by have := rows.length_ineq; omega)
    obtain ⟨buffer, update, rfl⟩ := spec_imp_exists
      (Slice.update_spec output used (⟨token.position, evidence⟩ : factory.Occurrence) room)
    have length : (output.set used (⟨token.position, evidence⟩ : factory.Occurrence)).val.length =
        output.val.length := by simp [Slice.set, Slice.setAtNat]
    refine ⟨.Insert, (⟨.Child token next, count⟩,
      output.set used (⟨token.position, evidence⟩ : factory.Occurrence)), ?_, ?_, length, ?_⟩
    · simp [factory.advance, update, addCount, addCursor]
    · exact ⟨by change count.val ≤ (output.set used _).val.length; rw [length]; omega,
        tokenValid, by omega⟩
    · simp only [WorkLess, InvImage, workRank, Prod.lex_def, Nat.lt_irrefl, false_or, true_and]
      omega
  | Retire token =>
    obtain ⟨inside, same⟩ := valid
    obtain ⟨next, add, value⟩ := increment token.position (by have := requests.length_ineq; omega)
    refine ⟨.Retire, (⟨.Producer next, used⟩, output), ?_, ?_, rfl, ?_⟩
    · simp [factory.advance, add]
    · exact ⟨capacity, by change next.val ≤ requests.val.length; omega⟩
    · simp only [WorkLess, InvImage, workRank, Prod.lex_def, Nat.lt_irrefl]
      omega
  | Complete => contradiction

theorem poll_total (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : WellFormed rows requests config) (fuel : Nat) :
    ∃ out, Poll.run (machine rows requests) fuel config = ok out ∧
      WellFormed rows requests out.state ∧ out.state.2.val.length = config.2.val.length ∧
      out.status = classification out.state.1 out.state.2.val.length ∧
      out.trace.length ≤ fuel ∧ (out.status = none → out.trace.length = fuel) := by
  obtain ⟨out, returned, ⟨valid, length⟩, status, charge, paused⟩ := Poll.run_total
    (machine rows requests)
    (fun next => WellFormed rows requests next ∧ next.2.val.length = config.2.val.length)
    (by
      intro state valid running
      obtain ⟨label, next, step, wf, length, _⟩ := advance_total rows requests state valid.1 running
      exact ⟨label, next, step, wf, length.trans valid.2⟩) fuel config ⟨valid, rfl⟩
  exact ⟨out, returned, valid, length, status, charge, paused⟩

def charged (result : core.result.Result factory.Report factory.Refusal) : Std.Usize :=
  match result with
  | .Ok report => report.charged
  | .Err (.OutputCapacity charge) => charge

def status (result : core.result.Result factory.Report factory.Refusal) : Option factory.Stop :=
  match result with
  | .Ok report => match report.status with
    | .Suspended => none
    | .Complete => some .Complete
  | .Err _ => some .OutputCapacity

theorem run_total (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (valid : WellFormed rows requests config) (budget : Std.Usize) :
    ∃ result final buffer, factory.run rows requests config.2 config.1 budget =
      ok ((result, final), buffer) ∧ WellFormed rows requests (final, buffer) ∧
      buffer.val.length = config.2.val.length ∧ (charged result).val ≤ budget.val ∧
      status result = classification final buffer.val.length ∧
      (status result = none → charged result = budget) := by
  obtain ⟨out, returned, wf, length, stopped, bound, paused⟩ :=
    poll_total rows requests config valid budget.val
  obtain ⟨charge, source, value, chargeBound, chargedAll⟩ :=
    run_returned rows requests config budget out returned
  refine ⟨report out.status charge, out.state.1, out.state.2, source, wf, length, ?_⟩
  cases observation : out.status with
  | none => simpa [report, status, charged, observation] using
      And.intro chargeBound (And.intro (observation.symm.trans stopped)
        (fun (_ : True) => chargedAll observation))
  | some stop =>
    cases stop <;> simp [report, status, charged, observation, chargeBound, ← stopped]

end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.TokenValid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.TokenValid

/-- info: 'EvidenceQuery.Factory.PhaseValid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.PhaseValid

/-- info: 'EvidenceQuery.Factory.WellFormed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.WellFormed

/-- info: 'EvidenceQuery.Factory.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.initial

/-- info: 'EvidenceQuery.Factory.initial_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.initial_wellFormed

/-- info: 'EvidenceQuery.Factory.advance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.advance_total

/-- info: 'EvidenceQuery.Factory.poll_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.poll_total

/-- info: 'EvidenceQuery.Factory.charged' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.charged

/-- info: 'EvidenceQuery.Factory.status' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.status

/-- info: 'EvidenceQuery.Factory.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_total
