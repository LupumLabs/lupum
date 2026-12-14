import EvidenceQuery.Funs
import ResultModel.Poll

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std Result ControlFlow WP evidence_query
open MinervaExtract.ResultModel

abbrev Configuration := factory.State × Slice factory.Occurrence

def classification (state : factory.State) (capacity : Nat) : Option factory.Stop :=
  match state.phase with
  | .Complete => some .Complete
  | .Insert _ _ _ => if state.used.val = capacity then some .OutputCapacity else none
  | _ => none

theorem classify_eq (state : factory.State) (capacity : Std.Usize) :
    factory.classify state capacity = ok (classification state capacity.val) := by
  cases phase : state.phase <;> simp [factory.classify, classification, phase]
  have same : state.used = capacity ↔ state.used.val = capacity.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  split <;> simp_all

/-- The transition is the actual generated function, including its returned buffer. -/
def machine (rows : Slice Predecessor) (requests : Slice factory.Request) :
    Poll.Machine Configuration factory.Stop factory.Action where
  classify config := classification config.1 config.2.val.length
  step config := do
    let ((label, state), buffer) ← factory.advance rows requests config.2 config.1
    ok (label, state, buffer)

def report (status : Option factory.Stop) (charge : Std.Usize) :
    core.result.Result factory.Report factory.Refusal :=
  match status with
  | none => .Ok ⟨.Suspended, charge⟩
  | some .Complete => .Ok ⟨.Complete, charge⟩
  | some .OutputCapacity => .Err (.OutputCapacity charge)

/-- Only the ghost trace is erased; the returned state and storage remain exact. -/
def erase (prior : Nat) (out : Poll.Checkpoint Configuration factory.Stop factory.Action) :
    Result ((core.result.Result factory.Report factory.Refusal) × factory.State ×
      Slice factory.Occurrence) := do
  let charge ← UScalar.tryMk .Usize (prior + out.trace.length)
  ok (report out.status charge, out.state.1, out.state.2)

private theorem try_mk_value (value : Std.Usize) :
    UScalar.tryMk .Usize value.val = ok value := by
  simp only [UScalar.tryMk, UScalar.tryMkOpt]
  have bound : value.val < 2 ^ UScalarTy.Usize.numBits := value.hmax
  simp only [UScalar.check_bounds, decide_eq_true_eq, bound, _root_.dite_true, Result.ofOption]
  congr

private theorem decrement (remaining : Std.Usize) (positive : remaining ≠ 0#usize) :
    ∃ next, remaining - 1#usize = ok next ∧ next.val + 1 = remaining.val := by
  have pos : remaining.val ≠ 0 := by
    intro h; apply positive; exact UScalar.eq_of_val_eq (by simpa using h)
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
  exact ⟨next, run, by scalar_tac⟩

theorem run_loop_eq (rows : Slice Predecessor) (requests : Slice factory.Request)
    (buffer : Slice factory.Occurrence) (state : factory.State) (budget remaining : Std.Usize)
    (bound : remaining.val ≤ budget.val) :
    factory.run_loop rows requests buffer state budget remaining = (do
      let out ← Poll.run (machine rows requests) remaining.val (state, buffer)
      erase (budget.val - remaining.val) out) := by
  cases stopped : classification state buffer.val.length with
  | some stop =>
    obtain ⟨cost, sub, value⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := budget) (y := remaining) bound)
    have costValue : cost.val = budget.val - remaining.val := by simpa using value.1
    have terminal : (machine rows requests).classify (state, buffer) = some stop := stopped
    rw [Poll.run_stopped _ _ _ terminal]
    rw [factory.run_loop, loop.eq_1]
    cases stop <;> simp [factory.run_loop.body, classify_eq, stopped, sub,
      erase, ← costValue, try_mk_value, report]
  | none =>
    by_cases empty : remaining = 0#usize
    · subst remaining
      rw [factory.run_loop, loop.eq_1]
      simp [factory.run_loop.body, classify_eq, stopped, Poll.run_zero, machine,
        erase, try_mk_value, report]
    · obtain ⟨next, sub, value⟩ := decrement remaining empty
      have body : factory.run_loop.body rows requests budget buffer state remaining = (do
          let ((_, after), output) ← factory.advance rows requests buffer state
          ok (cont (output, after, next))) := by
        simp [factory.run_loop.body, classify_eq, stopped, empty, sub]
      have fuel : remaining.val = next.val + 1 := value.symm
      have offset : budget.val - next.val = budget.val - remaining.val + 1 := by omega
      rw [factory.run_loop, loop.eq_1]
      simp only [body]
      have recurrence : Poll.run (machine rows requests) remaining.val (state, buffer) = (do
          let ((label, after), output) ← factory.advance rows requests buffer state
          let out ← Poll.run (machine rows requests) next.val (after, output)
          ok (out.prepend label)) := by
        rw [fuel]
        simp! only [Poll.run, machine, stopped, bind_assoc, bind_tc_ok, bind_eq_iff]
        rintro ⟨⟨label, after⟩, output⟩ _
        trivial
      rw [recurrence]
      simp only [bind_assoc]
      cases step : factory.advance rows requests buffer state with
      | fail _ => simp!
      | div => simp!
      | ok pair =>
        rcases pair with ⟨⟨label, after⟩, output⟩
        simp! only [bind_tc_ok]
        change factory.run_loop rows requests output after budget next = _
        rw [run_loop_eq rows requests output after budget next (by omega)]
        simp only [bind_assoc]
        cases call : Poll.run (machine rows requests) next.val (after, output) with
        | fail _ => rfl
        | div => rfl
        | ok out =>
          simp only [bind_tc_ok, erase, Poll.Checkpoint.prepend, List.length_cons, offset]
          rw [Nat.add_assoc, Nat.add_comm 1]
termination_by remaining.val

theorem run_eq (rows : Slice Predecessor) (requests : Slice factory.Request)
    (buffer : Slice factory.Occurrence) (state : factory.State) (budget : Std.Usize) :
    factory.run rows requests buffer state budget = (do
      let out ← Poll.run (machine rows requests) budget.val (state, buffer)
      let (result, final, output) ← erase 0 out
      ok ((result, final), output)) := by
  simp only [factory.run, run_loop_eq rows requests buffer state budget budget (Nat.le_refl _),
    Nat.sub_self, bind_assoc]

theorem erase_total (prior : Nat)
    (out : Poll.Checkpoint Configuration factory.Stop factory.Action) (limit : Std.Usize)
    (bound : prior + out.trace.length ≤ limit.val) :
    ∃ charge, erase prior out = ok (report out.status charge, out.state.1, out.state.2) ∧
      charge.val = prior + out.trace.length := by
  let charge : Std.Usize := UScalar.ofNatCore (prior + out.trace.length)
    (Nat.lt_of_le_of_lt bound limit.hmax)
  have value : charge.val = prior + out.trace.length := rfl
  refine ⟨charge, ?_, value⟩
  simp only [erase, ← value, try_mk_value, bind_tc_ok]

/-- The source report charges exactly the ghost trace and returns its entire configuration. -/
theorem run_returned (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (budget : Std.Usize)
    (out : Poll.Checkpoint Configuration factory.Stop factory.Action)
    (returned : Poll.run (machine rows requests) budget.val config = ok out) :
    ∃ charge, factory.run rows requests config.2 config.1 budget =
      ok ((report out.status charge, out.state.1), out.state.2) ∧
      charge.val = out.trace.length ∧ charge.val ≤ budget.val ∧
      (out.status = none → charge = budget) := by
  obtain ⟨_, bound, paused⟩ := Poll.run_returned _ _ _ _ returned
  obtain ⟨charge, erased, value⟩ := erase_total 0 out budget (by simpa using bound)
  simp only [Nat.zero_add] at value
  refine ⟨charge, ?_, value, by simpa [value] using bound, ?_⟩
  · simp! only [run_eq, returned, bind_tc_ok, erased]
  · intro suspended
    exact UScalar.eq_of_val_eq (value.trans (paused suspended))

/-- Splitting work preserves every transition and the complete source result. -/
theorem run_split_eq (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (first second total : Std.Usize)
    (sum : total.val = first.val + second.val) :
    factory.run rows requests config.2 config.1 total = (do
      let checkpoint ← Poll.run (machine rows requests) first.val config
      let out ← Poll.resume (machine rows requests) second.val checkpoint
      let (result, final, output) ← erase 0 out
      ok ((result, final), output)) := by
  rw [run_eq, sum, Poll.run_add]
  simp only [bind_assoc]

theorem run_stopped (rows : Slice Predecessor) (requests : Slice factory.Request)
    (config : Configuration) (stop : factory.Stop) (budget : Std.Usize)
    (stopped : classification config.1 config.2.val.length = some stop) :
    factory.run rows requests config.2 config.1 budget =
      ok ((report (some stop) 0#usize, config.1), config.2) := by
  have terminal : (machine rows requests).classify config = some stop := stopped
  have zero : UScalar.tryMk .Usize 0 = ok 0#usize := by simpa using try_mk_value (0#usize)
  simp! only [run_eq, Poll.run_stopped _ _ _ terminal, bind_tc_ok, erase, List.length_nil,
    Nat.add_zero, zero]

end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.Configuration' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.Configuration

/-- info: 'EvidenceQuery.Factory.classification' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.classification

/-- info: 'EvidenceQuery.Factory.classify_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.classify_eq

/-- info: 'EvidenceQuery.Factory.machine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.machine

/-- info: 'EvidenceQuery.Factory.report' does not depend on any axioms -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.report

/-- info: 'EvidenceQuery.Factory.erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.erase

/-- info: 'EvidenceQuery.Factory.run_loop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_loop_eq

/-- info: 'EvidenceQuery.Factory.run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_eq

/-- info: 'EvidenceQuery.Factory.erase_total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.erase_total

/-- info: 'EvidenceQuery.Factory.run_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_returned

/-- info: 'EvidenceQuery.Factory.run_split_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_split_eq

/-- info: 'EvidenceQuery.Factory.run_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.run_stopped
