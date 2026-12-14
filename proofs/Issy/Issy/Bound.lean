import Issy.Replay
import Vav.RecordBinding
import Vav.RecordConstruction
import Vav.RecordContinuation

/-! The Boolean witness, dependent record, and continuation share the actual generated return. -/

namespace Issy.Bound

open Aeneas Aeneas.Std Result vav_core Vav Vav.Indexed Vav.Observation
open MinervaExtract.ResultModel

private def lengths : assignment.Lengths := ⟨0#usize, 1#usize⟩

private def declaration : assignment.Declaration :=
  ⟨⟨Subject.lowered, alloc.vec.Vec.deref Subject.bytes⟩, 1#usize, lengths⟩

private def packet : assignment.Quotation := ⟨Subject.quotation, 1#usize, lengths⟩

private theorem assignment_admitted :
    admit_assignment declaration.condition lengths = ok (.Ok declaration) :=
  (AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

private theorem assignment_quoted : quote_assignment Subject.quotation lengths = ok (.Ok packet) :=
  (RecordBinding.quotation_return Subject.quotation lengths declaration assignment_admitted).1

private theorem assignment_realized :
    AssignmentRealization.Realizes Subject.quotation.source.body ⟨2, by decide⟩ declaration :=
  Quotation.realizes Subject.lowered Subject.bytes Subject.quotation ⟨2, by decide⟩ rfl
    (by change 1 < 2; decide) Subject.quotation_constructed _ rfl lengths declaration
    assignment_admitted

private def body : record.Body := ⟨2#usize, .First, 1#usize, 1#usize⟩

private theorem body_constructed : first_record 2#usize = ok (.Ok body) := by
  simp [first_record, record.Body.first, record.Body.bounded, record.Body.check,
    record.MAX_BODY_NODES, record.MAX_BODY_DEPTH, body,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem body_checked : RecordSource.Checked body (.first : Entry 2) :=
  ⟨rfl, .first, rfl, rfl, by decide, by decide, by decide⟩

def program : record.Program := ⟨packet, body⟩

private theorem program_admitted : admit_record packet body = ok (.Ok program) :=
  (RecordBinding.admit_iff _ _ _).mpr ⟨rfl, rfl⟩

inductive Error where
  | encoding : check.EncodingError → Error
  | assignment : assignment.Error → Error
  | record : record.Error → Error
  | continuation : record.continuation.ScopeError → Error

def prepare : Dependent.Computation record.Program Error :=
  Dependent.chain (Dependent.mapError Error.encoding
    (quote_encoding Subject.lowered Subject.bytes)) (fun condition =>
    Dependent.chain (Dependent.mapError Error.assignment (quote_assignment condition lengths))
      (fun assignment =>
        Dependent.chain (Dependent.mapError Error.record (first_record 2#usize))
          (fun body => Dependent.mapError Error.record (admit_record assignment body))))

theorem prepare_return : prepare = ok (.Ok program) := by
  simp only [prepare, Subject.quotation_constructed, assignment_quoted, body_constructed,
    program_admitted, Dependent.mapError, Dependent.chain]

def run (first : Bool) (captures : Slice Bool) :
    Dependent.Computation (record.Record Bool) Error :=
  Dependent.chain prepare (fun program =>
    Dependent.mapError Error.record (bind_boolean_record program first captures))

def expectedRecord (first second : Bool) : record.Record Bool :=
  ⟨first, body, Subject.captures second, second, if second then 1#usize else 0#usize⟩

theorem bind_return (first second : Bool) :
    bind_boolean_record program first (Subject.captures second) = ok (.Ok (expectedRecord first second)) := by
  rw [RecordBinding.bind_boolean_eq]
  have bound := RecordBinding.bind_return program declaration rfl assignment_realized first first
    (second, ()) (Subject.captures second) (Subject.captures_agree second)
  have code := SubstitutionExecution.realized_code assignment_realized Subject.indexed
    (.parameter 1#usize (by decide))
  rw [code] at bound
  exact bound

theorem run_return (first second : Bool) :
    run first (Subject.captures second) = ok (.Ok (expectedRecord first second)) := by
  simp only [run, prepare_return, Dependent.chain, bind_return, Dependent.mapError]

theorem run_refusal (first : Bool) (captures : Slice Bool) (count : captures.val.length ≠ 1) :
    run first captures = ok (.Err (.record .Captures)) := by
  have refused := RecordBinding.bind_captures program first first captures count
  simp only [run, prepare_return, Dependent.chain, RecordBinding.bind_boolean_eq,
    refused, Dependent.mapError]

private theorem one_capture (captures : Slice Bool) (count : captures.val.length = 1) :
    ∃ second, captures = Subject.captures second := by
  rcases captures with ⟨values, bound⟩
  change values.length = 1 at count
  cases values with
  | nil => simp at count
  | cons second rest =>
      cases rest with
      | nil => exact ⟨second, rfl⟩
      | cons _ _ => simp only [List.length_cons] at count; omega

theorem run_total (first : Bool) (captures : Slice Bool) :
    ∃ returned, run first captures = ok returned := by
  by_cases count : captures.val.length = 1
  · obtain ⟨second, rfl⟩ := one_capture captures count
    exact ⟨_, run_return first second⟩
  · exact ⟨_, run_refusal first captures count⟩

theorem get_expected (first second : Bool) (index : Usize) :
    get_record (expectedRecord first second) index =
      if index.val < (expectedRecord first second).length.val then ok (some (index.val == 0)) else ok none := by
  by_cases inside : index.val < (expectedRecord first second).length.val
  · rw [if_pos inside]
    exact RecordSource.get (expectedRecord first second) body_checked (second, ())
      (Subject.captures_agree second) index inside
  · rw [if_neg inside]
    exact RecordSource.get_outside _ _ (Nat.le_of_not_lt inside)

/-- The complete package retains its witness even when the dependent vector is empty. -/
structure Valid (first second : Bool) (returned : record.Record Bool) : Prop where
  witness : returned.witness = first
  body : returned.body = body
  captures : returned.captures = Subject.captures second
  label : returned.label = second
  length : returned.length = if second then 1#usize else 0#usize
  entries : ∀ index : Usize, get_record returned index =
    if index.val < returned.length.val then ok (some (index.val == 0)) else ok none

theorem expected_valid (first second : Bool) : Valid first second (expectedRecord first second) :=
  ⟨rfl, rfl, rfl, rfl, rfl, get_expected first second⟩

def certified (first second : Bool) :
    Dependent.Computation {returned // Valid first second returned} Error :=
  Dependent.certify (Valid first second) (run first (Subject.captures second))
    (fun returned accepted => by
      rw [run_return] at accepted
      cases accepted
      exact expected_valid first second)

theorem certified_erases (first second : Bool) :
    Dependent.chain (certified first second) (fun returned => ok (.Ok returned.val)) =
      run first (Subject.captures second) :=
  Dependent.certify_erases _ _ _

def consumer : record.continuation.Continuation := ⟨false, Subject.quotation⟩

theorem consumer_admitted :
    admit_record_continuation false Subject.quotation = ok (.Ok consumer) :=
  (RecordContinuation.admit_iff _ _ _).mpr ⟨rfl, rfl⟩

private theorem consumer_realized :
    RecordContinuation.Realizes consumer ⟨false, Subject.indexed⟩ :=
  ⟨rfl, rfl, .parameter 1#usize (by decide), Subject.quotation_constructed⟩

theorem consumer_return (first second : Bool) :
    apply_record_continuation consumer (expectedRecord first second) = ok second := by
  have applied := RecordContinuation.apply consumer ⟨false, Subject.indexed⟩ consumer_realized
    (expectedRecord first second) .first body_checked (second, ()) (Subject.captures_agree second)
  cases second <;> exact applied

def prepareConsumer : Dependent.Computation record.continuation.Continuation Error :=
  Dependent.chain
    (Dependent.mapError Error.encoding (quote_encoding Subject.lowered Subject.bytes))
    (fun quotation => Dependent.mapError Error.continuation
      (admit_record_continuation false quotation))

theorem prepare_consumer_return : prepareConsumer = ok (.Ok consumer) := by
  simp only [prepareConsumer, Subject.quotation_constructed, consumer_admitted,
    Dependent.mapError, Dependent.chain]

/-- Selection borrows the returned record; the complete package remains available. -/
def continued (first : Bool) (captures : Slice Bool) :
    Dependent.Computation (record.Record Bool × Bool) Error :=
  Dependent.chain prepareConsumer (fun consumer =>
    Dependent.chain (run first captures) (fun returned => do
      let selected ← apply_record_continuation consumer returned
      ok (.Ok (returned, selected))))

theorem continued_return (first second : Bool) :
    continued first (Subject.captures second) = ok (.Ok (expectedRecord first second, second)) := by
  simp only [continued, prepare_consumer_return, run_return, Dependent.chain,
    consumer_return, bind_tc_ok]

theorem continued_refusal (first : Bool) (captures : Slice Bool) (count : captures.val.length ≠ 1) :
    continued first captures = ok (.Err (.record .Captures)) := by
  simp only [continued, prepare_consumer_return, run_refusal first captures count, Dependent.chain]

theorem continued_total (first : Bool) (captures : Slice Bool) :
    ∃ returned, continued first captures = ok returned := by
  by_cases count : captures.val.length = 1
  · obtain ⟨second, rfl⟩ := one_capture captures count
    exact ⟨_, continued_return first second⟩
  · exact ⟨_, continued_refusal first captures count⟩

theorem continued_erases_binding (first : Bool) (captures : Slice Bool) :
    Dependent.chain (continued first captures) (fun returned => ok (.Ok returned.1)) =
      run first captures := by
  by_cases count : captures.val.length = 1
  · obtain ⟨second, rfl⟩ := one_capture captures count
    simp only [continued_return, run_return, Dependent.chain]
  · simp only [continued_refusal first captures count, run_refusal first captures count,
      Dependent.chain]

def continuedCertified (first second : Bool) :
    Dependent.Computation {returned : record.Record Bool × Bool //
      Valid first second returned.1 ∧ returned.2 = second} Error :=
  Dependent.certify (fun returned => Valid first second returned.1 ∧ returned.2 = second)
    (continued first (Subject.captures second)) (fun returned accepted => by
      rw [continued_return] at accepted
      cases accepted
      exact ⟨expected_valid first second, rfl⟩)

theorem continued_certified_erases (first second : Bool) :
    Dependent.chain (continuedCertified first second) (fun returned => ok (.Ok returned.val)) =
      continued first (Subject.captures second) :=
  Dependent.certify_erases _ _ _

theorem checked_return (candidate : Replay.Certificate) (checked : Replay.Checked candidate)
    (first second : Bool) (returned : record.Record Bool × Bool)
    (accepted : continued first (Subject.captures second) = ok (.Ok returned)) :
    Valid first second returned.1 ∧ returned.2 = candidate.outcomes.get first second := by
  rw [continued_return] at accepted
  cases accepted
  exact ⟨expected_valid first second, (checked.complete first second).symm⟩

theorem empty_witnesses_remain_distinct : expectedRecord false false ≠ expectedRecord true false := by
  intro same
  have witnesses := congrArg record.Record.witness same
  cases witnesses

end Issy.Bound

/-- info: 'Issy.Bound.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.program

/-- info: 'Issy.Bound.Error' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bound.Error

/-- info: 'Issy.Bound.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.prepare

/-- info: 'Issy.Bound.prepare_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.prepare_return

/-- info: 'Issy.Bound.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.run

/-- info: 'Issy.Bound.expectedRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.expectedRecord

/-- info: 'Issy.Bound.bind_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.bind_return

/-- info: 'Issy.Bound.run_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.run_return

/-- info: 'Issy.Bound.run_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.run_refusal

/-- info: 'Issy.Bound.run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.run_total

/-- info: 'Issy.Bound.get_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.get_expected

/-- info: 'Issy.Bound.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.Valid

/-- info: 'Issy.Bound.expected_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.expected_valid

/-- info: 'Issy.Bound.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.certified

/-- info: 'Issy.Bound.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.certified_erases

/-- info: 'Issy.Bound.consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.consumer

/-- info: 'Issy.Bound.consumer_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.consumer_admitted

/-- info: 'Issy.Bound.consumer_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.consumer_return

/-- info: 'Issy.Bound.prepareConsumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.prepareConsumer

/-- info: 'Issy.Bound.prepare_consumer_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.prepare_consumer_return

/-- info: 'Issy.Bound.continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.continued

/-- info: 'Issy.Bound.continued_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.continued_return

/-- info: 'Issy.Bound.continued_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.continued_refusal

/-- info: 'Issy.Bound.continued_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.continued_total

/-- info: 'Issy.Bound.continued_erases_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.continued_erases_binding

/-- info: 'Issy.Bound.continuedCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.continuedCertified

/-- info: 'Issy.Bound.continued_certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.continued_certified_erases

/-- info: 'Issy.Bound.empty_witnesses_remain_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.empty_witnesses_remain_distinct

/-- info: 'Issy.Bound.checked_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bound.checked_return
