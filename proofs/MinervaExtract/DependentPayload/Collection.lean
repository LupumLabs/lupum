import DependentPayload.Funs
import ResultModel.FiniteCollection

/-! Exact generated finite collection, including both preflight refusals. -/

namespace DependentPayload.Collection

open Aeneas Aeneas.Std Result
open dependent_payload.collection
open MinervaExtract.ResultModel.FiniteCollection

def next : Payload → Option Payload
  | .Zero | .Two .Two => none
  | .One false => some (.One true)
  | .One true => some (.Two .Zero)
  | .Two .Zero => some (.Two .One)
  | .Two .One => some (.Two .Two)

def suffix : Option Payload → List Payload
  | none => []
  | some .Zero => [.Zero]
  | some (.One false) => [.One false, .One true, .Two .Zero, .Two .One, .Two .Two]
  | some (.One true) => [.One true, .Two .Zero, .Two .One, .Two .Two]
  | some (.Two .Zero) => [.Two .Zero, .Two .One, .Two .Two]
  | some (.Two .One) => [.Two .One, .Two .Two]
  | some (.Two .Two) => [.Two .Two]

private theorem suffix_cons (p : Payload) : suffix (some p) = p :: suffix (next p) := by
  rcases p with _ | b | t
  · rfl
  · cases b <;> rfl
  · cases t <;> rfl

private theorem next_exact (p : Payload) : Payload.next p = ok (next p) := by
  rcases p with _ | b | t
  · rfl
  · cases b <;> rfl
  · cases t <;> rfl

private theorem loop_none (values : alloc.vec.Vec Payload) :
    collect_loop none values = ok values := by
  rw [collect_loop, loop]
  rfl

private theorem loop_some (p : Payload) (values : alloc.vec.Vec Payload) :
    collect_loop (some p) values = (do
      let values' ← alloc.vec.Vec.push values p
      collect_loop (next p) values') := by
  rw [collect_loop, loop]
  have body : collect_loop.body (some p) values = (do
      let values' ← alloc.vec.Vec.push values p
      ok (.cont (next p, values'))) := by
    simp only [collect_loop.body, next_exact, bind_tc_ok]
  dsimp only
  rw [body]
  cases alloc.vec.Vec.push values p <;> simp only [bind_tc_ok, bind_tc_fail, bind_tc_div, collect_loop]

theorem loop_exact (cursor : Option Payload) (values : alloc.vec.Vec Payload) :
    collect_loop cursor values = pushAll values (suffix cursor) := by
  generalize h : (suffix cursor).length = n
  induction n using Nat.strong_induction_on generalizing cursor values with
  | h n ih =>
    cases cursor with
    | none => exact loop_none values
    | some p =>
      rw [loop_some, suffix_cons, pushAll]
      have shorter : (suffix (next p)).length < n := by
        rw [suffix_cons, List.length_cons] at h
        omega
      cases pushed : alloc.vec.Vec.push values p with
      | fail _ => rfl
      | div => rfl
      | ok values' => exact ih _ shorter (next p) values' rfl

def first : Input → Payload
  | .Zero => .Zero
  | .One | .Two => .One false

def rows (input : Input) : List Payload := suffix (some (first input))

def required : Input → Usize
  | .Zero => 1#usize
  | .One | .Two => 5#usize

theorem rows_length (input : Input) : (rows input).length = (required input).val := by
  cases input <;> rfl

def vector (input : Input) : alloc.vec.Vec Payload :=
  ⟨rows input, by cases input <;> norm_num [rows, first, suffix] <;> scalar_tac⟩

private theorem loop_first (input : Input) :
    collect_loop (some (first input)) (alloc.vec.Vec.new Payload) = ok (vector input) := by
  rw [loop_exact]
  apply (pushAll_returned _ _ _).mpr
  rfl

/-- Exact tags, list representation, input, and returned allowance. -/
def model (input : Input) (capacity remaining : Usize) :
    (core.result.Result dependent_payload.collection.Collection Refusal) × Usize :=
  if capacity.val < (required input).val then (.Err .Capacity, remaining)
  else if remaining.val < (required input).val then (.Err .Work, remaining)
  else (.Ok ⟨input, vector input⟩,
    ⟨remaining.val - (required input).val, by have := remaining.hmax; omega⟩)

theorem collect_exact (input : Input) (capacity remaining : Usize) :
    collect input capacity remaining = ok (model input capacity remaining) := by
  have start : collect input capacity remaining = (do
      if capacity < required input then ok (.Err .Capacity, remaining)
      else if remaining < required input then ok (.Err .Work, remaining)
      else
        let after ← remaining - required input
        let values ← collect_loop (some (first input)) (alloc.vec.Vec.new Payload)
        ok (.Ok ⟨input, values⟩, after)) := by
    cases input <;> rfl
  rw [start, model]
  by_cases space : capacity.val < (required input).val
  · simp [space]
  · by_cases work : remaining.val < (required input).val
    · simp [space, work]
    · have enough : (required input).val ≤ remaining.val := by omega
      obtain ⟨after, sub, val⟩ := WP.spec_imp_exists
        (Usize.sub_spec (x := remaining) (y := required input) (by scalar_tac))
      have same : after = (⟨remaining.val - (required input).val, by
        have := remaining.hmax; omega⟩ : Usize) := UScalar.eq_of_val_eq val.1
      simp [space, work, sub, loop_first, same]


theorem loop_returned (cursor : Option Payload) (values result : alloc.vec.Vec Payload) :
    collect_loop cursor values = ok result ↔ result.val = values.val ++ suffix cursor := by
  rw [loop_exact, pushAll_returned]

theorem loop_failed (cursor : Option Payload) (values : alloc.vec.Vec Payload) (error : Error) :
    collect_loop cursor values = fail error ↔
      Usize.max < values.val.length + (suffix cursor).length ∧ error = .maximumSizeExceeded := by
  rw [loop_exact, pushAll_failed]

theorem collect_success (input : Input) (capacity remaining after : Usize)
    (result : dependent_payload.collection.Collection) :
    collect input capacity remaining = ok (.Ok result, after) ↔
      (required input).val ≤ capacity.val ∧ (required input).val ≤ remaining.val ∧
      result = ⟨input, vector input⟩ ∧ after.val = remaining.val - (required input).val := by
  rw [collect_exact]
  by_cases space : capacity.val < (required input).val
  · simp [model, space, show ¬ (required input).val ≤ capacity.val by omega]
  · by_cases work : remaining.val < (required input).val
    · simp [model, space, work, show ¬ (required input).val ≤ remaining.val by omega]
    · simp [model, space, work, show (required input).val ≤ capacity.val by omega,
        show (required input).val ≤ remaining.val by omega, eq_comm]
      intro _
      constructor
      · intro same; rw [same]; rfl
      · intro same
        apply UScalar.eq_of_val_eq
        exact same

theorem collect_refusal (input : Input) (capacity remaining after : Usize) (reason : Refusal) :
    collect input capacity remaining = ok (.Err reason, after) ↔
      after = remaining ∧
        ((capacity.val < (required input).val ∧ reason = .Capacity) ∨
          ((required input).val ≤ capacity.val ∧ remaining.val < (required input).val ∧
            reason = .Work)) := by
  rw [collect_exact]
  by_cases space : capacity.val < (required input).val
  · simp [model, space, show ¬ (required input).val ≤ capacity.val by omega, eq_comm, and_comm]
  · by_cases work : remaining.val < (required input).val
    · simp [model, space, work, show (required input).val ≤ capacity.val by omega, eq_comm, and_comm]
    · simp [model, space, work]

theorem collect_not_failed (input : Input) (capacity remaining : Usize) (error : Error) :
    collect input capacity remaining ≠ fail error := by rw [collect_exact]; simp

theorem collect_not_div (input : Input) (capacity remaining : Usize) :
    collect input capacity remaining ≠ div := by rw [collect_exact]; simp

end DependentPayload.Collection

/-- info: 'DependentPayload.Collection.next' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.next

/-- info: 'DependentPayload.Collection.suffix' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.suffix

/-- info: 'DependentPayload.Collection.loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.loop_exact

/-- info: 'DependentPayload.Collection.first' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.first

/-- info: 'DependentPayload.Collection.rows' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.rows

/-- info: 'DependentPayload.Collection.required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.required

/-- info: 'DependentPayload.Collection.rows_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.rows_length

/-- info: 'DependentPayload.Collection.vector' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.vector

/-- info: 'DependentPayload.Collection.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.model

/-- info: 'DependentPayload.Collection.collect_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.collect_exact

/-- info: 'DependentPayload.Collection.loop_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.loop_returned

/-- info: 'DependentPayload.Collection.loop_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.loop_failed

/-- info: 'DependentPayload.Collection.collect_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.collect_success

/-- info: 'DependentPayload.Collection.collect_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.collect_refusal

/-- info: 'DependentPayload.Collection.collect_not_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.collect_not_failed

/-- info: 'DependentPayload.Collection.collect_not_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.collect_not_div
