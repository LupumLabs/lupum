import DependentPayload.CollectionSemantics
import ResultModel.StateChronological

/-! Exact execution of one collected row and its witness-dependent successor. -/

namespace DependentPayload.Continuation

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State

def next : Payload → Advanced
  | .Zero => .Zero true
  | .One false => .One .One
  | .One true => .One .Two
  | .Two .Zero => .Two .One
  | .Two .One => .Two .Two
  | .Two .Two => .Two .Three

def decode : Advanced → (Σ y : Fin 3, Fin (y.val + 2))
  | .Zero false => ⟨0, 0⟩
  | .Zero true => ⟨0, 1⟩
  | .One .Zero => ⟨1, 0⟩
  | .One .One => ⟨1, 1⟩
  | .One .Two => ⟨1, 2⟩
  | .Two .Zero => ⟨2, 0⟩
  | .Two .One => ⟨2, 1⟩
  | .Two .Two => ⟨2, 2⟩
  | .Two .Three => ⟨2, 3⟩

def successor (p : Collection.SemanticPayload) : Σ y : Fin 3, Fin (y.val + 2) :=
  ⟨p.1, ⟨p.2.val + 1, by have := p.2.isLt; omega⟩⟩

theorem next_dependent (p : Payload) : decode (next p) = successor (Collection.decode p) := by
  cases p with
  | Zero => rfl
  | One b => cases b <;> rfl
  | Two t => cases t <;> rfl

def advanceModel (p : Payload) (remaining : Usize) : core.result.Result Advanced Unit × Usize :=
  if remaining.val = 0 then (.Err (), remaining)
  else (.Ok (next p), ⟨remaining.val - 1, by have := remaining.hmax; omega⟩)

theorem advance_exact (p : Payload) (remaining : Usize) :
    advance p remaining = ok (advanceModel p remaining) := by
  unfold advance advanceModel
  by_cases zero : remaining.val = 0
  · have same : remaining = 0#usize := UScalar.eq_of_val_eq zero
    simp [same]
  · have nz : remaining ≠ 0#usize := by intro same; apply zero; rw [same]; rfl
    obtain ⟨after, sub, val⟩ := WP.spec_imp_exists
      (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
    have same : after = (⟨remaining.val - 1, by have := remaining.hmax; omega⟩ : Usize) :=
      UScalar.eq_of_val_eq val.1
    cases p with
    | Zero => simp [zero, nz, sub, same, next]
    | One b => cases b <;> simp [zero, nz, sub, same, next]
    | Two t => cases t <;> simp [zero, nz, sub, same, next]

def advanceMeaning (p : Collection.SemanticPayload) (remaining : Usize) :
    Computation (Fin (p.1.val + 2)) Unit Usize :=
  if remaining.val = 0 then ok (.Err (), remaining)
  else ok (.Ok (successor p).2, ⟨remaining.val - 1, by have := remaining.hmax; omega⟩)

theorem advance_interprets (p : Payload) (remaining : Usize) :
    mapValue decode (advance p remaining) =
      mapValue (Sigma.mk (Collection.decode p).1) (advanceMeaning (Collection.decode p) remaining) := by
  rw [advance_exact]
  by_cases zero : remaining.val = 0
  · simp [advanceModel, advanceMeaning, zero, mapValue, chain_refusal]
  · simp [advanceModel, advanceMeaning, zero, mapValue, chain_return, next_dependent, successor]

def select (collected : dependent_payload.collection.Collection) (index remaining : Usize) :
    Computation Payload Usize Usize :=
  ok ((match collected.values.val[index.val]? with
    | none => .Err index
    | some p => .Ok p), remaining)

def pack : (Σ _ : dependent_payload.collection.Collection, Σ _ : Payload, Advanced) → Completion
  | ⟨collected, p, advanced⟩ => ⟨collected, p, advanced⟩

def error : (Refusal ⊕ (Σ _ : dependent_payload.collection.Collection, Usize ⊕ (Σ _ : Payload, Unit))) →
    dependent_payload.continuation.Error
  | .inl e => .Collection e
  | .inr ⟨collected, .inl index⟩ => .Selection collected index
  | .inr ⟨collected, .inr ⟨p, ()⟩⟩ => .Tail collected p

/-- A mathematical composition of the exact generated calls and ordered lookup. -/
def composed (input : Input) (capacity index remaining : Usize) :
    Computation Completion dependent_payload.continuation.Error Usize :=
  Chronological.map pack error
    (Chronological.keep (dependent_payload.collection.collect input capacity remaining) (fun collected s =>
      Chronological.keep (select collected index s) (fun p => advance p)))

theorem run_composed (input : Input) (capacity index remaining : Usize) :
    run input capacity index remaining = composed input capacity index remaining := by
  unfold run dependent_payload.continuation.collect dependent_payload.continuation.select dependent_payload.continuation.Selection.finish composed
  cases first : dependent_payload.collection.collect input capacity remaining with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Err e => rfl
    | Ok collected =>
      simp only [bind_tc_ok, dependent_payload.collection.Collection.impl.values,
        alloc.vec.Vec.deref, core.slice.Slice.get,
        core.slice.index.Usize.get, Chronological.keep, select]
      cases selected : collected.values.val[index.val]? with
      | none => simp [selected, Chronological.map, error]
      | some p =>
        cases last : advance p s with
        | fail _ => simp [selected, last, Chronological.map]
        | div => simp [selected, last, Chronological.map]
        | ok pair =>
          rcases pair with ⟨result, after⟩
          cases result <;> simp [selected, last, Chronological.map, error, pack]

def model (input : Input) (capacity index remaining : Usize) :
    core.result.Result Completion dependent_payload.continuation.Error × Usize :=
  let (result, s) := Collection.model input capacity remaining
  match result with
  | .Err e => (.Err (.Collection e), s)
  | .Ok collected =>
    match collected.values.val[index.val]? with
    | none => (.Err (.Selection collected index), s)
    | some p =>
      let (result, after) := advanceModel p s
      match result with
      | .Err () => (.Err (.Tail collected p), after)
      | .Ok advanced => (.Ok ⟨collected, p, advanced⟩, after)

theorem run_exact (input : Input) (capacity index remaining : Usize) :
    run input capacity index remaining = ok (model input capacity index remaining) := by
  rw [run_composed]
  unfold composed model
  rw [Collection.collect_exact]
  cases Collection.model input capacity remaining with
  | mk result s =>
    cases result with
    | Err _ => rfl
    | Ok collected =>
      cases selected : collected.values.val[index.val]? with
      | none => simp [Chronological.keep, select, selected, Chronological.map, error]
      | some p =>
        cases last : advanceModel p s with
        | mk result after =>
          cases result <;>
            simp [Chronological.keep, select, selected, advance_exact, last,
              Chronological.map, error, pack]

theorem run_reassociated (input : Input) (capacity index remaining : Usize) :
    run input capacity index remaining =
      Chronological.map pack error
        (Chronological.map Chronological.associateValue Chronological.associateError
          (Chronological.keep
            (Chronological.keep (dependent_payload.collection.collect input capacity remaining)
              (fun collected s => select collected index s))
            (fun p => advance p.2))) := by
  rw [Chronological.keep_assoc]
  exact run_composed _ _ _ _

abbrev Observation := Σ _ : dependent_payload.collection.Collection,
  Σ _ : Payload, Σ y : Fin 3, Fin (y.val + 2)

def observe (result : Completion) : Observation :=
  ⟨result.collected, result.selected, decode result.advanced⟩

abbrev DependentReturn := Σ _ : dependent_payload.collection.Collection,
  Σ p : Payload, Fin ((Collection.decode p).1.val + 2)

def observeMeaning : DependentReturn → Observation
  | ⟨collected, p, value⟩ => ⟨collected, p, (Collection.decode p).1, value⟩

/-- The last computation's result type depends on the row returned by lookup. -/
def meaning (input : Input) (capacity index remaining : Usize) :=
  Chronological.keep (ok (Collection.model input capacity remaining)) (fun collected s =>
    Chronological.keep (select collected index s) (fun p => advanceMeaning (Collection.decode p)))

theorem run_interprets (input : Input) (capacity index remaining : Usize) :
    Chronological.map observe id (run input capacity index remaining) =
      Chronological.map observeMeaning error (meaning input capacity index remaining) := by
  rw [run_exact]
  unfold model meaning
  cases Collection.model input capacity remaining with
  | mk result s =>
    cases result with
    | Err e => rfl
    | Ok collected =>
      cases selected : collected.values.val[index.val]? with
      | none => simp [selected, select, Chronological.keep, Chronological.map, error]
      | some p =>
        by_cases zero : s.val = 0 <;>
          simp [selected, select, advanceModel, advanceMeaning, zero, Chronological.keep,
            Chronological.map, observe, observeMeaning, error, next_dependent, successor]

end DependentPayload.Continuation

/-- info: 'DependentPayload.Continuation.next' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Continuation.next

/-- info: 'DependentPayload.Continuation.decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.decode

/-- info: 'DependentPayload.Continuation.successor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.successor

/-- info: 'DependentPayload.Continuation.next_dependent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.next_dependent

/-- info: 'DependentPayload.Continuation.advanceModel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.advanceModel

/-- info: 'DependentPayload.Continuation.advance_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.advance_exact

/-- info: 'DependentPayload.Continuation.advanceMeaning' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.advanceMeaning

/-- info: 'DependentPayload.Continuation.advance_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.advance_interprets

/-- info: 'DependentPayload.Continuation.select' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.select

/-- info: 'DependentPayload.Continuation.pack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.pack

/-- info: 'DependentPayload.Continuation.error' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.error

/-- info: 'DependentPayload.Continuation.composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.composed

/-- info: 'DependentPayload.Continuation.run_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.run_composed

/-- info: 'DependentPayload.Continuation.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.model

/-- info: 'DependentPayload.Continuation.run_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.run_exact

/-- info: 'DependentPayload.Continuation.run_reassociated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.run_reassociated

/-- info: 'DependentPayload.Continuation.Observation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.Observation

/-- info: 'DependentPayload.Continuation.observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.observe

/-- info: 'DependentPayload.Continuation.DependentReturn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.DependentReturn

/-- info: 'DependentPayload.Continuation.observeMeaning' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.observeMeaning

/-- info: 'DependentPayload.Continuation.meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.meaning

/-- info: 'DependentPayload.Continuation.run_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Continuation.run_interprets
