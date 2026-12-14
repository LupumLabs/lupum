import DependentPayload.RetainedSourceCollection

/-! The owned Rust prefix operations erase the same retained dependent histories. -/

namespace DependentPayload.RetainedSource

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State

def encodeAdvanced (p : Σ y : Fin 3, Fin (y.val + 2)) : Advanced :=
  if p.1.val = 0 then .Zero (p.2.val != 0)
  else if p.1.val = 1 then .One (if p.2.val = 0 then .Zero else if p.2.val = 1 then .One else .Two)
  else .Two (if p.2.val = 0 then .Zero else if p.2.val = 1 then .One else if p.2.val = 2 then .Two else .Three)

theorem decode_encodeAdvanced (p : Σ y : Fin 3, Fin (y.val + 2)) :
    Continuation.decode (encodeAdvanced p) = p := by
  rcases p with ⟨y, value⟩
  fin_cases y <;> fin_cases value <;> rfl

theorem encodeAdvanced_decode (p : Advanced) : encodeAdvanced (Continuation.decode p) = p := by
  cases p with
  | Zero b => cases b <;> rfl
  | One t => cases t <;> rfl
  | Two q => cases q <;> rfl

theorem encodeAdvanced_next (p : Payload) :
    encodeAdvanced (Continuation.successor (Collection.decode p)) = Continuation.next p := by
  rw [← Continuation.next_dependent, encodeAdvanced_decode]

def eraseSelected (h : Selected) : Selection := ⟨h.1.val, h.2.val⟩

def eraseAdvanced (h : AdvancedHistory) : Completion :=
  ⟨h.1.1.val, h.1.2.val, encodeAdvanced ⟨(Collection.decode h.1.2.val).1, h.2⟩⟩

theorem observe_eraseAdvanced (h : AdvancedHistory) : Continuation.observe (eraseAdvanced h) = observe h := by
  simp only [Continuation.observe, eraseAdvanced, decode_encodeAdvanced, observe]

theorem collect_native (input : Input) (capacity remaining : Usize) :
    dependent_payload.continuation.collect input capacity remaining =
      Chronological.map Subtype.val id (collect input capacity remaining) := by
  rw [collect_erases]
  unfold dependent_payload.continuation.collect
  cases dependent_payload.collection.collect input capacity remaining with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> rfl

theorem select_native (h : Collected) (index remaining : Usize) :
    (do let r ← dependent_payload.continuation.select h.val index; ok (r, remaining)) =
      Chronological.map eraseSelected id (select index h remaining) := by
  unfold dependent_payload.continuation.select select
  simp only [dependent_payload.collection.Collection.impl.values, alloc.vec.Vec.deref,
    core.slice.Slice.get, core.slice.index.Usize.get, bind_tc_ok]
  split <;> split <;> simp_all [Chronological.map, eraseSelected]

theorem finish_native (h : Selected) (remaining : Usize) :
    Selection.finish (eraseSelected h) remaining =
      Chronological.map eraseAdvanced id (advance h remaining) := by
  rw [Selection.finish, Continuation.advance_exact]
  by_cases zero : remaining.val = 0 <;>
    simp [Continuation.advanceModel, zero, advance, Continuation.advanceMeaning,
      Chronological.map, eraseSelected, eraseAdvanced]
  exact (encodeAdvanced_next h.2.val).symm

end DependentPayload.RetainedSource

/-- info: 'DependentPayload.RetainedSource.encodeAdvanced' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.encodeAdvanced

/-- info: 'DependentPayload.RetainedSource.decode_encodeAdvanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.decode_encodeAdvanced

/-- info: 'DependentPayload.RetainedSource.encodeAdvanced_decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.encodeAdvanced_decode

/-- info: 'DependentPayload.RetainedSource.encodeAdvanced_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.encodeAdvanced_next

/-- info: 'DependentPayload.RetainedSource.eraseSelected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.eraseSelected

/-- info: 'DependentPayload.RetainedSource.eraseAdvanced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.eraseAdvanced

/-- info: 'DependentPayload.RetainedSource.observe_eraseAdvanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.observe_eraseAdvanced

/-- info: 'DependentPayload.RetainedSource.collect_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.collect_native

/-- info: 'DependentPayload.RetainedSource.select_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.select_native

/-- info: 'DependentPayload.RetainedSource.finish_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.finish_native
