import Desc.PreparedLengths

/-! Logical buffer occurrences, including empty descriptors and nested snapshots.
These inventories retain multiplicity but do not identify physical allocations. -/

open Aeneas Aeneas.Std Result
open affectio
open scoped List

namespace Desc.Prepared.Buffers

inductive Shape where
  | booleans (length : Nat)
  | events (length : Nat)
  | packets (length : Nat)
  | states (length : Nat)
  | leases (length : Nat)
  deriving DecidableEq

def state (value : desc.State) : Shape := .booleans value.prefix.val.length

def outcome (value : desc.Outcome) : List Shape :=
  [.packets value.history.val.length] ++ value.history.val.map (fun packet => state packet.view) ++
    value.resource.toList.map state ++ [.events value.trace.val.length]

def store (value : desc.Store) : List Shape :=
  [.states value.resources.val.length, .leases value.leases.val.length] ++
    value.resources.val.map state ++ [.events value.trace.val.length]

/-- Only the new buffers; the exclusively borrowed store is counted separately. -/
def prepared (value : desc.prepared.Prepared) : List Shape :=
  [state value.state, .events value.trace.val.length] ++ outcome value.outcome

def materialized (value : desc.prepared.Materialized) : List Shape :=
  [state value.state, .events value.trace.val.length] ++ outcome value.outcome

def request_shape : Schedule.Request → Shape
  | .booleans length => .booleans length.val
  | .events length => .events length.val
  | .packets length => .packets length.val

/-- A fault carries an empty history descriptor without requesting packet storage. -/
def plan (admission : desc.prepared.Admission) : List Shape :=
  (Lengths.requests admission).map request_shape ++
    if Lengths.fault admission then [.packets 0] else []

theorem filled_inventory {before : desc.State} {admission : desc.prepared.Admission}
    {value : desc.prepared.Materialized} (filled : Lengths.Filled admission value)
    (image : StepImage before admission value.state value.outcome) :
    (materialized value).Perm (plan admission) := by
  have fault := Lengths.predicted_fault image
  apply List.perm_iff_count.mpr
  intro shape
  cases tag : value.outcome.tag <;>
    simp [Schedule.faulted, tag] at fault <;>
    simp [materialized, plan, Lengths.requests, Schedule.requests, fault,
      outcome, image.history, image.resource, tag, Desc.receipt, state,
      filled.prefix_length, filled.trace, filled.events, request_shape,
      List.count_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem materialize_inventory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (value : desc.prepared.Materialized)
    (call : desc.prepared.materialize reserve store program handle env limits storage = ok (.Ok value, next)) :
    ∃ admission, desc.prepared.admit E store program handle env limits = ok (.Ok admission) ∧
      (materialized value).Perm (plan admission) := by
  obtain ⟨_, admission, admitted, _, filled, image⟩ :=
    Lengths.materialize reserve law store wf program handle env limits storage next value call
  exact ⟨admission, admitted, filled_inventory filled image⟩

theorem factory_inventory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (value : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store program handle env
      limits storage = ok (.Ok value, back, next)) :
    value.store = store ∧ ∃ admission,
      desc.prepared.admit E store program handle env limits = ok (.Ok admission) ∧
      (prepared value).Perm (plan admission) := by
  obtain ⟨ready, construction, same, _⟩ :=
    factory_success reserve store program handle env limits storage next value back call
  subst value
  obtain ⟨admission, admitted, inventory⟩ :=
    materialize_inventory reserve law store wf program handle env limits storage next ready construction
  exact ⟨rfl, admission, admitted, inventory⟩

def receipt (value : desc.prepared.Receipt) : List Shape :=
  [state value.retired_state, .events value.retired_trace.val.length] ++ outcome value.outcome

theorem replacement {T : Type} (values : List T) (index : Nat) (value : T)
    (within : index < values.length) :
    (values.set index value ++ [values[index]]).Perm (value :: values) := by
  have replaced := List.set_perm_cons_eraseIdx within value
  have restored := List.getElem_cons_eraseIdx_perm within
  calc
    values.set index value ++ [values[index]] ~
        (value :: values.eraseIdx index) ++ [values[index]] := replaced.append_right _
    _ ~ value :: (values[index] :: values.eraseIdx index) :=
      List.Perm.cons value List.perm_append_comm
    _ ~ value :: values := restored.cons value

/-- Commit redistributes the same buffer occurrences between the store and receipt. -/
theorem commit_inventory (value : desc.prepared.Prepared) (bounds : Bounds value) :
    (store (committed value) ++ receipt (retained value bounds)).Perm
      (store value.store ++ prepared value) := by
  have moved := (replacement value.store.resources.val value.renewed.key.val value.state bounds.state).map state
  simp only [List.map_append, List.map_cons, List.map_nil] at moved
  apply List.perm_iff_count.mpr
  intro shape
  have count := List.perm_iff_count.mp moved shape
  simp only [store, committed, receipt, retained, prepared, vec_set_val, List.length_set,
    List.count_append, List.count_cons, List.count_nil] at count ⊢
  omega

/-- The generated root returns this inventory; its second result models borrow writeback. -/
theorem root_inventory (value : desc.prepared.Prepared) (bounds : Bounds value)
    (result : desc.prepared.Receipt) (returned : desc.prepared.Prepared)
    (call : desc.prepared.prepared_commit_extraction_root value = ok (result, returned)) :
    (store returned.store ++ receipt result).Perm (store value.store ++ prepared value) := by
  rw [root_eq value bounds] at call
  cases call
  exact commit_inventory value bounds

theorem commit_frame (value : desc.prepared.Prepared) (bounds : Bounds value) (frame : List Shape) :
    (store (committed value) ++ receipt (retained value bounds) ++ frame).Perm
      (store value.store ++ prepared value ++ frame) :=
  (commit_inventory value bounds).append_right frame

/-- Both receipts remain counted when the renewed store is committed again. -/
theorem two_commits (first second : desc.prepared.Prepared)
    (firstBounds : Bounds first) (secondBounds : Bounds second)
    (handoff : second.store = committed first) :
    (store (committed second) ++ receipt (retained second secondBounds) ++
      receipt (retained first firstBounds)).Perm
      (store first.store ++ prepared first ++ prepared second) := by
  apply List.perm_iff_count.mpr
  intro shape
  have firstCount := List.perm_iff_count.mp (commit_inventory first firstBounds) shape
  have secondCount := List.perm_iff_count.mp (commit_inventory second secondBounds) shape
  rw [handoff] at secondCount
  simp only [List.count_append] at firstCount secondCount ⊢
  omega

end Desc.Prepared.Buffers

/-- info: 'Desc.Prepared.Buffers.Shape' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.Shape
/-- info: 'Desc.Prepared.Buffers.state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.state
/-- info: 'Desc.Prepared.Buffers.outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.outcome
/-- info: 'Desc.Prepared.Buffers.store' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.store
/-- info: 'Desc.Prepared.Buffers.prepared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.prepared
/-- info: 'Desc.Prepared.Buffers.materialized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.materialized
/-- info: 'Desc.Prepared.Buffers.request_shape' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.request_shape
/-- info: 'Desc.Prepared.Buffers.plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.plan
/-- info: 'Desc.Prepared.Buffers.filled_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.filled_inventory
/-- info: 'Desc.Prepared.Buffers.materialize_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.materialize_inventory

/-- info: 'Desc.Prepared.Buffers.factory_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.factory_inventory
/-- info: 'Desc.Prepared.Buffers.receipt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.receipt
/-- info: 'Desc.Prepared.Buffers.replacement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.replacement
/-- info: 'Desc.Prepared.Buffers.commit_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.commit_inventory
/-- info: 'Desc.Prepared.Buffers.root_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.root_inventory
/-- info: 'Desc.Prepared.Buffers.commit_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.commit_frame
/-- info: 'Desc.Prepared.Buffers.two_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Buffers.two_commits
