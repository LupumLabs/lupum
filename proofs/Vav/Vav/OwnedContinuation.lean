import Vav.Owned
import Vav.RecordContinuation

/-! Admission fixes the producer context; captured owners remove binding failure. -/

open Aeneas Aeneas.Std Result WP vav_core

namespace Vav.OwnedContinuation

theorem admit_iff (first : owned.Operation) (argument : owned.Pure)
    (template : record.Program) (consumer : record.continuation.Continuation)
    (tail : owned.Operation) (output : owned.continuation.Program) :
    admit_owned_record first argument template consumer tail = ok (.Ok output) ↔
      Owned.PureScoped template.assignment.«parameters».val argument ∧
        output = ⟨first, argument, template, consumer, tail⟩ := by
  cases argument <;>
    simp [admit_owned_record, owned.continuation.Program.new, record.Program.impl.assignment,
      assignment.Quotation.declaration, encoding.Quotation.checked_bytes,
      assignment.Declaration.impl.parameters, lift, Owned.PureScoped, eq_comm]
  split <;> simp_all

theorem capture_iff (program : owned.continuation.Program) (captures : alloc.vec.Vec Bool)
    (output : owned.continuation.Captured) :
    capture_owned_record program captures = ok (.Ok output) ↔
      captures.val.length = program.template.assignment.«parameters».val ∧
        output = ⟨program, captures⟩ := by
  simp only [capture_owned_record, owned.continuation.Program.capture,
    record.Program.impl.assignment, assignment.Quotation.declaration,
    encoding.Quotation.checked_bytes, assignment.Declaration.impl.parameters, bind_tc_ok,
    bne_iff_ne]
  split <;> simp_all [eq_comm]

theorem first_total (source : owned.continuation.Captured)
    (scope : Owned.PureScoped source.program.template.assignment.«parameters».val source.program.argument)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val) :
    ∃ bit, first_captured_record source = ok (source.program.first, bit) := by
  cases argument : source.program.argument with
  | Constant bit => exact ⟨bit, by simp [first_captured_record, owned.continuation.Captured.first, argument]⟩
  | Parameter index =>
    have bound : index.val < source.captures.val.length := by
      simpa [argument, Owned.PureScoped, count] using scope
    obtain ⟨bit, call, _⟩ := spec_imp_exists
      (alloc.vec.Vec.index_usize_spec source.captures (core.convert.num.FromUsizeU8.from index) (by simpa using bound))
    exact ⟨bit, by simp [first_captured_record, owned.continuation.Captured.first, argument, lift, call]⟩

theorem bind_eq {W : Type} (source : owned.continuation.Captured) (witness : W) (readout : Bool)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val) :
    bind_record source.program.template witness readout (alloc.vec.Vec.deref source.captures) =
      (do let result ← bind_captured_record source witness readout; ok (.Ok result)) := by
  have length : Slice.len (alloc.vec.Vec.deref source.captures) =
      source.program.template.assignment.«parameters» := UScalar.eq_of_val_eq count
  simp [bind_record, record.Program.bind, bind_captured_record, owned.continuation.Captured.bind,
    owned.continuation.Captured.tail_view, owned.continuation.TailView.new,
    owned.continuation.TailView.bind,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes,
    assignment.Declaration.impl.parameters, length]

theorem bind_of_return {W : Type} (source : owned.continuation.Captured) (witness : W) (readout : Bool)
    (count : source.captures.val.length = source.program.template.assignment.«parameters».val)
    (record : record.Record W)
    (returned : bind_record source.program.template witness readout (alloc.vec.Vec.deref source.captures) =
      ok (.Ok record)) : bind_captured_record source witness readout = ok record := by
  rw [bind_eq source witness readout count] at returned
  cases result : bind_captured_record source witness readout <;> simp_all

theorem select_of_binding {W : Type} (source : owned.continuation.Captured) (witness : W) (readout : Bool)
    (record : record.Record W) (bit : Bool)
    (bound : bind_captured_record source witness readout = ok record)
    (selected : apply_record_continuation source.program.consumer record = ok bit) :
    select_captured_record source witness readout = ok bit := by
  change (do let result ← bind_captured_record source witness readout
             apply_record_continuation source.program.consumer result) = _
  rw [bound]
  exact selected

end Vav.OwnedContinuation

/-- info: 'Vav.OwnedContinuation.admit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.admit_iff

/-- info: 'Vav.OwnedContinuation.capture_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.capture_iff

/-- info: 'Vav.OwnedContinuation.first_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.first_total

/-- info: 'Vav.OwnedContinuation.bind_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.bind_eq

/-- info: 'Vav.OwnedContinuation.bind_of_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.bind_of_return

/-- info: 'Vav.OwnedContinuation.select_of_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.OwnedContinuation.select_of_binding
