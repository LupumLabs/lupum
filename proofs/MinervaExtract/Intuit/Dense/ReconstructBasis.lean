import Intuit.Dense.AccessSemantics
import Intuit.Row

/-! Reconstruction uses all stored pending rows and distinct implication coordinates. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std Result WP intuit

abbrev headers (selected : dense.access.DenseAssignment) :=
  selected.layout.subject.observation.reachability.rows.prefixes

abbrev frame (selected : dense.access.DenseAssignment) :=
  selected.layout.subject.observation.reachability.frame

abbrev pendingBefore (selected : dense.access.DenseAssignment) (world : ℕ) : ℕ :=
  ((headers selected).val.take world).countP isPending

def pendingBit (selected : dense.access.DenseAssignment) (ordinal world : ℕ) : Bool :=
  selected.index.val.testBit (pendingBefore selected world * selected.layout.implications.val + ordinal)

theorem headers_length (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) :
    (headers selected).val.length = (frame selected).worlds.val := by
  have equal := checked.observation.built.worlds
  exact (congrArg UScalar.val equal).symm

theorem semantic_closed (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (world : Fin (frame selected).worlds.val) :
    ((Intuit.Presentation.semantic checked.observation).rows world).closed =
      ((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted := by
  have inside : world.val < (headers selected).val.length := by
    rw [headers_length selected checked]; exact world.isLt
  rw [Intuit.Presentation.semantic_closed]
  simp only [Rows.header, headers, List.getD_eq_getElem (hn := inside)]

theorem pending_succ (selected : dense.access.DenseAssignment) (world : ℕ)
    (inside : world < (headers selected).val.length) :
    pendingBefore selected (world + 1) = pendingBefore selected world +
      if isPending ((headers selected).val.getD world ⟨0#usize, true⟩) then 1 else 0 := by
  simp only [pendingBefore, List.take_succ_eq_append_getElem inside, List.countP_append,
    List.countP_singleton, List.getD_eq_getElem (hn := inside)]

theorem advance_pending (header : rows.RowPrefix) (pending : Std.Usize)
    (bound : pending.val < Usize.max) :
    ∃ next, (if isPending header then pending + 1#usize else ok pending) = ok next ∧
      next.val = pending.val + if isPending header then 1 else 0 := by
  obtain ⟨next, run, value⟩ := pending_increment header pending bound
  refine ⟨next, ?_, value⟩
  cases closed : header.exhausted <;> simpa only [isPending, closed,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true] using run

theorem pending_run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (pending ordinal : Std.Usize) (rowBound : pending.val < pendingWorlds selected.layout.subject)
    (nodeBound : ordinal.val < implications selected.layout.subject) :
    dense.reconstruct.pending_value selected pending ordinal =
      ok (selected.index.val.testBit (pending.val * selected.layout.implications.val + ordinal.val)) := by
  have bound := Access.assignment_offset_bound valid.1 pending.val ordinal.val rowBound nodeBound
  have machine := Access.coordinate_fits bound
  obtain ⟨base, baseRun, baseValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := pending) (y := selected.layout.implications) (by scalar_tac))
  obtain ⟨offset, offsetRun, offsetValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := base) (y := ordinal) (by scalar_tac))
  have inside : offset.val < Usize.numBits := by scalar_tac
  simp only [dense.reconstruct.pending_value, dense.access.DenseAssignment.impl.index,
    dense.access.DenseAssignment.impl.layout, dense.DenseLayout.impl.implications, bind_tc_ok,
    baseRun, offsetRun, Access.bit selected.index offset inside, offsetValue, baseValue]

theorem boundary_run (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected)
    (ordinal world pending : Std.Usize) (inside : world.val < (headers selected).val.length)
    (nodeBound : ordinal.val < implications selected.layout.subject)
    (counted : pending.val = pendingBefore selected world.val) :
    (if ¬((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted then do
      let value ← dense.reconstruct.pending_value selected pending ordinal
      ok (true, value)
    else ok (false, true)) = ok
      (isPending ((headers selected).val.getD world.val ⟨0#usize, true⟩),
        ((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted ||
          pendingBit selected ordinal.val world.val) := by
  cases closed : ((headers selected).val.getD world.val ⟨0#usize, true⟩).exhausted with
  | true => simp only [closed, not_true_eq_false, ite_false, isPending,
      Bool.not_true, Bool.true_or]
  | false =>
    have bound : pending.val < pendingWorlds selected.layout.subject := by
      rw [counted]
      exact Access.pending_prefix_bound _ world inside closed
    simp only [closed, Bool.false_eq_true, not_false_eq_true, ite_true,
      pending_run selected valid pending ordinal bound nodeBound, bind_tc_ok,
      isPending, Bool.not_false, Bool.false_or, pendingBit, counted]

def FutureLaw (selected : dense.access.DenseAssignment) (values : Slice Bool)
    (ordinal world left right future : ℕ) : Prop :=
  (frame selected).access.val.getD (world * (frame selected).worlds.val + future) false = true →
    (values.val.getD (left * (frame selected).worlds.val + future) false = true →
      values.val.getD (right * (frame selected).worlds.val + future) false = true) ∧
    (((headers selected).val.getD future ⟨0#usize, true⟩).exhausted = false →
      pendingBit selected ordinal future = true)

theorem forall_succ (P : ℕ → Prop) (n : ℕ) :
    (∀ j, j < n + 1 → P j) ↔ (∀ j, j < n → P j) ∧ P n := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩
  · rintro ⟨h, hn⟩ j hj
    by_cases before : j < n
    · exact h j before
    · have equal : j = n := by omega
      subst j
      exact hn

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.headers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.headers

/-- info: 'Intuit.Dense.Reconstruct.frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.frame

/-- info: 'Intuit.Dense.Reconstruct.pendingBefore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.pendingBefore

/-- info: 'Intuit.Dense.Reconstruct.pendingBit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.pendingBit

/-- info: 'Intuit.Dense.Reconstruct.headers_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.headers_length

/-- info: 'Intuit.Dense.Reconstruct.semantic_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.semantic_closed

/-- info: 'Intuit.Dense.Reconstruct.pending_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.pending_succ

/-- info: 'Intuit.Dense.Reconstruct.advance_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.advance_pending

/-- info: 'Intuit.Dense.Reconstruct.pending_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.pending_run

/-- info: 'Intuit.Dense.Reconstruct.boundary_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.boundary_run

/-- info: 'Intuit.Dense.Reconstruct.FutureLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.FutureLaw

/-- info: 'Intuit.Dense.Reconstruct.forall_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.forall_succ
