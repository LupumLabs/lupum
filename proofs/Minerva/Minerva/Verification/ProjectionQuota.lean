import Minerva.Verification.Vave.ReceiptIndexedBindExamples

/-! A retained block and a released block can give different observable starts
for the same prepared plan. The model charges logical slots, including slots
already occupied before the next plan starts. -/

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence

namespace Minerva.Verification.ProjectionQuota

private def reserve (α : Type) (capacity occupied : Nat) (count : Usize) :
    Result ((core.result.Result (alloc.vec.Vec α) alloc.collections.TryReserveError) × Nat) :=
  if occupied + count.val ≤ capacity then
    ok (.Ok (alloc.vec.Vec.new α), occupied + count.val)
  else ok (.Err ⟨⟩, occupied)

def storage (capacity : Nat) : Storage Nat where
  alternatives := reserve Alternatives capacity
  receipts := reserve (Option desc.prepared.Receipt) capacity

private theorem contents (capacity : Nat) : StorageContents (storage capacity) := by
  constructor <;> intro initial count values next call <;>
    by_cases fits : initial + count.val ≤ capacity <;>
    simp [storage, reserve, fits] at call <;> obtain ⟨rfl, _⟩ := call <;> rfl

/-- Keeping the old logical charge leaves the reservation denied even if
fewer slots are physically live. Every granted charge must still fit. -/
theorem charged_feasibility {physical charged capacity : Nat} (covered : physical ≤ charged)
    (count : Usize) :
    (charged + count.val ≤ capacity → physical + count.val ≤ capacity ∧
      ∃ journal, Journal.new_with (storage capacity) count charged = ok (.Ok journal, charged + count.val) ∧
        JournalAt journal [] count.val) ∧
      (capacity < charged + count.val →
        Journal.new_with (storage capacity) count charged = ok (.Err ⟨⟩, charged)) := by
  constructor
  · intro fits
    exact ⟨by omega, journal_created _ (contents _) _ _ _ (alloc.vec.Vec.new (Option desc.prepared.Receipt))
      (by simp [storage, reserve, fits])⟩
  · intro full
    exact journal_denial _ _ _ _ _ (by simp [storage, reserve, Nat.not_le.mpr full])

private theorem initial_eq {initial : Residual} (cut : AtCut initial.prepared initial.attempted [] initial)
    {count : Usize} (count_eq : count.val = initial.prepared.tails.val.length + 1)
    {journal : Journal} (shape : JournalAt journal [] count.val) :
    (⟨initial.prepared, 0#usize, false, initial.attempted, journal⟩ : Residual) = initial := by
  have nextZero : initial.next = 0#usize := by
    apply UScalar.eq_of_val_eq
    exact cut.index
  have selected := cut.selected_zero cut.index
  have slots := shape.2.2.trans (by simpa only [count_eq] using cut.journal.2.2.symm)
  have filled : journal.filled = initial.journal.filled := by
    apply UScalar.eq_of_val_eq
    exact shape.2.1.trans cut.journal.2.1.symm
  have equal : journal = initial.journal := by
    cases journal
    cases h : initial.journal
    simp only [h] at slots filled
    congr 1
    apply Subtype.ext
    exact slots
  cases initial
  simp_all

open Minerva.Verification.Vave.ReceiptIndexedBind

/-- Two calls to the emitted start differ only in their initial quota usage.
One recovers the plan before entry. The other publishes the first append and
pauses at the next request. -/
theorem reclaim_changes_start (bit : Bool) :
    ∃ (run : Examples.Replay false bit true) (before : desc.Store) (count : Usize),
      let plan := run.start.prepared
      let owner := run.start.attempted
      let allocator := storage count.val
      Prepared.invocations plan = ok count ∧ 0 < count.val ∧ before.trace.val = [] ∧
      Prepared.start_backed allocator Examples.invoker plan before owner Examples.small count.val () =
        ok (.Err ⟨⟨⟩, plan, owner⟩, before, count.val, ()) ∧
      Prepared.start_backed allocator Examples.invoker plan before owner Examples.small 0 () =
        ok (.Ok (.Paused .PrefixLimit run.paused), run.middle, count.val, ()) ∧
      Journal.receipt run.paused.journal 0#usize = ok (some run.first) ∧
      run.middle.trace.val = [.Write 0#usize bit] := by
  obtain ⟨run⟩ := Examples.native_field_pause_resume false bit true
  obtain ⟨count, size, countEq, positive⟩ := compiled_count _ run.startCut.compiled
  have full : count.val < count.val + count.val := by omega
  obtain ⟨journal, created, shape⟩ := journal_created (storage count.val) (contents _) count 0 count.val
    (alloc.vec.Vec.new (Option desc.prepared.Receipt)) (by simp [storage, reserve])
  have entered : ∃ before : desc.Store, before.trace.val = [] ∧
      Residual.resume_with Examples.invoker run.start before Examples.small () =
        ok (.Paused .PrefixLimit run.paused, run.middle, ()) := by
    refine ⟨_, ?_, run.pauseRun.emitted⟩
    rfl
  obtain ⟨before, empty, resumed⟩ := entered
  refine ⟨run, before, count, size, positive, empty, ?_, ?_, run.initiallyRecorded, run.writes.1⟩
  · apply start_denial (size := size)
    simp [storage, reserve, Nat.not_le.mpr full]
  · have pause : Residual.resume_with Examples.invoker
        ⟨run.start.prepared, 0#usize, false, run.start.attempted, journal⟩ before Examples.small () =
          ok (.Paused .PrefixLimit run.paused, run.middle, ()) := by
      rw [initial_eq run.startCut countEq shape]
      exact resumed
    simp [Prepared.start_backed, size, created, pause]

end Minerva.Verification.ProjectionQuota

/-- info: 'Minerva.Verification.ProjectionQuota.charged_feasibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ProjectionQuota.charged_feasibility

/-- info: 'Minerva.Verification.ProjectionQuota.reclaim_changes_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ProjectionQuota.reclaim_changes_start
