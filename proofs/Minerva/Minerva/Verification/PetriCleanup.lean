import Minerva.Integration.PetriCleanup
import Minerva.Verification.PetriPreparation
import Petri.Firing

/-!
# Cleanup decisions at the generated preparation boundary

The bijective layout restricts this adapter to finitely many requirements.
Complete row and layout agreement are caller obligations. These laws constrain
the actual returned candidate and restoration callback. They do not interpret
native capabilities, authenticate observations or establish translation adequacy.
-/

namespace Minerva.Verification.PetriCleanup

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Minerva.Integration.PetriCleanup

variable {R : Type*} [DecidableEq R]

def read {width : ℕ} (layout : Fin width ≃ Place R) (row : Slice Std.U64) : Place R → ℕ :=
  fun p => Petri.count row (layout.symm p).val

structure RowsAgree (marking pre post scratch : Slice Std.U64)
    (layout : Fin marking.val.length ≃ Place R) (action : Action R) : Prop where
  preWidth : pre.val.length = marking.val.length
  postWidth : post.val.length = marking.val.length
  scratchWidth : scratch.val.length = marking.val.length
  preEq : ∀ p, net.pre (layout p) action = Petri.count pre p.val
  postEq : ∀ p, net.post (layout p) action = Petri.count post p.val

variable {marking pre post scratch candidate : Slice Std.U64}
  {layout : Fin marking.val.length ≃ Place R} {action : Action R} {remaining : Std.U64}

theorem available_iff (rows : RowsAgree marking pre post scratch layout action) :
    Petri.Available marking pre ↔ Enabled net (read layout marking) action := by
  constructor
  · intro available p
    have input := available (layout.symm p).val (layout.symm p).isLt
    rw [← rows.preEq] at input
    simpa [read] using input
  · intro enabled i hi
    have input := enabled (layout ⟨i, hi⟩)
    simpa only [read, Equiv.symm_apply_apply, rows.preEq] using input

theorem prepare_realizes (rows : RowsAgree marking pre post scratch layout action)
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), candidate)) :
    candidate.val.length = marking.val.length ∧ remaining ≠ 0#u64 ∧
      ∃ enabled : Enabled net (read layout marking) action,
        read layout candidate = fire net (read layout marking) action enabled := by
  obtain ⟨available, budget, written⟩ := Petri.prepare_success_spec
    marking pre post scratch candidate remaining rows.preWidth rows.postWidth rows.scratchWidth returned
  have enabled := (available_iff rows).mp available
  refine ⟨written.width, budget, enabled, ?_⟩
  funext p
  have output := written.before (layout.symm p).val (layout.symm p).isLt
  change Petri.count candidate (layout.symm p).val = _
  rw [output]
  simp only [Petri.balance, fire, read, ← rows.preEq, ← rows.postEq,
    Equiv.apply_symm_apply]

theorem prepare_conserved (rows : RowsAgree marking pre post scratch layout action)
    (conserved : Conserved (read layout marking))
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), candidate)) :
    Conserved (read layout candidate) := by
  obtain ⟨_, _, enabled, equation⟩ := prepare_realizes rows returned
  rw [equation]
  exact fire_conserved conserved enabled

theorem prepare_exists (rows : RowsAgree marking pre post scratch layout action)
    (conserved : Conserved (read layout marking))
    (enabled : Enabled net (read layout marking) action) (budget : remaining ≠ 0#u64) :
    ∃ candidate, firing.prepare marking pre post remaining scratch = ok (.Ok (), candidate) ∧
      Conserved (read layout candidate) := by
  have available := (available_iff rows).mpr enabled
  have fits : ∀ i, i < marking.val.length → Petri.balance marking pre post i ≤ U64.max := by
    intro i hi
    have bound := conserved_bound (fire_conserved conserved enabled) (layout ⟨i, hi⟩)
    simp only [fire, read, Equiv.symm_apply_apply, rows.preEq, rows.postEq] at bound
    have word : 1 ≤ U64.max := by scalar_tac
    exact Nat.le_trans bound word
  obtain ⟨candidate, returned, _⟩ := Petri.prepare_success marking pre post scratch remaining
    rows.preWidth rows.postWidth rows.scratchWidth available budget fits
  exact ⟨candidate, returned, prepare_conserved rows conserved returned⟩

theorem prepare_disabled (rows : RowsAgree marking pre post scratch layout action)
    (disabled : ¬Enabled net (read layout marking) action) :
    firing.prepare marking pre post remaining scratch = ok (.Err .Disabled, scratch) := by
  obtain ⟨result, returned, refused, _⟩ := Petri.prepare_spec marking pre post scratch remaining
    rows.preWidth rows.postWidth rows.scratchWidth
  rw [refused (fun available => disabled ((available_iff rows).mp available))] at returned
  exact returned

theorem revoked_release_refused (rows : RowsAgree marking pre post scratch layout .release)
    (conserved : Conserved (read layout marking)) (revoked : 1 ≤ read layout marking .revoked) :
    firing.prepare marking pre post remaining scratch = ok (.Err .Disabled, scratch) :=
  prepare_disabled rows (revoked_blocks_release conserved revoked)

theorem consumed_signal_refused (rows : RowsAgree marking pre post scratch layout .signal)
    (consumed : read layout marking .unreaped = 0) :
    firing.prepare marking pre post remaining scratch = ok (.Err .Disabled, scratch) :=
  prepare_disabled rows (consumed_blocks_signal consumed)

theorem pending_completion_refused (rows : RowsAgree marking pre post scratch layout .complete)
    (conserved : Conserved (read layout marking)) (r : R)
    (pending : 1 ≤ read layout marking (.pending r)) :
    firing.prepare marking pre post remaining scratch = ok (.Err .Disabled, scratch) :=
  prepare_disabled rows (pending_blocks_completion conserved r pending)

theorem prepared_completion_requires (rows : RowsAgree marking pre post scratch layout .complete)
    (conserved : Conserved (read layout marking))
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), candidate)) :
    read layout marking .cleaning = 1 ∧ read layout marking .unreaped = 0 ∧
      read layout marking .reaped = 1 ∧
      ∀ r, read layout marking (.pending r) = 0 ∧ read layout marking (.settled r) = 1 := by
  obtain ⟨_, _, enabled, _⟩ := prepare_realizes rows returned
  obtain ⟨cleaning, reaped, settled⟩ := (complete_enabled_iff _).mp enabled
  have phase := conserved.phase
  have identity := conserved.identity
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro r
  have obligation := conserved.obligations r
  have done := settled r
  omega

/-- A refused selection restores every field of the original generated owner. -/
theorem disabled_restores_source {X : Type} (source : execution.PetriExecution X)
    (index : Std.Usize) (row : PetriTransition)
    (layout : Fin source.state.marking.val.length ≃ Place R) (action : Action R)
    (selected : PetriNet.transition source.net index = ok (.Ok row))
    (rows : RowsAgree (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      (alloc.vec.Vec.deref source.state.candidate) layout action)
    (disabled : ¬Enabled net (read layout (alloc.vec.Vec.deref source.state.marking)) action) :
    execution.PetriExecution.prepare source index = ok (.Err .Disabled, fun _ => source) := by
  have refused := prepare_disabled (remaining := source.state.remaining) rows disabled
  have restored : PetriPreparation.withScratch source
      (alloc.vec.Vec.deref source.state.candidate) = source := by
    rcases source with ⟨sourceNet, ⟨sourceMarking, sourceCandidate, localState, budget⟩⟩
    rcases sourceCandidate with ⟨values, bounded⟩
    rfl
  simpa only [restored] using
    PetriPreparation.prepare_refused source index row _ .Disabled selected refused

end Minerva.Verification.PetriCleanup

/-- info: 'Minerva.Verification.PetriCleanup.available_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.available_iff

/-- info: 'Minerva.Verification.PetriCleanup.prepare_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.prepare_realizes

/-- info: 'Minerva.Verification.PetriCleanup.prepare_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.prepare_conserved

/-- info: 'Minerva.Verification.PetriCleanup.prepare_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.prepare_exists

/-- info: 'Minerva.Verification.PetriCleanup.prepare_disabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.prepare_disabled

/-- info: 'Minerva.Verification.PetriCleanup.revoked_release_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.revoked_release_refused

/-- info: 'Minerva.Verification.PetriCleanup.consumed_signal_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.consumed_signal_refused

/-- info: 'Minerva.Verification.PetriCleanup.pending_completion_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.pending_completion_refused

/-- info: 'Minerva.Verification.PetriCleanup.prepared_completion_requires' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.prepared_completion_requires

/-- info: 'Minerva.Verification.PetriCleanup.disabled_restores_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCleanup.disabled_restores_source
