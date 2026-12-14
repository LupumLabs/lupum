import Minerva.Integration.PetriAdmission
import Petri.Firing

/-!
# Admission candidates returned by the generated firing kernel

Row agreement and a bijective layout identify every source coordinate. These
laws concern the returned preparation buffer, not publication of that candidate
or transfer of native authority. The caller must establish the layout and rows.
-/

namespace Minerva.Verification.PetriAdmission

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Minerva.Integration.PetriAdmission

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

/-- Conservation supplies the word bound; only admission and budget remain. -/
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

theorem prepare_budget (rows : RowsAgree marking pre post scratch layout action)
    (enabled : Enabled net (read layout marking) action) :
    firing.prepare marking pre post 0#u64 scratch = ok (.Err .Budget, scratch) := by
  obtain ⟨result, returned, _, exhausted, _⟩ := Petri.prepare_spec marking pre post scratch 0#u64
    rows.preWidth rows.postWidth rows.scratchWidth
  rw [exhausted ((available_iff rows).mpr enabled) rfl] at returned
  exact returned

/-- Refusal preserves scratch, even when the supplied budget is also exhausted. -/
theorem decided_prepare_disabled (rows : RowsAgree marking pre post scratch layout action)
    (conserved : Conserved (read layout marking))
    (decided : 1 ≤ read layout marking .released + read layout marking .cancelled)
    (decision : action = .release ∨ action = .cancel) :
    firing.prepare marking pre post remaining scratch = ok (.Err .Disabled, scratch) := by
  apply prepare_disabled rows
  obtain ⟨noRelease, noCancel⟩ := decided_blocks conserved decided
  rcases decision with rfl | rfl
  · exact noRelease
  · exact noCancel

end Minerva.Verification.PetriAdmission

/-- info: 'Minerva.Verification.PetriAdmission.available_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.available_iff

/-- info: 'Minerva.Verification.PetriAdmission.prepare_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.prepare_realizes

/-- info: 'Minerva.Verification.PetriAdmission.prepare_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.prepare_conserved

/-- info: 'Minerva.Verification.PetriAdmission.prepare_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.prepare_exists

/-- info: 'Minerva.Verification.PetriAdmission.prepare_disabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.prepare_disabled

/-- info: 'Minerva.Verification.PetriAdmission.prepare_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.prepare_budget

/-- info: 'Minerva.Verification.PetriAdmission.decided_prepare_disabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAdmission.decided_prepare_disabled
