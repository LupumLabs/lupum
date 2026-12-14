import Minerva.Integration.PetriSupervision
import Minerva.Verification.PetriPreparation
import Petri.Firing

/-!
# Composed supervision at the generated preparation boundary

The bijective layout restricts this adapter to finitely many requirements.
Complete row and layout agreement are caller obligations. These laws constrain
the actual returned candidate and restoration callback. They do not interpret
native capabilities, authenticate observations or establish translation adequacy.
-/

namespace Minerva.Verification.PetriSupervision

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet
open Minerva.Integration.PetriSupervision

variable {A C : Type*} [DecidableEq A] [DecidableEq C]

def read {width : ℕ} (layout : Fin width ≃ Place A C) (row : Slice Std.U64) : Place A C → ℕ :=
  fun p => Petri.count row (layout.symm p).val

structure RowsAgree (marking pre post scratch : Slice Std.U64)
    (layout : Fin marking.val.length ≃ Place A C) (action : Action A C) : Prop where
  preWidth : pre.val.length = marking.val.length
  postWidth : post.val.length = marking.val.length
  scratchWidth : scratch.val.length = marking.val.length
  preEq : ∀ p, net.pre (layout p) action = Petri.count pre p.val
  postEq : ∀ p, net.post (layout p) action = Petri.count post p.val

variable {marking pre post scratch candidate : Slice Std.U64}
  {layout : Fin marking.val.length ≃ Place A C} {action : Action A C} {remaining : Std.U64}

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

theorem prepared_release_requires
    (rows : RowsAgree marking pre post scratch layout (.inr .release))
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), candidate)) :
    1 ≤ admission (read layout marking) .undecided ∧
      (∀ r, 1 ≤ admission (read layout marking) (.ready r)) ∧
      1 ≤ cleanup (read layout marking) .starting ∧ 1 ≤ cleanup (read layout marking) .live := by
  obtain ⟨_, _, enabled, _⟩ := prepare_realizes rows returned
  exact (release_enabled_iff _).mp enabled

theorem revoked_release_refused
    (rows : RowsAgree marking pre post scratch layout (.inr .release))
    (conserved : Conserved (read layout marking))
    (revoked : 1 ≤ cleanup (read layout marking) .revoked) :
    firing.prepare marking pre post remaining scratch = ok (.Err .Disabled, scratch) :=
  prepare_disabled rows (no_release_after_revocation (.nil _) conserved revoked)

theorem decided_release_refused
    (rows : RowsAgree marking pre post scratch layout (.inr .release))
    (conserved : Conserved (read layout marking))
    (decided : 1 ≤ admission (read layout marking) .released +
      admission (read layout marking) .cancelled) :
    firing.prepare marking pre post remaining scratch = ok (.Err .Disabled, scratch) :=
  prepare_disabled rows (no_release_after_decision (.nil _) conserved decided).1

end Minerva.Verification.PetriSupervision

/-- info: 'Minerva.Verification.PetriSupervision.available_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.available_iff

/-- info: 'Minerva.Verification.PetriSupervision.prepare_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.prepare_realizes

/-- info: 'Minerva.Verification.PetriSupervision.prepare_conserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.prepare_conserved

/-- info: 'Minerva.Verification.PetriSupervision.prepare_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.prepare_exists

/-- info: 'Minerva.Verification.PetriSupervision.prepare_disabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.prepare_disabled

/-- info: 'Minerva.Verification.PetriSupervision.prepared_release_requires' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.prepared_release_requires

/-- info: 'Minerva.Verification.PetriSupervision.revoked_release_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.revoked_release_refused

/-- info: 'Minerva.Verification.PetriSupervision.decided_release_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriSupervision.decided_release_refused
