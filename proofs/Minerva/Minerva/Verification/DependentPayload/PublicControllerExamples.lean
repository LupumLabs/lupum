import Minerva.Verification.DependentPayload.PublicController

/-!
Named controls for the extracted P2 chooser. The negative theorems quantify over
all selectors on the indicated current observation. They establish local
indistinguishability obstructions, not a finite-game synthesis or native history
realization theorem. The same-prefix/history obligations remain the model.
-/

namespace Minerva.Verification.DependentPayload.PublicController.Examples

open Aeneas Aeneas.Std Result
open public_controller

/-- Coarse phase and FIFO contain neither target equality nor current bits. -/
def coarse (boundary : Boundary) : Nat × Result Control :=
  (match boundary with
   | .Returning _ => 0
   | .Maintaining _ => 1
   | .Retiring _ => 2
   | .Using _ => 3,
   before boundary)

/-- H2 retains exactly the licensed equality class and public bookkeeping. -/
def equalityOnly (boundary : Boundary) : Result Control × Result Request :=
  (before boundary, request boundary)

/-- With both epochs open, two targets have equal coarse observations and force
different successful codes; Unavailable has neither exact domain. -/
theorem coarse_target_control :
    let first := Boundary.Using (.Both01 true true .Slot0)
    let second := Boundary.Using (.Both01 true true .Slot1)
    coarse first = coarse second ∧
      choose first = ok .Enter0 ∧ choose second = ok .Enter1 ∧
      ¬ CodeDomain (.Both01 true true) (.Use true false) .Unavailable ∧
      ¬ CodeDomain (.Both01 true true) (.Use false true) .Unavailable := by
  simp [coarse, before, choose, CodeDomain, IsUse, EntryAvailable, mode, fifo, permission]

theorem no_coarse_selector :
    ¬ ∃ selector : (Nat × Result Control) → ReplyCode,
      ∀ (store : Store) (input : Request) (boundary : Boundary),
        observe store input = ok (some boundary) →
        CodeDomain store input (selector (coarse boundary)) := by
  rintro ⟨selector, correct⟩
  have left := (choose_exact (store := .Both01 true true) (input := .Use true false)
    (boundary := .Using (.Both01 true true .Slot0)) rfl _).mpr
    (correct _ _ _ rfl)
  have right := (choose_exact (store := .Both01 true true) (input := .Use false true)
    (boundary := .Using (.Both01 true true .Slot1)) rfl _).mpr
    (correct _ _ _ rfl)
  have leftCode : ReplyCode.Enter0 = selector (3, ok .Both01) := by
    simpa [choose, coarse, before] using left
  have rightCode : ReplyCode.Enter1 = selector (3, ok .Both01) := by
    simpa [choose, coarse, before] using right
  cases leftCode.trans rightCode.symm

/-- The same equality target before and after revocation requires incompatible
codes. An original return receipt cannot repair this absent observation. -/
theorem hidden_revocation_control :
    let first := Boundary.Using (.Only0 true true)
    let second := Boundary.Using (.Only0 false true)
    equalityOnly first = equalityOnly second ∧
      choose first = ok .Enter0 ∧ choose second = ok .Unavailable ∧
      observe (.Only0 true) .Maintain = observe (.Only0 false) .Maintain := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem no_equality_only_selector :
    ¬ ∃ selector : (Result Control × Result Request) → ReplyCode,
      ∀ (store : Store) (input : Request) (boundary : Boundary),
        observe store input = ok (some boundary) →
        CodeDomain store input (selector (equalityOnly boundary)) := by
  rintro ⟨selector, correct⟩
  have left := (choose_exact (store := .Only0 true) (input := .Use true false)
    (boundary := .Using (.Only0 true true)) rfl _).mpr (correct _ _ _ rfl)
  have right := (choose_exact (store := .Only0 false) (input := .Use true false)
    (boundary := .Using (.Only0 false true)) rfl _).mpr (correct _ _ _ rfl)
  have leftCode : ReplyCode.Enter0 = selector (ok .Only0, ok (.Use true false)) := by
    simpa [choose, equalityOnly, before, request] using left
  have rightCode : ReplyCode.Unavailable = selector (ok .Only0, ok (.Use true false)) := by
    simpa [choose, equalityOnly, before, request] using right
  cases leftCode.trans rightCode.symm

/-- A miss is admitted even in an open store; closed epochs remain enrolled. -/
theorem misses_and_closed_epochs_are_admitted :
    observe (.Both10 true true) (.Use false false) =
      ok (some (.Using (.Both10 true true .Miss))) ∧
    observe (.Both10 false false) (.Use true false) =
      ok (some (.Using (.Both10 false false .Slot0))) ∧
    choose (.Using (.Both10 false false .Slot0)) = ok .Unavailable ∧
    choose (.Retiring .Both10) = ok .Drop1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Retirement followed by first-free enrollment retains chronological order. -/
theorem retirement_and_refill_control :
    next_control (.Retiring .Both01) = ok .Only1 ∧
    next_control (.Returning .Only1) = ok .Both10 ∧
    choose (.Returning .Only1) = ok .Keep0 ∧
    choose (.Retiring .Both10) = ok .Drop1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Different dependent types need neither equality nor cross-fibre transport.
This control instantiates the universal factorization at an actual Use code. -/
theorem different_fibres_same_enter {First : Type u} {Second : Type v}
    (first : First) (second : Second) :
    chooseWithFibre (Fibre := fun _ => First)
      ⟨.Using (.Both01 true true .Slot1), first⟩ = ok .Enter1 ∧
    chooseWithFibre (Fibre := fun _ => First)
      ⟨.Using (.Both01 true true .Slot1), first⟩ =
    chooseWithFibre (Fibre := fun _ => Second)
      ⟨.Using (.Both01 true true .Slot1), second⟩ :=
  ⟨rfl, same_public_different_fibres _ _ rfl⟩

end Minerva.Verification.DependentPayload.PublicController.Examples
/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.coarse' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.coarse

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.equalityOnly' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.equalityOnly

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.coarse_target_control' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.coarse_target_control

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.no_coarse_selector' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.no_coarse_selector

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.hidden_revocation_control' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.hidden_revocation_control

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.no_equality_only_selector' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.no_equality_only_selector

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.misses_and_closed_epochs_are_admitted' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.misses_and_closed_epochs_are_admitted

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.retirement_and_refill_control' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.retirement_and_refill_control

/-- info: 'Minerva.Verification.DependentPayload.PublicController.Examples.different_fibres_same_enter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicController.Examples.different_fibres_same_enter
