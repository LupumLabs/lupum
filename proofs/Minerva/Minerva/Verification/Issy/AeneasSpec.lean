import Aeneas.Std.WP

namespace Minerva.Verification.Issy.AeneasSpec

open Aeneas.Std

/-! Constructive proofs over Aeneas's specification interface preserve Issy's
Boolean axiom policy. The pinned conversion and consequence lemmas exceed it. -/

theorem of_eq_ok {α : Type} {execution : Result α} {value : α}
    (exact : execution = .ok value) : WP.spec execution (fun outcome => outcome = value) := by
  rw [exact]
  rfl

theorem to_eq_ok {α : Type} {execution : Result α} {value : α}
    (verified : WP.spec execution (fun outcome => outcome = value)) : execution = .ok value := by
  cases execution with
  | ok outcome => exact congrArg Result.ok verified
  | fail _ => exact False.elim verified
  | div => exact False.elim verified

theorem consequence {α : Type} {execution : Result α} {before after : α → Prop}
    (verified : WP.spec execution before) (implies : ∀ outcome, before outcome → after outcome) :
    WP.spec execution after := by
  cases execution with
  | ok value => exact implies value verified
  | fail _ => exact False.elim verified
  | div => exact False.elim verified

theorem project_to_eq_ok {α β : Type} {execution : Result α} (observe : α → β) {value : β}
    (verified : WP.spec execution (fun outcome => observe outcome = value)) :
    Aeneas.Std.bind execution (fun outcome => Result.ok (observe outcome)) = .ok value := by
  cases execution with
  | ok outcome => exact congrArg Result.ok verified
  | fail _ => exact False.elim verified
  | div => exact False.elim verified

end Minerva.Verification.Issy.AeneasSpec

/-- info: 'Minerva.Verification.Issy.AeneasSpec.of_eq_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasSpec.of_eq_ok

/-- info: 'Minerva.Verification.Issy.AeneasSpec.to_eq_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasSpec.to_eq_ok

/-- info: 'Minerva.Verification.Issy.AeneasSpec.consequence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasSpec.consequence

/-- info: 'Minerva.Verification.Issy.AeneasSpec.project_to_eq_ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasSpec.project_to_eq_ok
