import Aeneas

/-! Partial correctness of the generated loops. Failure and divergence carry no witness. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow

def Returns (result : Result α) (post : α → Prop) : Prop :=
  ∀ value, result = ok value → post value

theorem returns_ok (value : α) (post : α → Prop) :
    Returns (ok value) post ↔ post value := by
  simp [Returns]

theorem returns_bind (first : Result α) (next : α → Result β) (post : β → Prop) :
    Returns (first >>= next) post ↔
      ∀ value, first = ok value → Returns (next value) post := by
  cases first <;> simp [Returns]

theorem returns_loop (body : α → Result (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop)
    (step : ∀ state, inv state → Returns (body state) (fun result =>
      match result with | .cont next => inv next | .done value => post value)) :
    ∀ state, inv state → Returns (loop body state) post := by
  apply loop.fixpoint_induct body
    (motive := fun run => ∀ state, inv state → Returns (run state) post)
  · apply Lean.Order.admissible_pi_apply (fun state result => inv state → Returns result post)
    intro state
    apply Lean.Order.admissible_flatOrder
    simp [Returns]
  · intro run ih state valid value returned
    cases executed : body state with
    | fail error => simp [executed] at returned
    | div => simp [executed] at returned
    | ok result =>
      have preserved := step state valid result executed
      cases result with
      | cont next => exact ih next preserved value (by simpa [executed] using returned)
      | done result =>
        simp only [executed, Result.ok.injEq] at returned
        exact returned ▸ preserved

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.returns_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.returns_ok
/-- info: 'Minerva.Verification.KripkeQuiver.returns_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.returns_bind
/-- info: 'Minerva.Verification.KripkeQuiver.returns_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.returns_loop
