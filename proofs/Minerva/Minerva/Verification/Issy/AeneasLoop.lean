import Aeneas.Std.WP
import MinervaOrder.Spine

/-! Finite continuation paths and their terminal denotations in the Aeneas loop. -/

namespace Minerva.Verification.Issy.AeneasLoop

open Aeneas Aeneas.Std MinervaOrder.Spine

def system {α β : Type} (body : α → Result (ControlFlow α β)) : LTS α α where
  step before event after := event = before ∧ body before = .ok (.cont after)

def stop {α β : Type} : Result β → Result (ControlFlow α β)
  | .ok value => .ok (.done value)
  | .fail error => .fail error
  | .div => .div

theorem path_eq {α β : Type} {body : α → Result (ControlFlow α β)}
    {word : List α} {first last : α} (path : (system body).Path word first last) :
    loop body first = loop body last := by
  induction path with
  | nil => rfl
  | cons step _ ih =>
    conv_lhs => rw [loop, step.2]
    exact ih

theorem erasure {α β : Type} {body : α → Result (ControlFlow α β)}
    {word : List α} {first last : α} {result : Result β}
    (path : (system body).Path word first last) (ended : body last = stop result) :
    loop body first = result := by
  rw [path_eq path, loop, ended]
  cases result <;> rfl

theorem stop_terminal {α β : Type} {body : α → Result (ControlFlow α β)}
    {last : α} {result : Result β} (ended : body last = stop result) :
    (system body).Terminal last := by
  intro event after step
  have incompatible := ended.symm.trans step.2
  cases result <;> cases incompatible

theorem exists_path {α β : Type} (body : α → Result (ControlFlow α β))
    (measure : α → Nat) (valid : α → Prop)
    (decreases : ∀ before after, valid before → body before = .ok (.cont after) →
      valid after ∧ measure after < measure before)
    (first : α) (admitted : valid first) :
    ∃ word last result, (system body).Path word first last ∧ valid last ∧
      body last = stop result ∧ word.length ≤ measure first := by
  generalize size : measure first = fuel
  induction fuel using Nat.strong_induction_on generalizing first with
  | h fuel ih =>
    cases attempted : body first with
    | fail error => exact ⟨[], first, .fail error, .nil _, admitted, attempted, by simp⟩
    | div => exact ⟨[], first, .div, .nil _, admitted, attempted, by simp⟩
    | ok flow =>
      cases flow with
      | done value => exact ⟨[], first, .ok value, .nil _, admitted, attempted, by simp⟩
      | cont after =>
        obtain ⟨validAfter, smaller⟩ := decreases first after admitted attempted
        obtain ⟨word, last, result, path, validLast, ended, bound⟩ :=
          ih (measure after) (by omega) after validAfter rfl
        exact ⟨first :: word, last, result, .cons ⟨rfl, attempted⟩ path,
          validLast, ended, by simp only [List.length_cons]; omega⟩

end Minerva.Verification.Issy.AeneasLoop

/-- info: 'Minerva.Verification.Issy.AeneasLoop.path_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.path_eq

/-- info: 'Minerva.Verification.Issy.AeneasLoop.erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.erasure

/-- info: 'Minerva.Verification.Issy.AeneasLoop.stop_terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.stop_terminal

/-- info: 'Minerva.Verification.Issy.AeneasLoop.exists_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.exists_path

/-! Completed body calls include the final returning body. Failure and divergence
retain the continuation state and supply no returned edge. -/

namespace Minerva.Verification.Issy.AeneasLoop

open Aeneas Aeneas.Std MinervaOrder.Spine

def callSystem {α β : Type} (body : α → Result (ControlFlow α β)) :
    LTS (ControlFlow α β) α where
  step before input after := before = .cont input ∧ body input = .ok after

theorem returned_terminal {α β : Type} (body : α → Result (ControlFlow α β)) (value : β) :
    (callSystem body).Terminal (.done value) := by
  intro input after step
  cases step.1

theorem failure_terminal {α β : Type} {body : α → Result (ControlFlow α β)}
    {input : α} {error : Error} (failed : body input = .fail error) :
    (callSystem body).Terminal (.cont input) := by
  rintro other after ⟨same, returned⟩
  cases ControlFlow.cont.inj same
  simp [failed] at returned

theorem divergence_terminal {α β : Type} {body : α → Result (ControlFlow α β)}
    {input : α} (diverged : body input = .div) :
    (callSystem body).Terminal (.cont input) := by
  rintro other after ⟨same, returned⟩
  cases ControlFlow.cont.inj same
  simp [diverged] at returned

theorem continuation_calls {α β : Type} {body : α → Result (ControlFlow α β)}
    {word : List α} {first last : α} (path : (system body).Path word first last) :
    (callSystem body).Path word (.cont first) (.cont last) := by
  induction path with
  | nil => exact .nil _
  | cons step _ ih => exact .cons ⟨congrArg ControlFlow.cont step.1.symm, step.1 ▸ step.2⟩ ih

theorem returned_calls {α β : Type} {body : α → Result (ControlFlow α β)}
    {word : List α} {first last : α} {value : β}
    (path : (system body).Path word first last) (returned : body last = .ok (.done value)) :
    (callSystem body).Path (word ++ [last]) (.cont first) (.done value) :=
  (continuation_calls path).snoc ⟨rfl, returned⟩

def denotation {α β : Type} (body : α → Result (ControlFlow α β)) : ControlFlow α β → Result β
  | .cont input => loop body input
  | .done value => .ok value

theorem call_denotation {α β : Type} {body : α → Result (ControlFlow α β)}
    {before after : ControlFlow α β} {input : α}
    (step : (callSystem body).step before input after) :
    denotation body before = denotation body after := by
  rcases step with ⟨rfl, returned⟩
  change loop body input = denotation body after
  rw [loop, returned]
  cases after <;> rfl

theorem calls_denotation {α β : Type} {body : α → Result (ControlFlow α β)}
    {before after : ControlFlow α β} {word : List α}
    (path : (callSystem body).Path word before after) :
    denotation body before = denotation body after := by
  induction path with
  | nil => rfl
  | cons step _ ih => exact (call_denotation step).trans ih

theorem returned_erasure {α β : Type} {body : α → Result (ControlFlow α β)}
    {first : α} {value : β} {word : List α}
    (path : (callSystem body).Path word (.cont first) (.done value)) :
    loop body first = .ok value := calls_denotation path

end Minerva.Verification.Issy.AeneasLoop

/-- info: 'Minerva.Verification.Issy.AeneasLoop.returned_terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.returned_terminal

/-- info: 'Minerva.Verification.Issy.AeneasLoop.failure_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.failure_terminal

/-- info: 'Minerva.Verification.Issy.AeneasLoop.divergence_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.divergence_terminal

/-- info: 'Minerva.Verification.Issy.AeneasLoop.continuation_calls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.continuation_calls

/-- info: 'Minerva.Verification.Issy.AeneasLoop.returned_calls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.returned_calls

/-- info: 'Minerva.Verification.Issy.AeneasLoop.call_denotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.call_denotation

/-- info: 'Minerva.Verification.Issy.AeneasLoop.calls_denotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.calls_denotation

/-- info: 'Minerva.Verification.Issy.AeneasLoop.returned_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.AeneasLoop.returned_erasure
