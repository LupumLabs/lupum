import Issy.Emitted.Funs
import Issy.Emitted.Artifact
import Issy.Bound
import Vav.Cell.Proofs

/-! The extracted emitted function agrees with its checked subject and complete record. -/

namespace Issy.Emitted

open Aeneas Aeneas.Std Result vav_core
open MinervaExtract.ResultModel

theorem arity_exact : Artifact.arity = Subject.lowered.arity := rfl

theorem bytes_exact : Artifact.bytes = alloc.vec.Vec.deref Subject.bytes := rfl

theorem encoding_accepted :
    check.validate Subject.lowered.body 2#usize Artifact.arity Artifact.bytes = ok (.Ok ()) := by
  rw [arity_exact, bytes_exact]
  exact Subject.encoding_accepted

theorem emitted_return (first second : Bool) : issy_emitted.second first second = ok second := rfl

theorem subject_agrees (first second : Bool) :
    (do let value ← issy_emitted.second first second; ok (.Ok value)) = Subject.run first second := by
  rw [emitted_return, Subject.run_return]
  rfl

theorem scoped_return (first second : Bool) :
    issy_emitted.scoped_second first second = ok second := by
  cases first <;> rfl

theorem scoped_agrees (first second : Bool) :
    (do let value ← issy_emitted.scoped_second first second; ok (.Ok value)) =
      Subject.run first second := by
  rw [scoped_return, Subject.run_return]
  rfl

theorem record_agrees (first second : Bool) :
    Dependent.chain (Bound.continued first (Subject.captures second))
      (fun returned => ok (.Ok returned.2)) =
        (do let value ← issy_emitted.second first second; ok (.Ok value)) := by
  rw [Bound.continued_return, emitted_return]
  rfl

theorem bound_return (first second : Bool) (returned : record.Record Bool × Bool)
    (accepted : Bound.continued first (Subject.captures second) = ok (.Ok returned)) :
    Bound.Valid first second returned.1 ∧ issy_emitted.second first second = ok returned.2 := by
  rw [Bound.continued_return] at accepted
  cases accepted
  exact ⟨Bound.expected_valid first second, emitted_return first second⟩

theorem checked_return (candidate : Replay.Certificate) (checked : Replay.Checked candidate)
    (first second : Bool) :
    issy_emitted.second first second = ok (candidate.outcomes.get first second) := by
  rw [emitted_return, checked.complete]

theorem certified_erases (first second : Bool) :
    Dependent.chain (Subject.certified first second) (fun returned => ok (.Ok returned.val)) =
      (do let value ← issy_emitted.second first second; ok (.Ok value)) := by
  rw [Subject.certified_erases, subject_agrees]

theorem assertion_return (first second : Bool) :
    issy_emitted.implication_reflexive first second = ok true := by
  cases first <;> cases second <;> rfl

theorem replacement_return {F : Type} (enabled requested previous : Bool) (frame : F) :
    issy_emitted.replace_selected enabled requested (previous, frame) =
      ok ((previous, if enabled then requested else previous),
          (if enabled then requested else previous, frame)) := by
  cases enabled <;> rfl

/-- The complete observation agrees with the existing cell model, including the returned frame. -/
theorem replacement_agrees {F : Type} (enabled requested previous : Bool) (frame : F) :
    issy_emitted.replace_selected enabled requested (previous, frame) =
      (do
        let (receipt, state) ←
          vav_cell.framed (if enabled then requested else previous) (previous, frame)
        ok (Vav.Cell.observe receipt, state)) := by
  cases enabled <;> rfl


theorem sequential_replacement_return {F : Type}
    (first_enabled requested second_enabled previous : Bool) (frame : F) :
    issy_emitted.replace_twice first_enabled requested second_enabled (previous, frame) =
      let middle := if first_enabled then requested else previous
      let finalValue := if second_enabled then previous else middle
      ok (((previous, middle), (middle, finalValue)), (finalValue, frame)) := by
  simp [issy_emitted.replace_twice, replacement_return]

theorem fallible_replacement_return {F : Type}
    (enabled requested reject previous : Bool) (frame : F) :
    issy_emitted.try_replace_selected enabled requested reject (previous, frame) =
      let selected := if enabled then requested else previous
      ok ((if reject then core.result.Result.Err issy_emitted.SelectionError.Rejected
          else core.result.Result.Ok (previous, selected)), (selected, frame)) := by
  cases reject <;> simp [issy_emitted.try_replace_selected, replacement_return]

end Issy.Emitted

/-- info: 'Issy.Emitted.arity_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.arity_exact

/-- info: 'Issy.Emitted.bytes_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.bytes_exact

/-- info: 'Issy.Emitted.encoding_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.encoding_accepted

/-- info: 'Issy.Emitted.emitted_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Emitted.emitted_return

/-- info: 'Issy.Emitted.subject_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.subject_agrees

/-- info: 'Issy.Emitted.record_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.record_agrees

/-- info: 'Issy.Emitted.bound_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.bound_return

/-- info: 'Issy.Emitted.checked_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.checked_return

/-- info: 'Issy.Emitted.certified_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.certified_erases

/-- info: 'Issy.Emitted.Artifact.arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.Artifact.arity

/-- info: 'Issy.Emitted.Artifact.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.Artifact.bytes

/-- info: 'Issy.Emitted.scoped_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Emitted.scoped_return

/-- info: 'Issy.Emitted.scoped_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.scoped_agrees

/-- info: 'Issy.Emitted.assertion_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Emitted.assertion_return

/-- info: 'Issy.Emitted.replacement_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Emitted.replacement_return

/-- info: 'Issy.Emitted.replacement_agrees' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Emitted.replacement_agrees

/-- info: 'Issy.Emitted.sequential_replacement_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.sequential_replacement_return
/-- info: 'Issy.Emitted.fallible_replacement_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Emitted.fallible_replacement_return
