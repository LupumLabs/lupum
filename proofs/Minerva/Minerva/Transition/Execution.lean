import MinervaOrder.Spine

/-! Recorded finite trajectories retain states and labels as data; legality remains a proof. -/

namespace Minerva.Transition

open MinervaOrder.Spine

universe u v

/-- Unlike `LTS.Path`, a trajectory can be eliminated into computational data. -/
inductive Execution {S : Type u} {A : Type v} (system : LTS S A) : S → S → Type (max u v)
  | nil (state : S) : Execution system state state
  | cons {first middle last : S} (event : A) (legal : system.step first event middle)
      (rest : Execution system middle last) : Execution system first last

namespace Execution

variable {S : Type u} {A : Type v} {system : LTS S A}

def word {first last : S} : Execution system first last → List A
  | .nil _ => []
  | .cons event _ rest => event :: rest.word

def append {first middle last : S} (earlier : Execution system first middle)
    (suffix : Execution system middle last) : Execution system first last :=
  match earlier with
  | .nil _ => suffix
  | .cons event legal rest => .cons event legal (rest.append suffix)

/-- Forgetting data yields the canonical path certificate, without choosing a path. -/
theorem path {first last : S} (execution : Execution system first last) :
    system.Path execution.word first last := by
  induction execution with
  | nil state => exact .nil state
  | cons event legal rest ih => exact .cons legal ih

theorem word_append {first middle last : S} (earlier : Execution system first middle)
    (suffix : Execution system middle last) :
    (earlier.append suffix).word = earlier.word ++ suffix.word := by
  induction earlier with
  | nil => rfl
  | cons event legal rest ih => exact congrArg (event :: ·) (ih suffix)

theorem append_assoc {first second third last : S}
    (one : Execution system first second) (two : Execution system second third)
    (three : Execution system third last) :
    (one.append two).append three = one.append (two.append three) := by
  induction one with
  | nil => rfl
  | cons event legal rest ih => exact congrArg (Execution.cons event legal) (ih two)

end Execution
end Minerva.Transition

/-- info: 'Minerva.Transition.Execution.path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Execution.path

/-- info: 'Minerva.Transition.Execution.word_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Execution.word_append

/-- info: 'Minerva.Transition.Execution.append_assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Execution.append_assoc
