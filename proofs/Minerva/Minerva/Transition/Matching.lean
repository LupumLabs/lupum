import Minerva.Transition.Execution

/-! A fixed selector folds recorded steps. Proofs certify its replies without selecting them. -/

namespace Minerva.Transition

open MinervaOrder.Spine

universe u v w x y z

/-- The selected word, reached abstract state and memory for the next reply. -/
structure Reply (S : Type u) (A : Type v) (M : Type w) where
  word : List A
  state : S
  memory : M

def Reply.append {S : Type u} {A : Type v} {M : Type w}
    (earlier suffix : Reply S A M) : Reply S A M :=
  ⟨earlier.word ++ suffix.word, suffix.state, suffix.memory⟩

/-- The declared information is the recorded step and current abstract state and memory.
No later trajectory or legality certificate is supplied to the selector. -/
structure Selector (C : Type u) (A : Type v) (D : Type w) (B : Type x) (M : Type y) where
  reply : C → D → M → A → C → Reply D B M

namespace Selector

variable {C : Type u} {A : Type v} {D : Type w} {B : Type x} {M : Type y}
    {O : Type z}

def run (selector : Selector C A D B M) {system : LTS C A} {first last : C}
    (execution : Execution system first last) (state : D) (memory : M) : Reply D B M :=
  match execution with
  | .nil _ => ⟨[], state, memory⟩
  | @Execution.cons _ _ _ first middle _ event _ rest =>
      let head := selector.reply first state memory event middle
      head.append (selector.run rest head.state head.memory)

/-- Appending an actual suffix resumes this same selector at its selected endpoint and memory. -/
theorem run_append (selector : Selector C A D B M) {system : LTS C A}
    {first middle last : C} (earlier : Execution system first middle)
    (suffix : Execution system middle last) (state : D) (memory : M) :
    selector.run (earlier.append suffix) state memory =
      (selector.run earlier state memory).append
        (selector.run suffix (selector.run earlier state memory).state
          (selector.run earlier state memory).memory) := by
  induction earlier generalizing state memory with
  | nil => rfl
  | cons event legal rest ih =>
      simp only [Execution.append, run]
      rw [ih]
      simp only [Reply.append, List.append_assoc]

/-- Every extended run keeps the already selected word, including empty matching fragments. -/
theorem word_prefix (selector : Selector C A D B M) {system : LTS C A}
    {first middle last : C} (earlier : Execution system first middle)
    (suffix : Execution system middle last) (state : D) (memory : M) :
    ∃ tail, (selector.run (earlier.append suffix) state memory).word =
      (selector.run earlier state memory).word ++ tail := by
  rw [run_append]
  exact ⟨_, rfl⟩

/-- Local certification is conditional on related states and a legal recorded step. -/
structure Correct (selector : Selector C A D B M) (concrete : LTS C A) (abstract : LTS D B)
    (related : C → D → M → Prop) (observeConcrete : A → List O)
    (observeAbstract : B → List O) : Prop where
  step : ∀ {first last : C} {state : D} {memory : M}, related first state memory →
    ∀ {event : A}, concrete.step first event last →
      let reply := selector.reply first state memory event last
      abstract.Path reply.word state reply.state ∧ related last reply.state reply.memory ∧
        observeConcrete event = reply.word.flatMap observeAbstract

/-- A single fold certifies every reached endpoint and its accumulated observations. -/
theorem Correct.run {selector : Selector C A D B M} {concrete : LTS C A}
    {abstract : LTS D B} {related : C → D → M → Prop}
    {observeConcrete : A → List O} {observeAbstract : B → List O}
    (correct : selector.Correct concrete abstract related observeConcrete observeAbstract)
    {first last : C} (execution : Execution concrete first last) {state : D} {memory : M}
    (initial : related first state memory) :
    let reply := selector.run execution state memory
    abstract.Path reply.word state reply.state ∧ related last reply.state reply.memory ∧
      execution.word.flatMap observeConcrete = reply.word.flatMap observeAbstract := by
  induction execution generalizing state memory with
  | nil => exact ⟨.nil _, initial, rfl⟩
  | cons event legal rest ih =>
      obtain ⟨headPath, headRelated, headObserved⟩ := correct.step initial legal
      obtain ⟨tailPath, tailRelated, tailObserved⟩ := ih headRelated
      refine ⟨headPath.append tailPath, tailRelated, ?_⟩
      change observeConcrete event ++ rest.word.flatMap observeConcrete =
        ((selector.reply _ state memory event _).word ++
          (selector.run rest (selector.reply _ state memory event _).state
            (selector.reply _ state memory event _).memory).word).flatMap observeAbstract
      rw [List.flatMap_append, headObserved, tailObserved]

end Selector
end Minerva.Transition

/-- info: 'Minerva.Transition.Selector.run_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Selector.run_append

/-- info: 'Minerva.Transition.Selector.word_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Selector.word_prefix

/-- info: 'Minerva.Transition.Selector.Correct.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Selector.Correct.run
