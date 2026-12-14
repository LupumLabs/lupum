/- Semantic guarded-release machine. This layer carries no Rust source claim. -/
import Aeneas

namespace GuardedRelease

universe u v w x y

variable {Progress : Type u} {Key : Type v} {O : Type w}

/-- The three gate regions at one scalar prefix. -/
inductive Disposition where
  | waiting
  | deliverable
  | stale
  deriving DecidableEq, Repr

/-- Event data stored under a proof-only occurrence key. -/
structure Occurrence (Source : Type u) (Descriptor : Type v) (Payload : Type w) where
  source : Source
  descriptor : Descriptor
  payload : Payload

/-- A finite key-indexed buffer makes duplicate occurrence keys unrepresentable. -/
structure Buffer (Key : Type u) (O : Type v) where
  lookup : Key → Option O
  support : List Key
  supported : ∀ key, lookup key ≠ none → key ∈ support

instance : CoeFun (Buffer Key O) (fun _ => Key → Option O) :=
  ⟨Buffer.lookup⟩

namespace Buffer

/-- Removes exactly one proof-keyed resident. -/
def remove [DecidableEq Key] (buffer : Buffer Key O) (key : Key) : Buffer Key O :=
  { lookup := fun query => if query = key then none else buffer query
    support := buffer.support
    supported := by
      intro query present
      by_cases same : query = key
      · subst query
        simp at present
      · apply buffer.supported query
        simpa [same] using present }

@[simp]
theorem remove_same [DecidableEq Key] (buffer : Buffer Key O) (key : Key) :
    remove buffer key key = none := by
  simp [remove]

@[simp]
theorem remove_other [DecidableEq Key] (buffer : Buffer Key O) {removed query : Key}
    (different : query ≠ removed) :
    remove buffer removed query = buffer query := by
  simp [remove, different]

end Buffer

/-- Complete scalar state needed by the theorem-only model. -/
structure Machine (Progress : Type u) (Key : Type v) (O : Type w) where
  progress : Progress
  pending : Buffer Key O

/-- The deterministic scalar rule and chooser. -/
structure Semantics (Progress : Type u) (Key : Type v) (O : Type w) where
  choose : Machine Progress Key O → Option Key
  disposition : Progress → O → Disposition
  advance : Progress → O → Progress

/-- Exact release label, including the proof occurrence key and progress edge. -/
structure ReleaseLabel (Progress : Type u) (Key : Type v) (O : Type w) where
  key : Key
  occurrence : O
  before : Progress
  after : Progress

/-- Facts observed at the first refused ordered attempt. -/
structure Refusal (Key : Type u) where
  key : Key
  present : Bool
  selected : Bool
  disposition : Option Disposition

/-- Totalized state-and-error result. Failure is sticky and retains the suffix. -/
inductive Outcome (Progress : Type u) (Key : Type v) (O : Type w) where
  | live
      (machine : Machine Progress Key O)
      (trace : List (ReleaseLabel Progress Key O))
  | halt
      (machine : Machine Progress Key O)
      (trace : List (ReleaseLabel Progress Key O))
      (refusal : Refusal Key)
      (remainder : List Key)

/-- One ordered transformer. A prior refusal only extends exact suffix accounting. -/
def transformOne [DecidableEq Key]
    (semantics : Semantics Progress Key O)
    (key : Key) :
    Outcome Progress Key O → Outcome Progress Key O
  | .halt machine trace refusal remainder =>
      .halt machine trace refusal (remainder ++ [key])
  | .live machine trace =>
      let selected := decide (semantics.choose machine = some key)
      match machine.pending key with
      | none =>
          .halt machine trace
            { key, present := false, selected, disposition := none }
            [key]
      | some occurrence =>
          let disposition := semantics.disposition machine.progress occurrence
          if selected && decide (disposition = .deliverable) then
            let nextProgress := semantics.advance machine.progress occurrence
            let nextMachine : Machine Progress Key O := {
              progress := nextProgress
              pending := Buffer.remove machine.pending key
            }
            let label : ReleaseLabel Progress Key O := {
              key
              occurrence
              before := machine.progress
              after := nextProgress
            }
            .live nextMachine (trace ++ [label])
          else
            .halt machine trace
              { key, present := true, selected, disposition := some disposition }
              [key]

/-- Transformer composition over an ordered input. -/
def transform [DecidableEq Key]
    (semantics : Semantics Progress Key O)
    (keys : List Key)
    (outcome : Outcome Progress Key O) : Outcome Progress Key O :=
  keys.foldl (fun current key => transformOne semantics key current) outcome

/-- Direct scalar interpreter, deliberately separate from `List.foldl`. -/
def attempt [DecidableEq Key]
    (semantics : Semantics Progress Key O) :
    Outcome Progress Key O → List Key → Outcome Progress Key O
  | outcome, [] => outcome
  | outcome, key :: keys =>
      attempt semantics (transformOne semantics key outcome) keys

/-- Ordered transformers compose exactly across concatenation. -/
theorem transform_append [DecidableEq Key]
    (semantics : Semantics Progress Key O)
    (left right : List Key)
    (outcome : Outcome Progress Key O) :
    transform semantics (left ++ right) outcome =
      transform semantics right (transform semantics left outcome) := by
  simp [transform, List.foldl_append]

/-- The composed transformers are adequate for the direct scalar interpreter. -/
theorem transform_eq_attempt [DecidableEq Key]
    (semantics : Semantics Progress Key O)
    (keys : List Key)
    (outcome : Outcome Progress Key O) :
    transform semantics keys outcome = attempt semantics outcome keys := by
  induction keys generalizing outcome with
  | nil => rfl
  | cons key keys ih =>
      change transform semantics keys (transformOne semantics key outcome) =
        attempt semantics (transformOne semantics key outcome) keys
      exact ih (transformOne semantics key outcome)

/-- Function composition of three ordered chunks is associative. -/
theorem transform_assoc [DecidableEq Key]
    (semantics : Semantics Progress Key O)
    (first second third : List Key)
    (outcome : Outcome Progress Key O) :
    transform semantics third
        (transform semantics second (transform semantics first outcome)) =
      transform semantics (first ++ second ++ third) outcome := by
  rw [transform_append, transform_append]

/-- info: 'GuardedRelease.Buffer.remove_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Buffer.remove_same

/-- info: 'GuardedRelease.Buffer.remove_other' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Buffer.remove_other

/-- info: 'GuardedRelease.transform_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.transform_append

/-- info: 'GuardedRelease.transform_eq_attempt' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.transform_eq_attempt

/-- info: 'GuardedRelease.transform_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.transform_assoc

end GuardedRelease
