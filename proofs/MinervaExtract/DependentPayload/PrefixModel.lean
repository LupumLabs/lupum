import DependentPayload.Model

namespace DependentPayload.Prefix

open Aeneas Aeneas.Std dependent_payload

inductive Summary (A : Type) where
  | complete (cost : ℕ) (value : A)
  | rejected (cost : ℕ)
  /-- The invalid atom's own charge follows this prefix. -/
  | invalid (preceding : ℕ) (atom : Usize)

def stamp {A : Type} (cost : ℕ) : Summary A → Summary A
  | .complete rest value => .complete (cost + rest) value
  | .rejected rest => .rejected (cost + rest)
  | .invalid preceding atom => .invalid (cost + preceding) atom

def bind {A B : Type} : Summary A → (A → Summary B) → Summary B
  | .complete cost value, next => stamp cost (next value)
  | .rejected cost, _ => .rejected cost
  | .invalid preceding atom, _ => .invalid preceding atom

def paid {A : Type} (cost budget : ℕ) (result : core.result.Result A PackError) : Outcome A :=
  if cost ≤ budget then (result, budget - cost) else (.Err .WorkBudget, 0)

def dispatch {A : Type} : Summary A → ℕ → Outcome A
  | .complete cost value, budget => paid cost budget (.Ok value)
  | .rejected cost, budget => paid cost budget (.Err .NotAdmitted)
  | .invalid preceding atom, budget => paid (preceding + 1) budget (.Err (.Name atom))

def clauseSummary (world : List Bool) : List Usize → Bool → Summary Bool
  | [], enabled => .complete 0 enabled
  | atom :: rest, enabled =>
    if h : atom.val < world.length then
      stamp 1 (clauseSummary world rest (enabled && world[atom.val]))
    else .invalid 0 atom

def regionSummary (world : List Bool) : List Clause → Bool → Summary Bool
  | [], enabled => .complete 0 enabled
  | clause :: rest, enabled => stamp 1 (bind (clauseSummary world clause.atoms.val true)
      fun forced => regionSummary world rest (enabled || forced))

def chooseSummary (world : Slice Bool) (index : Index) (payload : Payload)
    (lower extension input : Bool) : Summary Record :=
  match chooseSeal payload.bits.val lower extension input with
  | .Ok tag => .complete 0 ⟨world, index, payload, tag⟩
  | .Err _ => .rejected 0

def packSummary (world : Slice Bool) (index : Index) (payload : Payload) : Summary Record :=
  stamp 1 (bind (regionSummary world.val index.lower.clauses.val false) fun lower =>
    bind (regionSummary world.val index.extension.clauses.val false) fun extension =>
      bind (regionSummary world.val payload.input.clauses.val false) fun input =>
        stamp 1 (chooseSummary world index payload lower extension input))

def normalForm (world : Slice Bool) (index : Index) (payload : Payload) (budget : ℕ) : Outcome Record :=
  dispatch (packSummary world index payload) budget

inductive Shape where
  | clear (cost : ℕ)
  | blocked (preceding : ℕ) (atom : Usize)

def advance (cost : ℕ) : Shape → Shape
  | .clear rest => .clear (cost + rest)
  | .blocked preceding atom => .blocked (cost + preceding) atom

def join : Shape → Shape → Shape
  | .clear cost, next => advance cost next
  | .blocked preceding atom, _ => .blocked preceding atom

def shape {A : Type} : Summary A → Shape
  | .complete cost _ => .clear cost
  | .rejected cost => .clear cost
  | .invalid preceding atom => .blocked preceding atom

inductive Event where
  | tick
  | test (atom : Usize)

def scan (size : ℕ) : List Event → Shape
  | [] => .clear 0
  | .tick :: rest => advance 1 (scan size rest)
  | .test atom :: rest =>
    if atom.val < size then advance 1 (scan size rest) else .blocked 0 atom

def regionEvents (clauses : List Clause) : List Event :=
  clauses.flatMap fun clause => .tick :: clause.atoms.val.map Event.test

def events (index : Index) (payload : Payload) : List Event :=
  .tick :: (regionEvents index.lower.clauses.val ++
    (regionEvents index.extension.clauses.val ++
      (regionEvents payload.input.clauses.val ++ [.tick])))

def firstBad (size : ℕ) (index : Index) (payload : Payload) : Shape :=
  scan size (events index payload)

def ValidEvent (size : ℕ) : Event → Prop
  | .tick => True
  | .test atom => atom.val < size

def FirstInvalid (size : ℕ) (events : List Event) (preceding : ℕ) (atom : Usize) : Prop :=
  ∃ before after, events = before ++ .test atom :: after ∧ before.length = preceding ∧
    (∀ event ∈ before, ValidEvent size event) ∧ ¬atom.val < size

def ScanFacts (size : ℕ) (events : List Event) : Shape → Prop
  | .clear cost => events.length = cost ∧ ∀ event ∈ events, ValidEvent size event
  | .blocked preceding atom => FirstInvalid size events preceding atom

end DependentPayload.Prefix
