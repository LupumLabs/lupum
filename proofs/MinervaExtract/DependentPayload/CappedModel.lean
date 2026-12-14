import DependentPayload.CappedWork
import DependentPayload.PrefixModel

namespace DependentPayload.Capped

open Aeneas Aeneas.Std dependent_payload
open CappedWork (Bounded Count)

abbrev Outcome (maximum : ℕ) (A : Type) := core.result.Result A PackError × Bounded maximum

def erase {maximum : ℕ} {A : Type} (out : Outcome maximum A) : DependentPayload.Outcome A :=
  (out.1, out.2.val)

inductive Summary (maximum : ℕ) (A : Type) where
  | complete (cost : Count maximum) (value : A)
  | rejected (cost : Count maximum)
  /-- The invalid atom's own charge follows this prefix. -/
  | invalid (preceding : Count maximum) (atom : Usize)

def one {maximum : ℕ} : Count maximum := CappedWork.increment CappedWork.zero

def stamp {maximum : ℕ} {A : Type} (cost : Count maximum) : Summary maximum A → Summary maximum A
  | .complete rest value => .complete (CappedWork.add cost rest) value
  | .rejected rest => .rejected (CappedWork.add cost rest)
  | .invalid preceding atom => .invalid (CappedWork.add cost preceding) atom

def bind {maximum : ℕ} {A B : Type} : Summary maximum A → (A → Summary maximum B) → Summary maximum B
  | .complete cost value, next => stamp cost (next value)
  | .rejected cost, _ => .rejected cost
  | .invalid preceding atom, _ => .invalid preceding atom

def abstractSummary (maximum : ℕ) {A : Type} : Prefix.Summary A → Summary maximum A
  | .complete cost value => .complete (CappedWork.cap maximum cost) value
  | .rejected cost => .rejected (CappedWork.cap maximum cost)
  | .invalid preceding atom => .invalid (CappedWork.cap maximum preceding) atom

def paid {maximum : ℕ} {A : Type} (cost : Count maximum) (budget : Bounded maximum)
    (result : core.result.Result A PackError) : Outcome maximum A :=
  match CappedWork.pay cost budget with
  | none => (.Err .WorkBudget, ⟨0, Nat.zero_le maximum⟩)
  | some remaining => (result, remaining)

def dispatch {maximum : ℕ} {A : Type} : Summary maximum A → Bounded maximum → Outcome maximum A
  | .complete cost value, budget => paid cost budget (.Ok value)
  | .rejected cost, budget => paid cost budget (.Err .NotAdmitted)
  | .invalid preceding atom, budget => paid (CappedWork.increment preceding) budget (.Err (.Name atom))

def clauseSummary (maximum : ℕ) (world : List Bool) : List Usize → Bool → Summary maximum Bool
  | [], enabled => .complete CappedWork.zero enabled
  | atom :: rest, enabled =>
    if h : atom.val < world.length then
      stamp one (clauseSummary maximum world rest (enabled && world[atom.val]))
    else .invalid CappedWork.zero atom

def regionSummary (maximum : ℕ) (world : List Bool) : List Clause → Bool → Summary maximum Bool
  | [], enabled => .complete CappedWork.zero enabled
  | clause :: rest, enabled => stamp one (bind (clauseSummary maximum world clause.atoms.val true)
      fun forced => regionSummary maximum world rest (enabled || forced))

def chooseSummary (maximum : ℕ) (world : Slice Bool) (index : Index) (payload : Payload)
    (lower extension input : Bool) : Summary maximum Record :=
  match chooseSeal payload.bits.val lower extension input with
  | .Ok tag => .complete CappedWork.zero ⟨world, index, payload, tag⟩
  | .Err _ => .rejected CappedWork.zero

def packSummary (maximum : ℕ) (world : Slice Bool) (index : Index) (payload : Payload) : Summary maximum Record :=
  stamp one (bind (regionSummary maximum world.val index.lower.clauses.val false) fun lower =>
    bind (regionSummary maximum world.val index.extension.clauses.val false) fun extension =>
      bind (regionSummary maximum world.val payload.input.clauses.val false) fun input =>
        stamp one (chooseSummary maximum world index payload lower extension input))

def normalForm {maximum : ℕ} (world : Slice Bool) (index : Index) (payload : Payload)
    (budget : Bounded maximum) : Outcome maximum Record :=
  dispatch (packSummary maximum world index payload) budget

inductive Shape (maximum : ℕ) where
  | clear (cost : Count maximum)
  | blocked (preceding : Count maximum) (atom : Usize)

def abstractShape (maximum : ℕ) : Prefix.Shape → Shape maximum
  | .clear cost => .clear (CappedWork.cap maximum cost)
  | .blocked preceding atom => .blocked (CappedWork.cap maximum preceding) atom

def advance {maximum : ℕ} (cost : Count maximum) : Shape maximum → Shape maximum
  | .clear rest => .clear (CappedWork.add cost rest)
  | .blocked preceding atom => .blocked (CappedWork.add cost preceding) atom

def join {maximum : ℕ} : Shape maximum → Shape maximum → Shape maximum
  | .clear cost, next => advance cost next
  | .blocked preceding atom, _ => .blocked preceding atom

def shape {maximum : ℕ} {A : Type} : Summary maximum A → Shape maximum
  | .complete cost _ => .clear cost
  | .rejected cost => .clear cost
  | .invalid preceding atom => .blocked preceding atom

def scan (maximum size : ℕ) : List Prefix.Event → Shape maximum
  | [] => .clear CappedWork.zero
  | .tick :: rest => advance one (scan maximum size rest)
  | .test atom :: rest =>
    if atom.val < size then advance one (scan maximum size rest) else .blocked CappedWork.zero atom

def firstBad (maximum size : ℕ) (index : Index) (payload : Payload) : Shape maximum :=
  scan maximum size (Prefix.events index payload)

end DependentPayload.Capped
