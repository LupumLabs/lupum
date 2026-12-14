import DependentPayload.Types

namespace DependentPayload

open Aeneas Aeneas.Std dependent_payload

abbrev Outcome (A : Type) := core.result.Result A PackError × ℕ

def observe {A : Type} (out : core.result.Result A PackError × Std.Usize) : Outcome A :=
  (out.1, out.2.val)

def next {A B : Type} (out : Outcome A) (k : A → ℕ → Outcome B) : Outcome B :=
  match out with
  | (.Ok a, remaining) => k a remaining
  | (.Err e, remaining) => (.Err e, remaining)

def chargeModel (remaining : ℕ) : Outcome Unit :=
  if remaining = 0 then (.Err .WorkBudget, remaining) else (.Ok (), remaining - 1)

def clauseModel (world : List Bool) : List Std.Usize → ℕ → Bool → Outcome Bool
  | [], remaining, enabled => (.Ok enabled, remaining)
  | atom :: rest, remaining, enabled =>
    if remaining = 0 then (.Err .WorkBudget, remaining)
    else if h : atom.val < world.length then
      clauseModel world rest (remaining - 1) (enabled && world[atom.val])
    else (.Err (.Name atom), remaining - 1)

def regionModel (world : List Bool) : List Clause → ℕ → Bool → Outcome Bool
  | [], remaining, enabled => (.Ok enabled, remaining)
  | clause :: rest, remaining, enabled =>
    if remaining = 0 then (.Err .WorkBudget, remaining)
    else next (clauseModel world clause.atoms.val (remaining - 1) true)
      (fun forced restWork => regionModel world rest restWork (enabled || forced))

def chooseSeal (bits : List Bool) (lower extension input : Bool) : core.result.Result Seal PackError :=
  if bits = [] then .Ok .Empty
  else if lower then .Ok .Lower
  else if extension && input then .Ok .UpperInput
  else .Err .NotAdmitted

def finish (world : Slice Bool) (index : Index) (payload : Payload)
    (lower extension input : Bool) (remaining : ℕ) : Outcome Record :=
  match chooseSeal payload.bits.val lower extension input with
  | .Ok tag => (.Ok ⟨world, index, payload, tag⟩, remaining)
  | .Err e => (.Err e, remaining)

def packModel (world : Slice Bool) (index : Index) (payload : Payload)
    (remaining : ℕ) : Outcome Record :=
  next (chargeModel remaining) fun _ r₁ =>
  next (regionModel world.val index.lower.clauses.val r₁ false) fun lower r₂ =>
  next (regionModel world.val index.extension.clauses.val r₂ false) fun extension r₃ =>
  next (regionModel world.val payload.input.clauses.val r₃ false) fun input r₄ =>
  next (chargeModel r₄) fun _ r₅ => finish world index payload lower extension input r₅

end DependentPayload
