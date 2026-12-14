import Init.Data.List.Basic

/-!
First-order observation syntax with abstract words. Failed interpretation is
distinct from Rust refusal. The shape follows the HOL observation interpreter;
agreement between the implementations remains a separate obligation.
Comparisons use the word type's own decidable order.
-/

namespace Minerva.Verification.Issy.Symbolic.Raw

inductive Scalar (Word : Type) where
  | boolean : Bool → Scalar Word
  | word : Word → Scalar Word

/-- Word comparisons, in wire-code order. -/
inductive Comparison where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq

/-- Comparison meaning under the word type's own decidable order. -/
def Comparison.eval {Word : Type} [DecidableEq Word] [LT Word] [LE Word] [DecidableLT Word]
    [DecidableLE Word] : Comparison → Word → Word → Bool
  | .eq, left, right => decide (left = right)
  | .ne, left, right => !decide (left = right)
  | .lt, left, right => decide (left < right)
  | .le, left, right => decide (left ≤ right)
  | .gt, left, right => decide (right < left)
  | .ge, left, right => decide (right ≤ left)

inductive Value (Word : Type) where
  | literal : Bool → Value Word
  | constant : Word → Value Word
  | parameter : Nat → Value Word
  | branch : Value Word → Value Word → Value Word → Value Word
  | not : Value Word → Value Word
  | compare : Comparison → Value Word → Value Word → Value Word

inductive Returned (Word : Type) where
  | success : Value Word → Returned Word
  | refusal : Value Word → Returned Word
  | branch : Value Word → Returned Word → Returned Word → Returned Word

inductive Observation (Word : Type) where
  | pair : Returned Word → Value Word → Observation Word
  | branch : Value Word → Observation Word → Observation Word → Observation Word

inductive Program (Word α : Type) where
  | done : α → Program Word α
  | branch : Value Word → Program Word α → Program Word α → Program Word α
  | call : Nat → List (Value Word) → Program Word α → Program Word α
  | callCell : Nat → List (Value Word) → Program Word α → Program Word α → Program Word α

abbrev Cell (Word : Type) := Sum (Scalar Word) (Scalar Word) × Scalar Word

inductive Outcome (Word : Type) where
  | scalar : Scalar Word → Outcome Word
  | cell : Cell Word → Outcome Word

abbrev Helpers (Word : Type) := Nat → List (Scalar Word) → Option (Outcome Word)

section Evaluation

-- Explicit `Word` binders below shadow this variable and take no order.
variable {Word : Type} [DecidableEq Word] [LT Word] [LE Word] [DecidableLT Word] [DecidableLE Word]

def Value.eval (inputs : List (Scalar Word)) : Value Word → Option (Scalar Word)
  | .literal value => some (.boolean value)
  | .constant value => some (.word value)
  | .parameter index => inputs[index]?
  | .branch condition yes no =>
      match condition.eval inputs with
      | some (.boolean guard) => if guard then yes.eval inputs else no.eval inputs
      | _ => none
  | .not value =>
      match value.eval inputs with
      | some (.boolean guard) => some (.boolean !guard)
      | _ => none
  | .compare comparison left right =>
      match left.eval inputs, right.eval inputs with
      | some (.word first), some (.word second) => some (.boolean (comparison.eval first second))
      | _, _ => none

def Returned.eval (inputs : List (Scalar Word)) :
    Returned Word → Option (Sum (Scalar Word) (Scalar Word))
  | .success value => Sum.inl <$> value.eval inputs
  | .refusal value => Sum.inr <$> value.eval inputs
  | .branch condition yes no =>
      match condition.eval inputs with
      | some (.boolean guard) => if guard then yes.eval inputs else no.eval inputs
      | _ => none

def Observation.eval (inputs : List (Scalar Word)) : Observation Word → Option (Cell Word)
  | .pair returned after =>
      match returned.eval inputs, after.eval inputs with
      | some result, some final => some (result, final)
      | _, _ => none
  | .branch condition yes no =>
      match condition.eval inputs with
      | some (.boolean guard) => if guard then yes.eval inputs else no.eval inputs
      | _ => none

def evalArguments (inputs : List (Scalar Word)) :
    List (Value Word) → Option (List (Scalar Word))
  | [] => some []
  | value :: rest =>
      match value.eval inputs, evalArguments inputs rest with
      | some head, some tail => some (head :: tail)
      | _, _ => none

def Program.eval {α β : Type} (interpret : List (Scalar Word) → α → Option β)
    (helpers : Helpers Word) : List (Scalar Word) → Program Word α → Option β
  | inputs, .done value => interpret inputs value
  | inputs, .branch condition yes no =>
      match condition.eval inputs with
      | some (.boolean guard) => if guard then eval interpret helpers inputs yes else eval interpret helpers inputs no
      | _ => none
  | inputs, .call identity arguments next =>
      match evalArguments inputs arguments with
      | some values =>
          match helpers identity values with
          | some (.scalar value) => eval interpret helpers (value :: inputs) next
          | _ => none
      | none => none
  | inputs, .callCell identity arguments yes no =>
      match evalArguments inputs arguments with
      | some values =>
          match helpers identity values with
          | some (.cell (.inl payload, after)) => eval interpret helpers (payload :: after :: inputs) yes
          | some (.cell (.inr payload, after)) => eval interpret helpers (payload :: after :: inputs) no
          | _ => none
      | none => none

inductive ScalarType where
  | bool
  | word

def Scalar.matches {Word : Type} : Scalar Word → ScalarType → Bool
  | .boolean _, .bool => true
  | .word _, .word => true
  | _, _ => false

def matchesArguments {Word : Type} : List (Scalar Word) → List ScalarType → Bool
  | [], [] => true
  | value :: values, sort :: sorts => value.matches sort && matchesArguments values sorts
  | _, _ => false

def Cell.matches {Word : Type} (value : Cell Word) (sort : ScalarType) : Bool :=
  (match value.1 with | .inl payload | .inr payload => payload.matches sort) && value.2.matches sort

inductive Body (Word : Type) where
  | scalar : ScalarType → Program Word (Value Word) → Body Word
  | cell : ScalarType → Program Word (Observation Word) → Body Word

def Body.eval (helpers : Helpers Word) (inputs : List (Scalar Word)) :
    Body Word → Option (Outcome Word)
  | .scalar sort code => do
      let value ← code.eval Value.eval helpers inputs
      if value.matches sort then some (.scalar value) else none
  | .cell sort code => do
      let value ← code.eval Observation.eval helpers inputs
      if value.matches sort then some (.cell value) else none

structure Definition (Word : Type) where
  identity : Nat
  parameters : List ScalarType
  body : Body Word

def Definition.eval (definition : Definition Word) (helpers : Helpers Word)
    (inputs : List (Scalar Word)) : Option (Outcome Word) :=
  if matchesArguments inputs definition.parameters then definition.body.eval helpers inputs else none

/-- Newest definitions come first; a body sees only the remaining table. -/
def definitions : List (Definition Word) → Helpers Word
  | [], _, _ => none
  | definition :: rest, identity, arguments =>
      if identity = definition.identity then definition.eval (definitions rest) arguments
      else definitions rest identity arguments

end Evaluation

end Minerva.Verification.Issy.Symbolic.Raw
