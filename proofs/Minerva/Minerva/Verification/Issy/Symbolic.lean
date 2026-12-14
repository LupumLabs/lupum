import Vav.Indexed
import Minerva.Verification.Issy.SymbolicRaw

/-!
Typed execution observations. Guards reuse Vav's Boolean terms over the Boolean
projection of a scalar context. Rust refusal retains the modeled cell. Boolean
negation and word comparisons are total; they read Aeneas `U32` values directly.
The Isabelle interpretation remains an external, trusted adapter.
-/

namespace Minerva.Verification.Issy.Symbolic

open Aeneas.Std

inductive Scalar where
  | bool
  | u32

@[reducible] def Scalar.denote : Scalar → Type
  | .bool => Bool
  | .u32 => U32

abbrev Context := List Scalar

@[reducible] def Env : Context → Type
  | [] => Unit
  | scalar :: rest => scalar.denote × Env rest

inductive Slot : Context → Scalar → Type where
  | here {scalar : Scalar} {rest : Context} : Slot (scalar :: rest) scalar
  | there {scalar head : Scalar} {rest : Context} : Slot rest scalar → Slot (head :: rest) scalar

def Slot.lookup : {scope : Context} → {scalar : Scalar} → Slot scope scalar → Env scope → scalar.denote
  | _, _, .here, inputs => inputs.1
  | _, _, .there slot, inputs => slot.lookup inputs.2

@[reducible] def Context.booleans : Context → Nat
  | [] => 0
  | .bool :: rest => Context.booleans rest + 1
  | .u32 :: rest => Context.booleans rest

def Env.booleans : {scope : Context} → Env scope → Vav.Indexed.Env (Context.booleans scope)
  | [], _ => ()
  | .bool :: rest, inputs => (inputs.1, booleans (scope := rest) inputs.2)
  | .u32 :: rest, inputs => booleans (scope := rest) inputs.2

def Slot.booleanIndex : {scope : Context} → Slot scope .bool → Fin scope.booleans
  | .bool :: _, .here => 0
  | .bool :: _, .there slot => slot.booleanIndex.succ
  | .u32 :: _, .there slot => slot.booleanIndex

def Context.booleanSlot : {scope : Context} → Fin scope.booleans → Slot scope .bool
  | [], index => Fin.elim0 index
  | .bool :: _, index => Fin.cases .here (fun tail => .there (booleanSlot tail)) index
  | .u32 :: _, index => .there (booleanSlot index)

theorem Slot.lookup_booleanIndex {scope : Context} (slot : Slot scope .bool) (inputs : Env scope) :
    Vav.Indexed.lookup slot.booleanIndex inputs.booleans = slot.lookup inputs := by
  induction scope with
  | nil => cases slot
  | cons head scope ih =>
      cases head with
      | bool =>
          cases slot with
          | here => rfl
          | there slot => exact ih slot inputs.2
      | u32 => cases slot with
          | there slot => exact ih slot inputs.2

theorem Context.booleanSlot_index {scope : Context} (index : Fin scope.booleans) :
    (booleanSlot index).booleanIndex = index := by
  induction scope with
  | nil => exact Fin.elim0 index
  | cons head scope ih =>
      cases head with
      | bool =>
          refine Fin.cases ?_ (fun tail => ?_) index
          · rfl
          · exact congrArg Fin.succ (ih tail)
      | u32 => exact ih index

theorem Slot.booleanIndex_slot {scope : Context} (slot : Slot scope .bool) :
    Context.booleanSlot slot.booleanIndex = slot := by
  induction scope with
  | nil => cases slot
  | cons head scope ih =>
      cases head with
      | bool =>
          cases slot with
          | here => rfl
          | there slot => exact congrArg Slot.there (ih slot)
      | u32 => cases slot with
          | there slot => exact congrArg Slot.there (ih slot)

inductive Value (scope : Context) : Scalar → Type where
  | param {scalar : Scalar} : Slot scope scalar → Value scope scalar
  | boolean : Vav.Indexed.Term (Context.booleans scope) → Value scope .bool
  | word : U32 → Value scope .u32
  | branch {scalar : Scalar} : Value scope .bool → Value scope scalar → Value scope scalar → Value scope scalar
  | not : Value scope .bool → Value scope .bool
  | compare : Raw.Comparison → Value scope .u32 → Value scope .u32 → Value scope .bool

/-- Word comparisons in the syntax Aeneas generates for Rust `==`, `!=`, `<`, `<=`, `>`, `>=`.
Negation below likewise keeps the generated `decide (¬ b = true)` form of Rust `!b`. -/
def compareWords : Raw.Comparison → U32 → U32 → Bool
  | .eq, left, right => decide (left = right)
  | .ne, left, right => left != right
  | .lt, left, right => decide (left < right)
  | .le, left, right => decide (left ≤ right)
  | .gt, left, right => decide (left > right)
  | .ge, left, right => decide (left ≥ right)

def Value.booleanParam {scope : Context} (slot : Slot scope .bool) : Value scope .bool :=
  .boolean (.param slot.booleanIndex)

def Value.eval {scope : Context} (inputs : Env scope) : {scalar : Scalar} → Value scope scalar → scalar.denote
  | _, .param slot => slot.lookup inputs
  | _, .boolean term => Vav.Indexed.eval term inputs.booleans
  | _, .word value => value
  | _, .branch condition yes no => if condition.eval inputs then yes.eval inputs else no.eval inputs
  | _, .not value => !value.eval inputs
  | _, .compare comparison left right => compareWords comparison (left.eval inputs) (right.eval inputs)

theorem Value.eval_booleanParam {scope : Context} (slot : Slot scope .bool) (inputs : Env scope) :
    (booleanParam slot).eval inputs = slot.lookup inputs :=
  slot.lookup_booleanIndex inputs

inductive Returned (payload : Scalar) (scope : Context) where
  | ok : Value scope payload → Returned payload scope
  | err : Value scope payload → Returned payload scope
  | branch : Value scope .bool → Returned payload scope → Returned payload scope → Returned payload scope

inductive Observation (payload : Scalar) (scope : Context) where
  | pair : Returned payload scope → Value scope payload → Observation payload scope
  | branch : Value scope .bool → Observation payload scope → Observation payload scope → Observation payload scope

abbrev Outcome (payload : Scalar) := (core.result.Result payload.denote payload.denote) × payload.denote

def Returned.eval {payload : Scalar} {scope : Context} (inputs : Env scope) :
    Returned payload scope → core.result.Result payload.denote payload.denote
  | .ok value => .Ok (value.eval inputs)
  | .err value => .Err (value.eval inputs)
  | .branch condition yes no => if condition.eval inputs then yes.eval inputs else no.eval inputs

def Observation.eval {payload : Scalar} {scope : Context} (inputs : Env scope) :
    Observation payload scope → Outcome payload
  | .pair returned after => (returned.eval inputs, after.eval inputs)
  | .branch condition yes no => if condition.eval inputs then yes.eval inputs else no.eval inputs

/-- The callee's parameter types determine every argument's type. -/
@[reducible] def Arguments (scope : Context) : Context → Type
  | [] => Unit
  | scalar :: rest => Value scope scalar × Arguments scope rest

def Arguments.eval {scope : Context} (inputs : Env scope) :
    {parameters : Context} → Arguments scope parameters → Env parameters
  | [], _ => ()
  | _ :: _, (head, tail) => (head.eval inputs, Arguments.eval inputs tail)

inductive HelperResult where
  | scalar : Scalar → HelperResult
  | cell : Scalar → HelperResult

@[reducible] def HelperResult.denote : HelperResult → Type
  | .scalar type => type.denote
  | .cell payload => Outcome payload

structure HelperSignature where
  identity : Nat
  parameters : Context
  result : HelperResult

@[reducible] def HelperSignature.denote (signature : HelperSignature) : Type :=
  Env signature.parameters → signature.result.denote

/-- Identities are unique within the ordered call interface. -/
structure HelperInventory where
  signatures : List HelperSignature
  unique : (signatures.map HelperSignature.identity).Nodup

inductive HelperRef : List HelperSignature → HelperSignature → Type where
  | here {signature : HelperSignature} {rest : List HelperSignature} :
      HelperRef (signature :: rest) signature
  | there {signature head : HelperSignature} {rest : List HelperSignature} :
      HelperRef rest signature → HelperRef (head :: rest) signature

@[reducible] def HelperEnv : List HelperSignature → Type
  | [] => Unit
  | signature :: rest => signature.denote × HelperEnv rest

def HelperRef.lookup : {signatures : List HelperSignature} → {signature : HelperSignature} →
    HelperRef signatures signature → HelperEnv signatures → signature.denote
  | _, _, .here, helpers => helpers.1
  | _, _, .there reference, helpers => reference.lookup helpers.2

def HelperRef.position : {signatures : List HelperSignature} → {signature : HelperSignature} →
    HelperRef signatures signature → Nat
  | _, _, .here => 0
  | _, _, .there reference => reference.position + 1

theorem HelperRef.position_lt {signatures : List HelperSignature} {signature : HelperSignature}
    (reference : HelperRef signatures signature) : reference.position < signatures.length := by
  induction reference with
  | here => exact Nat.zero_lt_succ _
  | there reference ih => exact Nat.succ_lt_succ ih

theorem HelperRef.signature_at {signatures : List HelperSignature} {signature : HelperSignature}
    (reference : HelperRef signatures signature) : signatures[reference.position]? = some signature := by
  induction reference with
  | here => rfl
  | there reference ih => exact ih

/-- Equal names select the same position, even when several signatures have the same type. -/
theorem HelperRef.identity_injective {inventory : HelperInventory} {left right : HelperSignature}
    (first : HelperRef inventory.signatures left) (second : HelperRef inventory.signatures right)
    (same : left.identity = right.identity) : first.position = second.position := by
  have lookup : (inventory.signatures.map HelperSignature.identity)[first.position]? =
      (inventory.signatures.map HelperSignature.identity)[second.position]? := by
    simp [List.getElem?_map, first.signature_at, second.signature_at, same]
  exact (List.getElem?_inj (by simpa using first.position_lt) inventory.unique).mp lookup

/-- Calls contain scoped references, never callable functions. Cell continuations
bind the result at slot zero and the final state at slot one, including on refusal. -/
inductive Computation (inventory : HelperInventory) (Value : Context → Type) : Context → Type where
  | done {scope : Context} : Value scope → Computation inventory Value scope
  | branch {scope : Context} : Symbolic.Value scope .bool → Computation inventory Value scope →
      Computation inventory Value scope → Computation inventory Value scope
  | call {scope parameters : Context} {result : Scalar} {identity : Nat} :
      HelperRef inventory.signatures ⟨identity, parameters, .scalar result⟩ → Arguments scope parameters →
      Computation inventory Value (result :: scope) → Computation inventory Value scope
  | callCell {scope parameters : Context} {payload : Scalar} {identity : Nat} :
      HelperRef inventory.signatures ⟨identity, parameters, .cell payload⟩ → Arguments scope parameters →
      Computation inventory Value (payload :: payload :: scope) →
      Computation inventory Value (payload :: payload :: scope) → Computation inventory Value scope

def Computation.eval {inventory : HelperInventory} (helpers : HelperEnv inventory.signatures)
    {Value : Context → Type} {α : Type}
    (value : {scope : Context} → Env scope → Value scope → α) :
    {scope : Context} → Env scope → Computation inventory Value scope → α
  | _, inputs, .done term => value inputs term
  | _, inputs, .branch condition yes no =>
      if condition.eval inputs then eval helpers value inputs yes else eval helpers value inputs no
  | scope, inputs, .call (result := scalar) helper arguments next =>
      eval helpers value (scope := scalar :: scope)
        (helper.lookup helpers (Arguments.eval inputs arguments), inputs) next
  | scope, inputs, .callCell (payload := scalar) helper arguments yes no =>
      match helper.lookup helpers (Arguments.eval inputs arguments) with
      | (.Ok payload, after) => eval helpers value (scope := scalar :: scalar :: scope) (payload, (after, inputs)) yes
      | (.Err payload, after) => eval helpers value (scope := scalar :: scalar :: scope) (payload, (after, inputs)) no

theorem Computation.eval_congr {inventory : HelperInventory} {Value : Context → Type} {α : Type}
    (interpret : {scope : Context} → Env scope → Value scope → α)
    {first second : HelperEnv inventory.signatures}
    (same : ∀ {signature} (reference : HelperRef inventory.signatures signature),
      reference.lookup first = reference.lookup second)
    {scope : Context} (code : Computation inventory Value scope) (inputs : Env scope) :
    code.eval first interpret inputs = code.eval second interpret inputs := by
  induction code with
  | done value => rfl
  | branch condition yes no ihYes ihNo =>
      simp only [eval]
      split <;> simp_all
  | call reference arguments next ih =>
      simp only [eval, same reference]
      exact ih _
  | callCell reference arguments yes no ihYes ihNo =>
      simp only [eval, same reference]
      split <;> simp_all

/-- info: 'Minerva.Verification.Issy.Symbolic.Slot.lookup_booleanIndex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Slot.lookup_booleanIndex

/-- info: 'Minerva.Verification.Issy.Symbolic.Context.booleanSlot_index' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Context.booleanSlot_index

/-- info: 'Minerva.Verification.Issy.Symbolic.Slot.booleanIndex_slot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Slot.booleanIndex_slot

/-- info: 'Minerva.Verification.Issy.Symbolic.Value.eval_booleanParam' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Value.eval_booleanParam

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperRef.position_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperRef.position_lt

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperRef.signature_at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperRef.signature_at

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperRef.identity_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperRef.identity_injective

/-- info: 'Minerva.Verification.Issy.Symbolic.Computation.eval_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Computation.eval_congr

end Minerva.Verification.Issy.Symbolic
