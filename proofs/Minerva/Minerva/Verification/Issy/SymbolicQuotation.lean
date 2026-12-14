import Minerva.Verification.Issy.Symbolic
import Minerva.Verification.Issy.SymbolicRaw

/-! Quotation preserves typed evaluation, including named calls and refusal state. -/

namespace Minerva.Verification.Issy.Symbolic

open Aeneas.Std

def Scalar.embed : {scalar : Scalar} → scalar.denote → Raw.Scalar U32
  | .bool, value => .boolean value
  | .u32, value => .word value

def Env.embed : {scope : Context} → Env scope → List (Raw.Scalar U32)
  | [], _ => []
  | _ :: _, (head, tail) => Scalar.embed head :: embed tail

def Slot.position : {scope : Context} → {scalar : Scalar} → Slot scope scalar → Nat
  | _, _, .here => 0
  | _, _, .there slot => slot.position + 1

theorem Slot.lookup_embed {scope : Context} {scalar : Scalar}
    (slot : Slot scope scalar) (inputs : Env scope) :
    inputs.embed[slot.position]? = some (Scalar.embed (slot.lookup inputs)) := by
  induction slot with
  | here => rfl
  | there slot ih => exact ih inputs.2

def quoteBoolean {scope : Context} : Vav.Indexed.Term scope.booleans → Raw.Value U32
  | .lit value => .literal value
  | .param index => .parameter (Context.booleanSlot index).position
  | .branch condition yes no => .branch (quoteBoolean condition) (quoteBoolean yes) (quoteBoolean no)

theorem eval_quoteBoolean {scope : Context} (term : Vav.Indexed.Term scope.booleans)
    (inputs : Env scope) :
    (quoteBoolean term).eval inputs.embed = some (.boolean (Vav.Indexed.eval term inputs.booleans)) := by
  induction term with
  | lit => rfl
  | param index =>
      rw [quoteBoolean, Raw.Value.eval, Slot.lookup_embed]
      have lookup := (Context.booleanSlot index).lookup_booleanIndex inputs
      rw [Context.booleanSlot_index] at lookup
      exact congrArg (fun value => some (Raw.Scalar.boolean value)) lookup.symm
  | branch condition yes no ihc ihy ihn =>
      simp only [quoteBoolean, Raw.Value.eval, ihc, Vav.Indexed.eval]
      cases Vav.Indexed.eval condition inputs.booleans <;> assumption

/-- The raw order interpretation of `U32` agrees with the generated comparison syntax. -/
theorem compareWords_raw (comparison : Raw.Comparison) (left right : U32) :
    comparison.eval left right = compareWords comparison left right := by
  cases comparison <;> simp [Raw.Comparison.eval, compareWords, bne, beq_eq_decide]

/-- A word comparison is fixed by its operands' wire atoms (`Wire.value` encodes a word by `val`).
HOL `Symbolic_Words.compare_wire` proves the same equation for `32 word` and `unat`.
`test-symbolic-wire.py` pins both comparison tables and wire codes to the serializer. -/
theorem compare_wire (comparison : Raw.Comparison) (left right : U32) :
    comparison.eval left right = comparison.eval left.val right.val := by
  cases comparison <;> simp [Raw.Comparison.eval, UScalar.eq_equiv]

def Value.quote {scope : Context} : {scalar : Scalar} → Value scope scalar → Raw.Value U32
  | _, .param slot => .parameter slot.position
  | _, .boolean term => quoteBoolean term
  | _, .word value => .constant value
  | _, .branch condition yes no => .branch condition.quote yes.quote no.quote
  | _, .not value => .not value.quote
  | _, .compare comparison left right => .compare comparison left.quote right.quote

theorem Value.eval_quote {scope : Context} {scalar : Scalar}
    (term : Value scope scalar) (inputs : Env scope) :
    term.quote.eval inputs.embed = some (Scalar.embed (term.eval inputs)) := by
  induction term with
  | param slot => exact slot.lookup_embed inputs
  | boolean term => exact eval_quoteBoolean term inputs
  | word => rfl
  | branch condition yes no ihc ihy ihn =>
      simp only [quote, Raw.Value.eval, ihc, Scalar.embed, eval]
      cases condition.eval inputs <;> assumption
  | not value ih =>
      simp only [quote, Raw.Value.eval, ih, Scalar.embed, eval]
  | compare comparison left right ihl ihr =>
      simp only [quote, Raw.Value.eval, ihl, ihr, Scalar.embed, eval, compareWords_raw]

def embedReturned {payload : Scalar} :
    core.result.Result payload.denote payload.denote → Sum (Raw.Scalar U32) (Raw.Scalar U32)
  | .Ok value => .inl (Scalar.embed value)
  | .Err value => .inr (Scalar.embed value)

def embedOutcome {payload : Scalar} (outcome : Outcome payload) : Raw.Cell U32 :=
  (embedReturned outcome.1, Scalar.embed outcome.2)

def Returned.quote {payload : Scalar} {scope : Context} : Returned payload scope → Raw.Returned U32
  | .ok value => .success value.quote
  | .err value => .refusal value.quote
  | .branch condition yes no => .branch condition.quote yes.quote no.quote

theorem Returned.eval_quote {payload : Scalar} {scope : Context}
    (term : Returned payload scope) (inputs : Env scope) :
    term.quote.eval inputs.embed = some (embedReturned (term.eval inputs)) := by
  induction term with
  | ok value => simp [quote, Raw.Returned.eval, Value.eval_quote, eval, embedReturned]
  | err value => simp [quote, Raw.Returned.eval, Value.eval_quote, eval, embedReturned]
  | branch condition yes no ihy ihn =>
      simp only [quote, Raw.Returned.eval, Value.eval_quote, Scalar.embed, eval]
      cases condition.eval inputs <;> assumption

def Observation.quote {payload : Scalar} {scope : Context} : Observation payload scope → Raw.Observation U32
  | .pair returned after => .pair returned.quote after.quote
  | .branch condition yes no => .branch condition.quote yes.quote no.quote

theorem Observation.eval_quote {payload : Scalar} {scope : Context}
    (term : Observation payload scope) (inputs : Env scope) :
    term.quote.eval inputs.embed = some (embedOutcome (term.eval inputs)) := by
  induction term with
  | pair returned after =>
      simp only [quote, Raw.Observation.eval, Returned.eval_quote, Value.eval_quote, eval, embedOutcome]
  | branch condition yes no ihy ihn =>
      simp only [quote, Raw.Observation.eval, Value.eval_quote, Scalar.embed, eval]
      cases condition.eval inputs <;> assumption

def Arguments.quote {scope : Context} : {parameters : Context} → Arguments scope parameters → List (Raw.Value U32)
  | [], _ => []
  | _ :: _, (head, tail) => head.quote :: quote tail

theorem Arguments.eval_quote {scope parameters : Context}
    (arguments : Arguments scope parameters) (inputs : Env scope) :
    Raw.evalArguments inputs.embed (quote arguments) = some (Env.embed (eval inputs arguments)) := by
  induction parameters with
  | nil => rfl
  | cons head tail ih =>
      simp only [quote, Raw.evalArguments, Value.eval_quote, ih, eval, Env.embed]

def Env.decode : (scope : Context) → List (Raw.Scalar U32) → Option (Env scope)
  | [], [] => some ()
  | .bool :: rest, .boolean head :: tail => (fun inputs => (head, inputs)) <$> decode rest tail
  | .u32 :: rest, .word head :: tail => (fun inputs => (head, inputs)) <$> decode rest tail
  | _, _ => none

theorem Env.decode_embed {scope : Context} (inputs : Env scope) :
    decode scope inputs.embed = some inputs := by
  induction scope with
  | nil => rfl
  | cons head tail ih => cases head <;> simp [decode, embed, Scalar.embed, ih]

def HelperResult.embed : {result : HelperResult} → result.denote → Raw.Outcome U32
  | .scalar _, value => .scalar (Scalar.embed value)
  | .cell _, value => .cell (embedOutcome value)

def HelperEnv.erase : {signatures : List HelperSignature} → HelperEnv signatures → Raw.Helpers U32
  | [], _, _, _ => none
  | signature :: _, helpers, identity, arguments =>
      if identity = signature.identity then
        (fun inputs => HelperResult.embed (helpers.1 inputs)) <$> Env.decode signature.parameters arguments
      else erase helpers.2 identity arguments

theorem HelperRef.identity_mem {signatures : List HelperSignature} {signature : HelperSignature}
    (reference : HelperRef signatures signature) : signature.identity ∈ signatures.map HelperSignature.identity := by
  induction reference with
  | here => exact List.mem_cons_self
  | there reference ih => exact List.mem_cons_of_mem _ ih

theorem HelperRef.lookup_erase {signatures : List HelperSignature} {signature : HelperSignature}
    (reference : HelperRef signatures signature) (unique : (signatures.map HelperSignature.identity).Nodup)
    (helpers : HelperEnv signatures) (inputs : Env signature.parameters) :
    HelperEnv.erase helpers signature.identity inputs.embed =
      some (HelperResult.embed (reference.lookup helpers inputs)) := by
  induction reference with
  | here => simp [HelperEnv.erase, lookup, Env.decode_embed]
  | @there signature head rest reference ih =>
      have distinct : signature.identity ≠ head.identity := by
        intro same
        have member := reference.identity_mem
        rw [same] at member
        exact (List.nodup_cons.mp unique).1 member
      simp only [HelperEnv.erase, if_neg distinct, lookup]
      exact ih (List.nodup_cons.mp unique).2 helpers.2 inputs

def Computation.quote {inventory : HelperInventory} {Family : Context → Type} {α : Type}
    (quoteValue : {scope : Context} → Family scope → α) :
    {scope : Context} → Computation inventory Family scope → Raw.Program U32 α
  | _, .done value => .done (quoteValue value)
  | _, .branch condition yes no => .branch condition.quote (yes.quote quoteValue) (no.quote quoteValue)
  | _, .call (identity := identity) _ arguments next =>
      .call identity arguments.quote (next.quote quoteValue)
  | _, .callCell (identity := identity) _ arguments yes no =>
      .callCell identity arguments.quote (yes.quote quoteValue) (no.quote quoteValue)

/-- The raw implementation agrees at every typed call in this interface. -/
def HelperEnv.Realizes {signatures : List HelperSignature} (helpers : HelperEnv signatures)
    (raw : Raw.Helpers U32) : Prop :=
  ∀ {signature} (reference : HelperRef signatures signature) (inputs : Env signature.parameters),
    raw signature.identity inputs.embed = some (HelperResult.embed (reference.lookup helpers inputs))

/-- Specialize before substituting a concrete summary to avoid reducing its body during conversion. -/
theorem HelperEnv.Realizes.head_cell {scope : Context} {payload : Scalar} {identity : Nat}
    {signatures : List HelperSignature} (value : Env scope → Outcome payload)
    (helpers : HelperEnv signatures) (raw : Raw.Helpers U32)
    (realizes : HelperEnv.Realizes (signatures := ⟨identity, scope, .cell payload⟩ :: signatures) (value, helpers) raw)
    (inputs : Env scope) :
    raw identity inputs.embed = some (.cell (embedOutcome (value inputs))) :=
  realizes .here inputs

theorem Computation.eval_quote_of_realizes {inventory : HelperInventory} {Family : Context → Type} {α β γ : Type}
    (value : {scope : Context} → Env scope → Family scope → β)
    (quoteValue : {scope : Context} → Family scope → α) (embed : β → γ)
    (interpret : List (Raw.Scalar U32) → α → Option γ)
    (value_exact : ∀ {scope} (inputs : Env scope) (term : Family scope),
      interpret inputs.embed (quoteValue term) = some (embed (value inputs term)))
    (helpers : HelperEnv inventory.signatures) (raw : Raw.Helpers U32) (realizes : helpers.Realizes raw)
    {scope : Context}
    (code : Computation inventory Family scope) (inputs : Env scope) :
    Raw.Program.eval interpret raw inputs.embed (code.quote quoteValue) =
      some (embed (code.eval helpers value inputs)) := by
  induction code with
  | done term => exact value_exact inputs term
  | branch condition yes no ihy ihn =>
      simp only [quote, Raw.Program.eval, Value.eval_quote, Scalar.embed, eval]
      cases condition.eval inputs <;> first | exact ihy inputs | exact ihn inputs
  | call reference arguments next ih =>
      simp only [quote, Raw.Program.eval, Arguments.eval_quote, realizes reference,
        HelperResult.embed, eval]
      exact ih (reference.lookup helpers (Arguments.eval inputs arguments), inputs)
  | callCell reference arguments yes no ihy ihn =>
      simp only [quote, Raw.Program.eval, Arguments.eval_quote, realizes reference,
        HelperResult.embed, embedOutcome, eval]
      cases result : reference.lookup helpers (Arguments.eval inputs arguments) with
      | mk returned after =>
          cases returned with
          | Ok payload => exact ihy (payload, (after, inputs))
          | Err payload => exact ihn (payload, (after, inputs))

theorem Computation.eval_quote {inventory : HelperInventory} {Family : Context → Type} {α β γ : Type}
    (value : {scope : Context} → Env scope → Family scope → β)
    (quoteValue : {scope : Context} → Family scope → α) (embed : β → γ)
    (interpret : List (Raw.Scalar U32) → α → Option γ)
    (value_exact : ∀ {scope} (inputs : Env scope) (term : Family scope),
      interpret inputs.embed (quoteValue term) = some (embed (value inputs term)))
    (helpers : HelperEnv inventory.signatures) {scope : Context}
    (code : Computation inventory Family scope) (inputs : Env scope) :
    Raw.Program.eval interpret (HelperEnv.erase helpers) inputs.embed (code.quote quoteValue) =
      some (embed (code.eval helpers value inputs)) :=
  eval_quote_of_realizes value quoteValue embed interpret value_exact helpers (HelperEnv.erase helpers)
    (fun reference arguments => reference.lookup_erase inventory.unique helpers arguments) code inputs

/-- info: 'Minerva.Verification.Issy.Symbolic.Computation.eval_quote_of_realizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Computation.eval_quote_of_realizes

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperEnv.Realizes.head_cell' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperEnv.Realizes.head_cell

/-- info: 'Minerva.Verification.Issy.Symbolic.Slot.lookup_embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Slot.lookup_embed

/-- info: 'Minerva.Verification.Issy.Symbolic.eval_quoteBoolean' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.eval_quoteBoolean

/-- info: 'Minerva.Verification.Issy.Symbolic.compareWords_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.compareWords_raw

/-- info: 'Minerva.Verification.Issy.Symbolic.compare_wire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.compare_wire

/-- info: 'Minerva.Verification.Issy.Symbolic.Value.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Value.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.Returned.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Returned.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.Observation.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Observation.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.Arguments.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Arguments.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.Env.decode_embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Env.decode_embed

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperRef.lookup_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperRef.lookup_erase

/-- info: 'Minerva.Verification.Issy.Symbolic.Computation.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Computation.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperRef.identity_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperRef.identity_mem

end Minerva.Verification.Issy.Symbolic
