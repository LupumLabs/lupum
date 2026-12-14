import Minerva.Verification.Issy.SymbolicQuotation

/-! Complete definition tables realize the same named interfaces as typed programs. -/

namespace Minerva.Verification.Issy.Symbolic

open Aeneas.Std

def Scalar.sort : Scalar → Raw.ScalarType
  | .bool => .bool
  | .u32 => .word

theorem Scalar.matches_embed {scalar : Scalar} (value : scalar.denote) :
    (embed value).matches scalar.sort = true := by
  cases scalar <;> rfl

theorem Env.matches_embed {scope : Context} (inputs : Env scope) :
    Raw.matchesArguments inputs.embed (scope.map Scalar.sort) = true := by
  induction scope with
  | nil => rfl
  | cons head tail ih => simp [embed, Raw.matchesArguments, Scalar.matches_embed, ih]

theorem matches_embedOutcome {payload : Scalar} (value : Outcome payload) :
    (embedOutcome value).matches payload.sort = true := by
  rcases value with ⟨returned, after⟩
  cases returned <;> simp [embedOutcome, embedReturned, Raw.Cell.matches, Scalar.matches_embed]

@[reducible] def HelperResult.Family : HelperResult → Context → Type
  | .scalar type => fun scope => Value scope type
  | .cell payload => Observation payload

def HelperResult.interpret : (result : HelperResult) → {scope : Context} →
    Env scope → result.Family scope → result.denote
  | .scalar _, _, inputs, value => value.eval inputs
  | .cell _, _, inputs, value => value.eval inputs

def HelperResult.quote {inventory : HelperInventory} {scope : Context} :
    (result : HelperResult) → Computation inventory result.Family scope → Raw.Body U32
  | .scalar type, code => .scalar type.sort (code.quote Value.quote)
  | .cell payload, code => .cell payload.sort (code.quote Observation.quote)

theorem HelperResult.eval_quote {inventory : HelperInventory} {scope : Context}
    (result : HelperResult) (code : Computation inventory result.Family scope)
    (helpers : HelperEnv inventory.signatures) (raw : Raw.Helpers U32)
    (realizes : helpers.Realizes raw) (inputs : Env scope) :
    (result.quote code).eval raw inputs.embed =
      some (embed (code.eval helpers result.interpret inputs)) := by
  cases result with
  | scalar scalar =>
      have exact_ := Computation.eval_quote_of_realizes
        (fun inputs term => Value.eval inputs term) Value.quote
        (Scalar.embed (scalar := scalar)) Raw.Value.eval
        (fun inputs term => Value.eval_quote term inputs) helpers raw realizes code inputs
      simp [quote, Raw.Body.eval, exact_, Scalar.matches_embed, embed]
      rfl
  | cell payload =>
      have exact_ := Computation.eval_quote_of_realizes
        Observation.eval Observation.quote embedOutcome Raw.Observation.eval
        (fun inputs term => Observation.eval_quote term inputs) helpers raw realizes code inputs
      simp [quote, Raw.Body.eval, exact_, matches_embedOutcome, embed]
      rfl

def quoteDefinition {inventory : HelperInventory} (signature : HelperSignature)
    (code : Computation inventory signature.result.Family signature.parameters) : Raw.Definition U32 :=
  ⟨signature.identity, signature.parameters.map Scalar.sort, signature.result.quote code⟩

theorem eval_quoteDefinition {inventory : HelperInventory} (signature : HelperSignature)
    (code : Computation inventory signature.result.Family signature.parameters)
    (helpers : HelperEnv inventory.signatures) (raw : Raw.Helpers U32)
    (realizes : helpers.Realizes raw) (inputs : Env signature.parameters) :
    (quoteDefinition signature code).eval raw inputs.embed =
      some (HelperResult.embed (code.eval helpers signature.result.interpret inputs)) := by
  simp only [quoteDefinition, Raw.Definition.eval, Env.matches_embed, ↓reduceIte]
  exact signature.result.eval_quote code helpers raw realizes inputs

theorem HelperEnv.realizes_nil (raw : Raw.Helpers U32) :
    HelperEnv.Realizes (signatures := []) () raw := by
  intro signature reference
  cases reference

theorem HelperEnv.Realizes.cons {signatures : List HelperSignature} {signature : HelperSignature}
    {helpers : HelperEnv signatures} {definitions : List (Raw.Definition U32)}
    (realizes : helpers.Realizes (Raw.definitions definitions))
    (definition : Raw.Definition U32) (identity : definition.identity = signature.identity)
    (unique : (signature.identity :: signatures.map HelperSignature.identity).Nodup)
    (value : signature.denote)
    (exact_ : ∀ inputs, definition.eval (Raw.definitions definitions) inputs.embed =
      some (HelperResult.embed (value inputs))) :
    HelperEnv.Realizes (signatures := signature :: signatures) (value, helpers)
      (Raw.definitions (definition :: definitions)) := by
  intro selected reference inputs
  cases reference with
  | here => simpa only [Raw.definitions, identity, ↓reduceIte, HelperRef.lookup] using exact_ inputs
  | there reference =>
      have distinct : selected.identity ≠ signature.identity := by
        intro same
        have member := reference.identity_mem
        exact (List.nodup_cons.mp unique).1 (same ▸ member)
      simpa only [Raw.definitions, identity, if_neg distinct, HelperRef.lookup] using realizes reference inputs

/-- info: 'Minerva.Verification.Issy.Symbolic.Scalar.matches_embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Scalar.matches_embed

/-- info: 'Minerva.Verification.Issy.Symbolic.Env.matches_embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Env.matches_embed

/-- info: 'Minerva.Verification.Issy.Symbolic.matches_embedOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.matches_embedOutcome

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperResult.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperResult.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.eval_quoteDefinition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.eval_quoteDefinition

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperEnv.realizes_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperEnv.realizes_nil

/-- info: 'Minerva.Verification.Issy.Symbolic.HelperEnv.Realizes.cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.HelperEnv.Realizes.cons

end Minerva.Verification.Issy.Symbolic
