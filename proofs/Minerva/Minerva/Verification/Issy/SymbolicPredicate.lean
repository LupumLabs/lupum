import Minerva.Verification.Issy.SymbolicQuotation
import Minerva.Verification.Issy.SymbolicWire
import Minerva.Verification.Issy.AeneasSpec

/-! Entry-guarded and result-alternative claims about the two components of an execution
observation. -/

namespace Minerva.Verification.Issy.Symbolic

open Aeneas.Std

inductive Postcondition (payload : Scalar) (scope : Context) where
  | after : Value scope payload → Postcondition payload scope
  | returned : Returned payload scope → Postcondition payload scope
  | both : Postcondition payload scope → Postcondition payload scope → Postcondition payload scope
  | guard : Value scope .bool → Postcondition payload scope → Postcondition payload scope
  | alternative : Bool → Postcondition payload scope → Postcondition payload scope

/-- `true` when the Rust result is `Ok`. Backend failure produces no outcome. -/
def Outcome.succeeded {payload : Scalar} (outcome : Outcome payload) : Bool :=
  match outcome.1 with
  | .Ok _ => true
  | .Err _ => false

def Postcondition.eval {payload : Scalar} {scope : Context} (inputs : Env scope)
    (outcome : Outcome payload) : Postcondition payload scope → Prop
  | .after value => outcome.2 = value.eval inputs
  | .returned value => outcome.1 = value.eval inputs
  | .both left right => left.eval inputs outcome ∧ right.eval inputs outcome
  | .guard condition claim => condition.eval inputs = true → claim.eval inputs outcome
  | .alternative success claim => Outcome.succeeded outcome = success → claim.eval inputs outcome

inductive Raw.Postcondition (Word : Type) where
  | after : Raw.Value Word → Raw.Postcondition Word
  | returned : Raw.Returned Word → Raw.Postcondition Word
  | both : Raw.Postcondition Word → Raw.Postcondition Word → Raw.Postcondition Word
  | guard : Raw.Value Word → Raw.Postcondition Word → Raw.Postcondition Word
  | alternative : Bool → Raw.Postcondition Word → Raw.Postcondition Word

def Raw.Postcondition.eval {Word : Type} [DecidableEq Word] [LT Word] [LE Word]
    [DecidableLT Word] [DecidableLE Word] (inputs : List (Raw.Scalar Word))
    (outcome : Raw.Cell Word) : Raw.Postcondition Word → Option Prop
  | .after value => (fun expected => outcome.2 = expected) <$> value.eval inputs
  | .returned value => (fun expected => outcome.1 = expected) <$> value.eval inputs
  | .both left right =>
      match left.eval inputs outcome, right.eval inputs outcome with
      | some p, some q => some (p ∧ q)
      | _, _ => none
  | .guard condition claim =>
      match condition.eval inputs, claim.eval inputs outcome with
      | some (.boolean flag), some p => some (flag = true → p)
      | _, _ => none
  | .alternative success claim => (fun p => outcome.1.isLeft = success → p) <$> claim.eval inputs outcome

def Postcondition.quote {payload : Scalar} {scope : Context} :
    Postcondition payload scope → Raw.Postcondition U32
  | .after value => .after value.quote
  | .returned value => .returned value.quote
  | .both left right => .both left.quote right.quote
  | .guard condition claim => .guard condition.quote claim.quote
  | .alternative success claim => .alternative success claim.quote

theorem Scalar.embed_eq {scalar : Scalar} (left right : scalar.denote) :
    Scalar.embed left = Scalar.embed right ↔ left = right := by
  cases scalar <;> simp [Scalar.embed]

theorem embedReturned_eq {payload : Scalar}
    (left right : core.result.Result payload.denote payload.denote) :
    embedReturned left = embedReturned right ↔ left = right := by
  cases left <;> cases right <;> simp [embedReturned, Scalar.embed_eq]

theorem embedReturned_isLeft {payload : Scalar} (outcome : Outcome payload) :
    (embedReturned outcome.1).isLeft = Outcome.succeeded outcome := by
  rcases outcome with ⟨_ | _, _⟩ <;> rfl

theorem Postcondition.eval_quote {payload : Scalar} {scope : Context}
    (claim : Postcondition payload scope) (inputs : Env scope) (outcome : Outcome payload) :
    claim.quote.eval inputs.embed (embedOutcome outcome) = some (claim.eval inputs outcome) := by
  induction claim with
  | after value =>
      simp [quote, Raw.Postcondition.eval, Value.eval_quote, embedOutcome, Scalar.embed_eq, eval]
  | returned value =>
      simp [quote, Raw.Postcondition.eval, Returned.eval_quote, embedOutcome, embedReturned_eq, eval]
  | both left right ihl ihr => simp [quote, Raw.Postcondition.eval, ihl, ihr, eval]
  | guard condition claim ih =>
      simp [quote, Raw.Postcondition.eval, Value.eval_quote, Scalar.embed, ih, eval]
  | alternative success claim ih =>
      simp only [quote, Raw.Postcondition.eval, ih, eval]
      exact congrArg (fun succeeded => some (succeeded = success → claim.eval inputs outcome))
        (embedReturned_isLeft outcome)

theorem Postcondition.spec_of_summary {payload : Scalar} {scope : Context}
    (claim : Postcondition payload scope) (inputs : Env scope)
    {execution : Result (Outcome payload)} {summary : Outcome payload}
    (specification : WP.spec execution (fun outcome => outcome = summary))
    (property : claim.eval inputs summary) : WP.spec execution (claim.eval inputs) :=
  AeneasSpec.consequence specification (fun _ exact => exact ▸ property)

theorem Postcondition.spec_of_state {payload : Scalar} {scope : Context}
    (claim : Postcondition payload scope) (inputs : Env scope)
    {execution : Result (Outcome payload)} {state : payload.denote}
    (specification : WP.spec execution (fun outcome => outcome.2 = state))
    (property : ∀ rustResult, claim.eval inputs (rustResult, state)) :
    WP.spec execution (claim.eval inputs) := by
  apply AeneasSpec.consequence specification
  intro ⟨rustResult, final⟩ same
  cases same
  exact property rustResult

def Wire.predicate {Word : Type} (word : Word → Nat) : Raw.Postcondition Word → Wire.Tree
  | .after expected => Wire.node 19 [Wire.value word expected]
  | .returned expected => Wire.node 20 [Wire.returned word expected]
  | .both left right => Wire.node 21 [Wire.predicate word left, Wire.predicate word right]
  | .guard condition claim => Wire.node 22 [Wire.value word condition, Wire.predicate word claim]
  | .alternative success claim => Wire.node 24 [.atom (if success then 1 else 0), Wire.predicate word claim]

def Wire.widenedPredicate {Word : Type} : Raw.Postcondition Word → Bool
  | .after expected => Wire.widenedValue expected
  | .returned expected => Wire.widenedReturned expected
  | .both left right => Wire.widenedPredicate left || Wire.widenedPredicate right
  | .guard condition claim => Wire.widenedValue condition || Wire.widenedPredicate claim
  | .alternative _ claim => Wire.widenedPredicate claim

/-- Schema two marks a claim containing negation or word comparison. -/
def Wire.predicateContract {Word : Type} (word : Word → Nat)
    (inputs : List Raw.ScalarType) (payload : Raw.ScalarType) (claim : Raw.Postcondition Word) : Wire.Tree :=
  Wire.node 23 [.atom (if Wire.widenedPredicate claim then 2 else 1), Wire.list (inputs.map Wire.sort), Wire.sort payload, Wire.predicate word claim]

theorem Wire.predicate_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b) {a b : Raw.Postcondition Word} :
    Wire.predicate word a = Wire.predicate word b ↔ a = b := by
  induction a generalizing b <;> cases b <;>
    simp_all [predicate, node_inj, value_inj word injective, returned_inj word injective]
  all_goals
    intro _
    split <;> split <;> simp_all

theorem Wire.predicateContract_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b)
    {ia ib : List Raw.ScalarType} {pa pb : Raw.ScalarType} {a b : Raw.Postcondition Word} :
    Wire.predicateContract word ia pa a = Wire.predicateContract word ib pb b ↔
      ia = ib ∧ pa = pb ∧ a = b := by
  have si : ∀ a b, sort a = sort b → a = b := fun _ _ => sort_inj.mp
  -- The schema atom is a function of the claim, so it adds no equation.
  constructor
  · intro same
    simp only [predicateContract, node_inj, list_inj, List.cons.injEq, List.map_inj_right si, sort_inj,
      predicate_inj word injective] at same
    exact ⟨same.2.2.1, same.2.2.2.1, same.2.2.2.2.1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem Wire.predicateContract_encode_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b)
    {ia ib : List Raw.ScalarType} {pa pb : Raw.ScalarType} {a b : Raw.Postcondition Word}
    (ha : (Wire.predicateContract word ia pa a).bounded)
    (hb : (Wire.predicateContract word ib pb b).bounded)
    (same : (Wire.predicateContract word ia pa a).encode = (Wire.predicateContract word ib pb b).encode) :
    ia = ib ∧ pa = pb ∧ a = b :=
  (Wire.predicateContract_inj word injective).mp (Wire.Tree.encode_injective ha hb same)

end Minerva.Verification.Issy.Symbolic

/-- info: 'Minerva.Verification.Issy.Symbolic.Scalar.embed_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Scalar.embed_eq

/-- info: 'Minerva.Verification.Issy.Symbolic.embedReturned_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.embedReturned_eq

/-- info: 'Minerva.Verification.Issy.Symbolic.embedReturned_isLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.embedReturned_isLeft

/-- info: 'Minerva.Verification.Issy.Symbolic.Postcondition.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Postcondition.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.Postcondition.spec_of_summary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Postcondition.spec_of_summary

/-- info: 'Minerva.Verification.Issy.Symbolic.Postcondition.spec_of_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Postcondition.spec_of_state

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.predicate_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.predicate_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.predicateContract_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.predicateContract_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.predicateContract_encode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.predicateContract_encode_inj
