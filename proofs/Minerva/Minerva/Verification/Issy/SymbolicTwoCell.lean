import Minerva.Verification.Issy.SymbolicModule
import Minerva.Verification.Issy.SymbolicPredicate

/-! Two mutable cells of one root function. The pinned Aeneas returns both given-back
values inside the result tuple, right-nested in source order: `(returned, first, second)`.
Tag 30 encodes a two-cell observation and tag 31 a claim about one final cell by position.
Tag 32 opens a two-cell predicate contract; its first atom is the version. Tags 9 and 19
keep their one-cell meaning. The HOL images remain a trusted correspondence. -/

namespace Minerva.Verification.Issy.Symbolic

open Aeneas.Std

/-- The Rust result, then the final values of the first and second cells. -/
abbrev Outcome₂ (payload : Scalar) :=
  (core.result.Result payload.denote payload.denote) × payload.denote × payload.denote

inductive Observation₂ (payload : Scalar) (scope : Context) where
  | triple : Returned payload scope → Value scope payload → Value scope payload →
      Observation₂ payload scope
  | branch : Value scope .bool → Observation₂ payload scope → Observation₂ payload scope →
      Observation₂ payload scope

def Observation₂.eval {payload : Scalar} {scope : Context} (inputs : Env scope) :
    Observation₂ payload scope → Outcome₂ payload
  | .triple returned first second => (returned.eval inputs, first.eval inputs, second.eval inputs)
  | .branch condition yes no => if condition.eval inputs then yes.eval inputs else no.eval inputs

abbrev Raw.Cells (Word : Type) := Sum (Raw.Scalar Word) (Raw.Scalar Word) × Raw.Scalar Word × Raw.Scalar Word

inductive Raw.Observation₂ (Word : Type) where
  | triple : Raw.Returned Word → Raw.Value Word → Raw.Value Word → Raw.Observation₂ Word
  | branch : Raw.Value Word → Raw.Observation₂ Word → Raw.Observation₂ Word → Raw.Observation₂ Word

def Raw.Observation₂.eval {Word : Type} [DecidableEq Word] [LT Word] [LE Word]
    [DecidableLT Word] [DecidableLE Word] (inputs : List (Raw.Scalar Word)) :
    Raw.Observation₂ Word → Option (Raw.Cells Word)
  | .triple returned first second =>
      match returned.eval inputs, first.eval inputs, second.eval inputs with
      | some result, some one, some two => some (result, one, two)
      | _, _, _ => none
  | .branch condition yes no =>
      match condition.eval inputs with
      | some (.boolean guard) => if guard then yes.eval inputs else no.eval inputs
      | _ => none

def Raw.Cells.matches {Word : Type} (value : Raw.Cells Word) (sort : Raw.ScalarType) : Bool :=
  (match value.1 with | .inl payload | .inr payload => payload.matches sort) &&
    value.2.1.matches sort && value.2.2.matches sort

/-- The root of a two-cell contract. No callee observes two cells. -/
structure Raw.Root₂ (Word : Type) where
  parameters : List Raw.ScalarType
  payload : Raw.ScalarType
  code : Raw.Program Word (Raw.Observation₂ Word)

def Raw.Root₂.eval {Word : Type} [DecidableEq Word] [LT Word] [LE Word]
    [DecidableLT Word] [DecidableLE Word] (root : Raw.Root₂ Word) (helpers : Raw.Helpers Word)
    (inputs : List (Raw.Scalar Word)) : Option (Raw.Cells Word) :=
  if Raw.matchesArguments inputs root.parameters then
    match root.code.eval Raw.Observation₂.eval helpers inputs with
    | some value => if value.matches root.payload then some value else none
    | none => none
  else none

def embedOutcome₂ {payload : Scalar} (outcome : Outcome₂ payload) : Raw.Cells U32 :=
  (embedReturned outcome.1, Scalar.embed outcome.2.1, Scalar.embed outcome.2.2)

def Observation₂.quote {payload : Scalar} {scope : Context} :
    Observation₂ payload scope → Raw.Observation₂ U32
  | .triple returned first second => .triple returned.quote first.quote second.quote
  | .branch condition yes no => .branch condition.quote yes.quote no.quote

theorem Observation₂.eval_quote {payload : Scalar} {scope : Context}
    (term : Observation₂ payload scope) (inputs : Env scope) :
    term.quote.eval inputs.embed = some (embedOutcome₂ (term.eval inputs)) := by
  induction term with
  | triple returned first second =>
      simp only [quote, Raw.Observation₂.eval, Returned.eval_quote, Value.eval_quote, eval,
        embedOutcome₂]
  | branch condition yes no ihy ihn =>
      simp only [quote, Raw.Observation₂.eval, Value.eval_quote, Scalar.embed, eval]
      cases condition.eval inputs <;> assumption

theorem matches_embedOutcome₂ {payload : Scalar} (value : Outcome₂ payload) :
    (embedOutcome₂ value).matches payload.sort = true := by
  rcases value with ⟨returned, first, second⟩
  cases returned <;> simp [embedOutcome₂, embedReturned, Raw.Cells.matches, Scalar.matches_embed]

def quoteRoot₂ {inventory : HelperInventory} {scope : Context} {payload : Scalar}
    (code : Computation inventory (Observation₂ payload) scope) : Raw.Root₂ U32 :=
  ⟨scope.map Scalar.sort, payload.sort, code.quote Observation₂.quote⟩

/-- A quoted two-cell root agrees with typed evaluation under any realizing helper table. -/
theorem eval_quoteRoot₂ {inventory : HelperInventory} {scope : Context} {payload : Scalar}
    (code : Computation inventory (Observation₂ payload) scope)
    (helpers : HelperEnv inventory.signatures) (raw : Raw.Helpers U32)
    (realizes : helpers.Realizes raw) (inputs : Env scope) :
    (quoteRoot₂ code).eval raw inputs.embed =
      some (embedOutcome₂ (code.eval helpers Observation₂.eval inputs)) := by
  have exact_ := Computation.eval_quote_of_realizes
    Observation₂.eval Observation₂.quote embedOutcome₂ Raw.Observation₂.eval
    (fun inputs term => Observation₂.eval_quote term inputs) helpers raw realizes code inputs
  simp only [quoteRoot₂, Raw.Root₂.eval, Env.matches_embed, ↓reduceIte, exact_,
    matches_embedOutcome₂]

/-! Claims about a two-cell outcome. `after` names a final cell by source position. -/

def Outcome₂.final {payload : Scalar} (outcome : Outcome₂ payload) (index : Fin 2) :
    payload.denote :=
  if index.val = 0 then outcome.2.1 else outcome.2.2

/-- `true` when the Rust result is `Ok`. Backend failure produces no outcome. -/
def Outcome₂.succeeded {payload : Scalar} (outcome : Outcome₂ payload) : Bool :=
  match outcome.1 with
  | .Ok _ => true
  | .Err _ => false

inductive Postcondition₂ (payload : Scalar) (scope : Context) where
  | after : Fin 2 → Value scope payload → Postcondition₂ payload scope
  | returned : Returned payload scope → Postcondition₂ payload scope
  | both : Postcondition₂ payload scope → Postcondition₂ payload scope → Postcondition₂ payload scope
  | guard : Value scope .bool → Postcondition₂ payload scope → Postcondition₂ payload scope
  | alternative : Bool → Postcondition₂ payload scope → Postcondition₂ payload scope

def Postcondition₂.eval {payload : Scalar} {scope : Context} (inputs : Env scope)
    (outcome : Outcome₂ payload) : Postcondition₂ payload scope → Prop
  | .after index value => outcome.final index = value.eval inputs
  | .returned value => outcome.1 = value.eval inputs
  | .both left right => left.eval inputs outcome ∧ right.eval inputs outcome
  | .guard condition claim => condition.eval inputs = true → claim.eval inputs outcome
  | .alternative success claim => Outcome₂.succeeded outcome = success → claim.eval inputs outcome

/-- Positions other than 0 and 1 have no final value. -/
def Raw.Cells.final {Word : Type} (value : Raw.Cells Word) : Nat → Option (Raw.Scalar Word)
  | 0 => some value.2.1
  | 1 => some value.2.2
  | _ => none

inductive Raw.Postcondition₂ (Word : Type) where
  | after : Nat → Raw.Value Word → Raw.Postcondition₂ Word
  | returned : Raw.Returned Word → Raw.Postcondition₂ Word
  | both : Raw.Postcondition₂ Word → Raw.Postcondition₂ Word → Raw.Postcondition₂ Word
  | guard : Raw.Value Word → Raw.Postcondition₂ Word → Raw.Postcondition₂ Word
  | alternative : Bool → Raw.Postcondition₂ Word → Raw.Postcondition₂ Word

def Raw.Postcondition₂.eval {Word : Type} [DecidableEq Word] [LT Word] [LE Word]
    [DecidableLT Word] [DecidableLE Word] (inputs : List (Raw.Scalar Word))
    (outcome : Raw.Cells Word) : Raw.Postcondition₂ Word → Option Prop
  | .after index value =>
      match outcome.final index, value.eval inputs with
      | some final, some expected => some (final = expected)
      | _, _ => none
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

def Postcondition₂.quote {payload : Scalar} {scope : Context} :
    Postcondition₂ payload scope → Raw.Postcondition₂ U32
  | .after index value => .after index.val value.quote
  | .returned value => .returned value.quote
  | .both left right => .both left.quote right.quote
  | .guard condition claim => .guard condition.quote claim.quote
  | .alternative success claim => .alternative success claim.quote

theorem Outcome₂.final_embed {payload : Scalar} (outcome : Outcome₂ payload) (index : Fin 2) :
    (embedOutcome₂ outcome).final index.val = some (Scalar.embed (outcome.final index)) := by
  rcases index with ⟨_ | _ | position, bound⟩
  · rfl
  · rfl
  · exact absurd bound (by omega)

theorem embedOutcome₂_isLeft {payload : Scalar} (outcome : Outcome₂ payload) :
    (embedReturned outcome.1).isLeft = Outcome₂.succeeded outcome := by
  rcases outcome with ⟨_ | _, _⟩ <;> rfl

theorem Postcondition₂.eval_quote {payload : Scalar} {scope : Context}
    (claim : Postcondition₂ payload scope) (inputs : Env scope) (outcome : Outcome₂ payload) :
    claim.quote.eval inputs.embed (embedOutcome₂ outcome) = some (claim.eval inputs outcome) := by
  induction claim with
  | after index value =>
      simp only [quote, Raw.Postcondition₂.eval, Outcome₂.final_embed, Value.eval_quote, eval,
        Scalar.embed_eq]
  | returned value =>
      simp [quote, Raw.Postcondition₂.eval, Returned.eval_quote, embedOutcome₂, embedReturned_eq,
        eval]
  | both left right ihl ihr => simp [quote, Raw.Postcondition₂.eval, ihl, ihr, eval]
  | guard condition claim ih =>
      simp [quote, Raw.Postcondition₂.eval, Value.eval_quote, Scalar.embed, ih, eval]
  | alternative success claim ih =>
      simp only [quote, Raw.Postcondition₂.eval, ih, eval]
      exact congrArg (fun succeeded => some (succeeded = success → claim.eval inputs outcome))
        (embedOutcome₂_isLeft outcome)

theorem Postcondition₂.spec_of_summary {payload : Scalar} {scope : Context}
    (claim : Postcondition₂ payload scope) (inputs : Env scope)
    {execution : Result (Outcome₂ payload)} {summary : Outcome₂ payload}
    (specification : WP.spec execution (fun outcome => outcome = summary))
    (property : claim.eval inputs summary) : WP.spec execution (claim.eval inputs) :=
  AeneasSpec.consequence specification (fun _ exact => exact ▸ property)

/-- Both final cells fix every claim that holds for all Rust results. -/
theorem Postcondition₂.spec_of_states {payload : Scalar} {scope : Context}
    (claim : Postcondition₂ payload scope) (inputs : Env scope)
    {execution : Result (Outcome₂ payload)} {states : payload.denote × payload.denote}
    (specification : WP.spec execution (fun outcome => outcome.2 = states))
    (property : ∀ rustResult, claim.eval inputs (rustResult, states)) :
    WP.spec execution (claim.eval inputs) := by
  apply AeneasSpec.consequence specification
  intro ⟨rustResult, finals⟩ same
  cases same
  exact property rustResult

/-! Wire trees. A two-cell module keeps the one-cell layout with triple leaves; a two-cell
predicate contract has its own header. -/

def Wire.observation₂ {Word : Type} (word : Word → Nat) : Raw.Observation₂ Word → Wire.Tree
  | .triple result first second =>
      Wire.node 30 [Wire.returned word result, Wire.value word first, Wire.value word second]
  | .branch c a b => Wire.node 10 [Wire.value word c, Wire.observation₂ word a, Wire.observation₂ word b]

def Wire.root₂ {Word : Type} (word : Word → Nat) (root : Raw.Root₂ Word) : Wire.Tree :=
  Wire.node 17 [.atom 0, Wire.list (root.parameters.map Wire.sort),
    Wire.node 16 [Wire.sort root.payload, Wire.program word (Wire.observation₂ word) root.code]]

/-- Version, primitive model, root 0, then the root and newest-first helper definitions. -/
def Wire.widenedObservation₂ {Word : Type} : Raw.Observation₂ Word → Bool
  | .triple result first second =>
      Wire.widenedReturned result || Wire.widenedValue first || Wire.widenedValue second
  | .branch condition yes no =>
      Wire.widenedValue condition || Wire.widenedObservation₂ yes || Wire.widenedObservation₂ no

/-- Operator use in the root or any helper selects schema two; cell count is independent. -/
def Wire.schema₂ {Word : Type} (root : Raw.Root₂ Word) (helpers : List (Raw.Definition Word)) : Nat :=
  if Wire.widenedProgram Wire.widenedObservation₂ root.code ||
      helpers.any (fun entry => Wire.widenedBody entry.body) then 2 else 1

def Wire.module₂ {Word : Type} (word : Word → Nat) (root : Raw.Root₂ Word)
    (helpers : List (Raw.Definition Word)) : Wire.Tree :=
  Wire.node 18 [.atom (Wire.schema₂ root helpers), .atom 1, .atom 0,
    Wire.list (Wire.root₂ word root :: helpers.map (Wire.definition word))]

def Wire.predicate₂ {Word : Type} (word : Word → Nat) : Raw.Postcondition₂ Word → Wire.Tree
  | .after index expected => Wire.node 31 [.atom index, Wire.value word expected]
  | .returned expected => Wire.node 20 [Wire.returned word expected]
  | .both left right => Wire.node 21 [Wire.predicate₂ word left, Wire.predicate₂ word right]
  | .guard condition claim => Wire.node 22 [Wire.value word condition, Wire.predicate₂ word claim]
  | .alternative success claim =>
      Wire.node 24 [.atom (if success then 1 else 0), Wire.predicate₂ word claim]

def Wire.widenedPredicate₂ {Word : Type} : Raw.Postcondition₂ Word → Bool
  | .after _ expected => Wire.widenedValue expected
  | .returned expected => Wire.widenedReturned expected
  | .both left right => Wire.widenedPredicate₂ left || Wire.widenedPredicate₂ right
  | .guard condition claim => Wire.widenedValue condition || Wire.widenedPredicate₂ claim
  | .alternative _ claim => Wire.widenedPredicate₂ claim

/-- Schema, entry sorts, payload sort, then the claim. -/
def Wire.contract₂ {Word : Type} (word : Word → Nat) (inputs : List Raw.ScalarType)
    (payload : Raw.ScalarType) (claim : Raw.Postcondition₂ Word) : Wire.Tree :=
  Wire.node 32 [.atom (if Wire.widenedPredicate₂ claim then 2 else 1), Wire.list (inputs.map Wire.sort), Wire.sort payload, Wire.predicate₂ word claim]

theorem Wire.observation₂_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b) {a b : Raw.Observation₂ Word} :
    Wire.observation₂ word a = Wire.observation₂ word b ↔ a = b := by
  induction a generalizing b with
  | triple result first second =>
      cases b <;> simp [observation₂, node_inj, returned_inj word injective, value_inj word injective]
  | branch c left right ihl ihr =>
      cases b <;> simp [observation₂, node_inj, value_inj word injective, ihl, ihr]

/-- No two-cell observation has the tree of a one-cell observation. -/
theorem Wire.observation₂_ne_observation {Word : Type} (word : Word → Nat)
    (a : Raw.Observation₂ Word) (b : Raw.Observation Word) :
    Wire.observation₂ word a ≠ Wire.observation word b := by
  induction a generalizing b with
  | triple => cases b <;> simp [observation₂, observation, node_inj]
  | branch c left right ihl _ =>
      cases b <;> simp [observation₂, observation, node_inj]
      intro _ same
      exact absurd same (ihl _)

/-- Programs whose leaf trees never meet have distinct trees. -/
theorem Wire.program_ne {Word α β : Type} (word : Word → Nat)
    (first : α → Wire.Tree) (second : β → Wire.Tree) (apart : ∀ a b, first a ≠ second b)
    (a : Raw.Program Word α) (b : Raw.Program Word β) :
    Wire.program word first a ≠ Wire.program word second b := by
  induction a generalizing b with
  | done result => cases b <;> simp [program, node_inj, apart]
  | branch c yes no ihy _ =>
      cases b <;> simp [program, node_inj]
      intro _ same
      exact absurd same (ihy _)
  | call identity arguments next ih =>
      cases b <;> simp [program, node_inj]
      intro _ _ same
      exact absurd same (ih _)
  | callCell identity arguments yes no ihy _ =>
      cases b <;> simp [program, node_inj]
      intro _ _ same
      exact absurd same (ihy _)

/-- A two-cell module is never the tree of a one-cell module. -/
theorem Wire.module₂_ne_module {Word : Type} (word : Word → Nat) (root : Raw.Root₂ Word)
    (helpers : List (Raw.Definition Word)) (selected : Nat) (definitions : List (Raw.Definition Word)) :
    Wire.module₂ word root helpers ≠ Wire.module word selected definitions := by
  intro same
  cases definitions with
  | nil => simp [module₂, module, node_inj, list] at same
  | cons head rest =>
      rcases head with ⟨identity, parameters, body⟩
      cases body with
      | scalar sort code => simp [module₂, module, root₂, definition, body, node_inj, list_inj] at same
      | cell sort code =>
          simp [module₂, module, root₂, definition, body, node_inj, list_inj] at same
          exact Wire.program_ne word _ _ (Wire.observation₂_ne_observation word) _ _ same.2.2.2.2.2.1

theorem Wire.root₂_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {a b : Raw.Root₂ Word} : Wire.root₂ word a = Wire.root₂ word b ↔ a = b := by
  have si : ∀ a b, sort a = sort b → a = b := fun _ _ => sort_inj.mp
  have oi : ∀ a b, observation₂ word a = observation₂ word b → a = b :=
    fun _ _ => (observation₂_inj word injective).mp
  rcases a with ⟨pa, sa, ca⟩
  rcases b with ⟨pb, sb, cb⟩
  simp [root₂, node_inj, list_inj, List.map_inj_right si, sort_inj,
    program_inj word (observation₂ word) injective oi]

theorem Wire.module₂_inj {Word : Type} (word : Word → Nat) (injective : ∀ a b, word a = word b → a = b)
    {ra rb : Raw.Root₂ Word} {a b : List (Raw.Definition Word)} :
    Wire.module₂ word ra a = Wire.module₂ word rb b ↔ ra = rb ∧ a = b := by
  have di : ∀ a b, definition word a = definition word b → a = b :=
    fun _ _ => (definition_inj word injective).mp
  constructor
  · intro same
    simp only [module₂, node_inj, list_inj, List.cons.injEq, Tree.atom.injEq,
      root₂_inj word injective, List.map_inj_right di] at same
    exact same.2.2.2.2.1
  · rintro ⟨rfl, rfl⟩
    rfl

theorem Wire.module₂_encode_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b)
    {ra rb : Raw.Root₂ Word} {a b : List (Raw.Definition Word)}
    (ha : (Wire.module₂ word ra a).bounded) (hb : (Wire.module₂ word rb b).bounded)
    (same : (Wire.module₂ word ra a).encode = (Wire.module₂ word rb b).encode) : ra = rb ∧ a = b :=
  (Wire.module₂_inj word injective).mp (Wire.Tree.encode_injective ha hb same)

theorem Wire.predicate₂_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b) {a b : Raw.Postcondition₂ Word} :
    Wire.predicate₂ word a = Wire.predicate₂ word b ↔ a = b := by
  induction a generalizing b <;> cases b <;>
    simp_all [predicate₂, node_inj, value_inj word injective, returned_inj word injective]
  all_goals
    intro _
    split <;> split <;> simp_all

theorem Wire.contract₂_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b)
    {ia ib : List Raw.ScalarType} {pa pb : Raw.ScalarType} {a b : Raw.Postcondition₂ Word} :
    Wire.contract₂ word ia pa a = Wire.contract₂ word ib pb b ↔ ia = ib ∧ pa = pb ∧ a = b := by
  have si : ∀ a b, sort a = sort b → a = b := fun _ _ => sort_inj.mp
  constructor
  · intro same
    simp only [contract₂, node_inj, list_inj, List.cons.injEq, List.map_inj_right si, sort_inj,
      predicate₂_inj word injective] at same
    exact ⟨same.2.2.1, same.2.2.2.1, same.2.2.2.2.1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem Wire.contract₂_encode_inj {Word : Type} (word : Word → Nat)
    (injective : ∀ a b, word a = word b → a = b)
    {ia ib : List Raw.ScalarType} {pa pb : Raw.ScalarType} {a b : Raw.Postcondition₂ Word}
    (ha : (Wire.contract₂ word ia pa a).bounded) (hb : (Wire.contract₂ word ib pb b).bounded)
    (same : (Wire.contract₂ word ia pa a).encode = (Wire.contract₂ word ib pb b).encode) :
    ia = ib ∧ pa = pb ∧ a = b :=
  (Wire.contract₂_inj word injective).mp (Wire.Tree.encode_injective ha hb same)

/-- The header separates two-cell claims from one-cell claims with the same atoms. -/
theorem Wire.contract₂_ne_predicateContract {Word : Type} (word : Word → Nat)
    (ia ib : List Raw.ScalarType) (pa pb : Raw.ScalarType)
    (a : Raw.Postcondition₂ Word) (b : Raw.Postcondition Word) :
    Wire.contract₂ word ia pa a ≠ Wire.predicateContract word ib pb b := by
  simp [contract₂, predicateContract, node_inj]

/-! The guarded claim of the two-cell exchange fixture, as the HOL reader quotes it. The
Python and HOL encoders must produce the pinned bytes. -/

def exchangeClaim : Postcondition₂ .u32 [.u32, .u32, .bool] :=
  .both (.returned (.branch (.booleanParam (.there (.there .here))) (.ok (.param .here))
      (.err (.param .here))))
    (.both (.alternative true (.both (.after 0 (.param (.there .here))) (.after 1 (.param .here))))
      (.alternative false (.both (.after 0 (.param .here)) (.after 1 (.param (.there .here))))))

theorem exchangeClaim_eval (left right : U32) (allowed : Bool) (outcome : Outcome₂ .u32) :
    exchangeClaim.eval (left, right, allowed, ()) outcome ↔
      outcome.1 = (if allowed then .Ok left else .Err left) ∧
      (Outcome₂.succeeded outcome = true → outcome.2.1 = right ∧ outcome.2.2 = left) ∧
      (Outcome₂.succeeded outcome = false → outcome.2.1 = left ∧ outcome.2.2 = right) := by
  cases allowed <;>
    simp [exchangeClaim, Postcondition₂.eval, Outcome₂.final, Returned.eval, Value.eval,
      Value.eval_booleanParam, Slot.lookup]

set_option maxRecDepth 16384 in
theorem exchangeClaim_wire :
    (Wire.contract₂ (fun value : U32 => value.val) [.word, .word, .bool] .word exchangeClaim.quote).bounded ∧
    (Wire.contract₂ (fun value : U32 => value.val) [.word, .word, .bool] .word exchangeClaim.quote).encode =
      [1, 0, 32, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 21, 0, 0, 0, 1, 1, 0, 20, 0, 0, 0, 1,
        1, 0, 8, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 6, 0,
        0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 7,
        0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 21, 0, 0, 0, 1, 1, 0, 24, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1,
        1, 0, 21, 0, 0, 0, 1, 1, 0, 31, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0,
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 31, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1,
        0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 1, 1, 0, 24, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 21, 0, 0, 0, 1, 1, 0, 31, 0, 0,
        0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 1, 1, 0, 31, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0] :=
  ⟨by decide, rfl⟩

end Minerva.Verification.Issy.Symbolic

/-- info: 'Minerva.Verification.Issy.Symbolic.Observation₂.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Observation₂.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.matches_embedOutcome₂' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.matches_embedOutcome₂

/-- info: 'Minerva.Verification.Issy.Symbolic.eval_quoteRoot₂' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.eval_quoteRoot₂

/-- info: 'Minerva.Verification.Issy.Symbolic.Outcome₂.final_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Outcome₂.final_embed

/-- info: 'Minerva.Verification.Issy.Symbolic.embedOutcome₂_isLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.embedOutcome₂_isLeft

/-- info: 'Minerva.Verification.Issy.Symbolic.Postcondition₂.eval_quote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Postcondition₂.eval_quote

/-- info: 'Minerva.Verification.Issy.Symbolic.Postcondition₂.spec_of_summary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Postcondition₂.spec_of_summary

/-- info: 'Minerva.Verification.Issy.Symbolic.Postcondition₂.spec_of_states' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Postcondition₂.spec_of_states

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.observation₂_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.observation₂_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.observation₂_ne_observation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.observation₂_ne_observation

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.program_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.program_ne

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.module₂_ne_module' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.module₂_ne_module

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.root₂_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.root₂_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.module₂_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.module₂_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.module₂_encode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.module₂_encode_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.predicate₂_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.predicate₂_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.contract₂_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.contract₂_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.contract₂_encode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.contract₂_encode_inj

/-- info: 'Minerva.Verification.Issy.Symbolic.Wire.contract₂_ne_predicateContract' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.Wire.contract₂_ne_predicateContract

/-- info: 'Minerva.Verification.Issy.Symbolic.exchangeClaim_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.exchangeClaim_eval

/-- info: 'Minerva.Verification.Issy.Symbolic.exchangeClaim_wire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.Symbolic.exchangeClaim_wire
