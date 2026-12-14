import Issy.Lifecycle.Types
import Minerva.Verification.Issy.SymbolicWire

/-! Claims about the returned `Decision` of one generated lifecycle function.
Entries have the kinds Bool, U32, the generated `protocol.Slot` and `Option U32`.
Tags 25 to 29 of the shared wire encode them. The HOL images of `Slot` and
`Decision` remain a trusted correspondence. -/

namespace Minerva.Verification.Issy.LifecyclePredicate

open Aeneas.Std issy_lifecycle
open Minerva.Verification.Issy.Symbolic (Wire.Tree Wire.node Wire.list)

deriving instance DecidableEq for protocol.Slot
deriving instance DecidableEq for protocol.Decision

inductive Kind where
  | bool
  | word
  | slot
  | option
  | decision
  deriving DecidableEq

@[reducible] def Kind.denote : Kind → Type
  | .bool => Bool
  | .word => U32
  | .slot => protocol.Slot
  | .option => Option U32
  | .decision => protocol.Decision

def Kind.decEq : (kind : Kind) → DecidableEq kind.denote
  | .bool => inferInstanceAs (DecidableEq Bool)
  | .word => inferInstanceAs (DecidableEq U32)
  | .slot => inferInstanceAs (DecidableEq protocol.Slot)
  | .option => inferInstanceAs (DecidableEq (Option U32))
  | .decision => inferInstanceAs (DecidableEq protocol.Decision)

abbrev Context := List Kind

@[reducible] def Env : Context → Type
  | [] => Unit
  | kind :: rest => kind.denote × Env rest

inductive Entry : Context → Kind → Type where
  | here {kind : Kind} {rest : Context} : Entry (kind :: rest) kind
  | there {kind head : Kind} {rest : Context} : Entry rest kind → Entry (head :: rest) kind

def Entry.lookup : {scope : Context} → {kind : Kind} → Entry scope kind → Env scope → kind.denote
  | _, _, .here, inputs => inputs.1
  | _, _, .there entry, inputs => entry.lookup inputs.2

def Entry.position : {scope : Context} → {kind : Kind} → Entry scope kind → Nat
  | _, _, .here => 0
  | _, _, .there entry => entry.position + 1

/-- The admitted grammar: entries, Boolean connectives as branches, `Slot` and `Option`
equalities, and `Decision` constructors under branches. -/
inductive Term (scope : Context) : Kind → Type where
  | entry {kind : Kind} : Entry scope kind → Term scope kind
  | literal : Bool → Term scope .bool
  | word : U32 → Term scope .word
  | branch {kind : Kind} : Term scope .bool → Term scope kind → Term scope kind → Term scope kind
  | free : Term scope .word → Term scope .slot
  | active : Term scope .word → Term scope .slot
  | retiring : Term scope .word → Term scope .slot
  | exhausted : Term scope .slot
  | absent : Term scope .option
  | present : Term scope .word → Term scope .option
  | stale : Term scope .decision
  | needsOwner : Term scope .decision
  | ready : Term scope .decision
  | equal (kind : Kind) : Term scope kind → Term scope kind → Term scope .bool

def Term.eval {scope : Context} (inputs : Env scope) : {kind : Kind} → Term scope kind → kind.denote
  | _, .entry reference => reference.lookup inputs
  | _, .literal flag => flag
  | _, .word value => value
  | _, .branch condition yes no =>
      if condition.eval inputs then yes.eval inputs else no.eval inputs
  | _, .free payload => protocol.Slot.Free (payload.eval inputs)
  | _, .active payload => protocol.Slot.Active (payload.eval inputs)
  | _, .retiring payload => protocol.Slot.Retiring (payload.eval inputs)
  | _, .exhausted => protocol.Slot.Exhausted
  | _, .absent => Option.none
  | _, .present payload => Option.some (payload.eval inputs)
  | _, .stale => protocol.Decision.Stale
  | _, .needsOwner => protocol.Decision.NeedsOwner
  | _, .ready => protocol.Decision.Ready
  | _, .equal kind left right => @decide (left.eval inputs = right.eval inputs)
      (kind.decEq (left.eval inputs) (right.eval inputs))

/-- A claim relates the entries to the returned `Decision`. -/
inductive Claim (scope : Context) where
  | returned : Term scope .decision → Claim scope
  | both : Claim scope → Claim scope → Claim scope
  | guard : Term scope .bool → Claim scope → Claim scope

def Claim.eval {scope : Context} (inputs : Env scope) (outcome : protocol.Decision) :
    Claim scope → Prop
  | .returned expected => outcome = expected.eval inputs
  | .both left right => left.eval inputs outcome ∧ right.eval inputs outcome
  | .guard condition claim => condition.eval inputs = true → claim.eval inputs outcome

namespace Raw

inductive Value where
  | boolean : Bool → Value
  | word : U32 → Value
  | slot : protocol.Slot → Value
  | option : Option U32 → Value
  | decision : protocol.Decision → Value
  deriving DecidableEq

def Value.kind : Value → Kind
  | .boolean _ => .bool
  | .word _ => .word
  | .slot _ => .slot
  | .option _ => .option
  | .decision _ => .decision

/-- Variant indices follow the Rust declaration order. -/
def slotOf : Nat → U32 → Option protocol.Slot
  | 0, payload => some (.Free payload)
  | 1, payload => some (.Active payload)
  | 2, payload => some (.Retiring payload)
  | _, _ => none

def decisionOf : Nat → Option protocol.Decision
  | 0 => some .Stale
  | 1 => some .NeedsOwner
  | 2 => some .Ready
  | _ => none

inductive Term where
  | literal : Bool → Term
  | constant : U32 → Term
  | parameter : Nat → Term
  | branch : Term → Term → Term → Term
  | slotOf : Nat → Term → Term
  | exhausted : Term
  | absent : Term
  | present : Term → Term
  | decision : Nat → Term
  | equal : Kind → Term → Term → Term

def Term.eval (inputs : List Value) : Term → Option Value
  | .literal flag => some (.boolean flag)
  | .constant value => some (.word value)
  | .parameter index => inputs[index]?
  | .branch condition yes no =>
      match condition.eval inputs with
      | some (.boolean guard) => if guard then yes.eval inputs else no.eval inputs
      | _ => none
  | .slotOf variant payload =>
      match payload.eval inputs with
      | some (.word value) => Value.slot <$> Raw.slotOf variant value
      | _ => none
  | .exhausted => some (.slot .Exhausted)
  | .absent => some (.option none)
  | .present payload =>
      match payload.eval inputs with
      | some (.word value) => some (.option (some value))
      | _ => none
  | .decision variant => Value.decision <$> decisionOf variant
  | .equal kind left right =>
      match left.eval inputs, right.eval inputs with
      | some x, some y => if x.kind = kind ∧ y.kind = kind then some (.boolean (decide (x = y))) else none
      | _, _ => none

inductive Claim where
  | returned : Term → Claim
  | both : Claim → Claim → Claim
  | guard : Term → Claim → Claim

def Claim.eval (inputs : List Value) (outcome : Value) : Claim → Option Prop
  | .returned expected => (fun value => outcome = value) <$> expected.eval inputs
  | .both left right =>
      match left.eval inputs outcome, right.eval inputs outcome with
      | some p, some q => some (p ∧ q)
      | _, _ => none
  | .guard condition claim =>
      match condition.eval inputs, claim.eval inputs outcome with
      | some (.boolean flag), some p => some (flag = true → p)
      | _, _ => none

end Raw

def Kind.embed : {kind : Kind} → kind.denote → Raw.Value
  | .bool, value => .boolean value
  | .word, value => .word value
  | .slot, value => .slot value
  | .option, value => .option value
  | .decision, value => .decision value

def Env.embed : {scope : Context} → Env scope → List Raw.Value
  | [], _ => []
  | _ :: _, (head, tail) => Kind.embed head :: embed tail

def Term.quote {scope : Context} : {kind : Kind} → Term scope kind → Raw.Term
  | _, .entry reference => .parameter reference.position
  | _, .literal flag => .literal flag
  | _, .word value => .constant value
  | _, .branch condition yes no => .branch condition.quote yes.quote no.quote
  | _, .free payload => .slotOf 0 payload.quote
  | _, .active payload => .slotOf 1 payload.quote
  | _, .retiring payload => .slotOf 2 payload.quote
  | _, .exhausted => .exhausted
  | _, .absent => .absent
  | _, .present payload => .present payload.quote
  | _, .stale => .decision 0
  | _, .needsOwner => .decision 1
  | _, .ready => .decision 2
  | _, .equal kind left right => .equal kind left.quote right.quote

def Claim.quote {scope : Context} : Claim scope → Raw.Claim
  | .returned expected => .returned expected.quote
  | .both left right => .both left.quote right.quote
  | .guard condition claim => .guard condition.quote claim.quote

theorem Kind.embed_kind {kind : Kind} (value : kind.denote) : (Kind.embed value).kind = kind := by
  cases kind <;> rfl

theorem Kind.embed_eq {kind : Kind} (left right : kind.denote) :
    Kind.embed left = Kind.embed right ↔ left = right := by
  cases kind <;> simp [Kind.embed]

theorem Entry.lookup_embed {scope : Context} {kind : Kind} (entry : Entry scope kind) (inputs : Env scope) :
    inputs.embed[entry.position]? = some (Kind.embed (entry.lookup inputs)) := by
  induction entry with
  | here => rfl
  | there entry ih => exact ih inputs.2

theorem Term.eval_quote {scope : Context} {kind : Kind} (term : Term scope kind) (inputs : Env scope) :
    term.quote.eval inputs.embed = some (Kind.embed (term.eval inputs)) := by
  induction term with
  | entry reference => exact reference.lookup_embed inputs
  | literal => rfl
  | word => rfl
  | branch condition yes no ihc ihy ihn =>
      simp only [quote, Raw.Term.eval, ihc, Kind.embed, eval]
      cases condition.eval inputs <;> assumption
  | free payload ih => simp [quote, Raw.Term.eval, ih, Kind.embed, Raw.slotOf, eval]
  | active payload ih => simp [quote, Raw.Term.eval, ih, Kind.embed, Raw.slotOf, eval]
  | retiring payload ih => simp [quote, Raw.Term.eval, ih, Kind.embed, Raw.slotOf, eval]
  | exhausted => rfl
  | absent => rfl
  | present payload ih => simp [quote, Raw.Term.eval, ih, Kind.embed, eval]
  | stale => rfl
  | needsOwner => rfl
  | ready => rfl
  | equal kind left right ihl ihr =>
      simp only [quote, Raw.Term.eval, ihl, ihr, Kind.embed_kind, and_self, if_true, eval]
      congr 2
      exact decide_eq_decide.mpr (Kind.embed_eq _ _)

theorem Claim.eval_quote {scope : Context} (claim : Claim scope) (inputs : Env scope)
    (outcome : protocol.Decision) :
    claim.quote.eval inputs.embed (.decision outcome) = some (claim.eval inputs outcome) := by
  induction claim with
  | returned expected =>
      simp [quote, Raw.Claim.eval, Term.eval_quote, Kind.embed, eval]
  | both left right ihl ihr => simp [quote, Raw.Claim.eval, ihl, ihr, eval]
  | guard condition claim ih =>
      simp [quote, Raw.Claim.eval, Term.eval_quote, Kind.embed, ih, eval]

/-! Tags 2 to 5 and 20 to 22 keep their meaning. Tags 25 to 28 add constructors and sorted
equality. Tag 29 opens a lifecycle outcome contract; its first atom is the version. -/

def Kind.tree : Kind → Wire.Tree
  | .bool => .atom 0
  | .word => .atom 1
  | .slot => .atom 2
  | .option => .atom 3
  | .decision => .atom 4

def Raw.Term.tree : Raw.Term → Wire.Tree
  | .literal flag => Wire.node 2 [.atom (if flag then 1 else 0)]
  | .constant value => Wire.node 3 [.atom value.val]
  | .parameter index => Wire.node 4 [.atom index]
  | .branch condition yes no => Wire.node 5 [condition.tree, yes.tree, no.tree]
  | .slotOf variant payload => Wire.node 25 [.atom variant, payload.tree]
  | .exhausted => Wire.node 25 [.atom 3]
  | .decision variant => Wire.node 26 [.atom variant]
  | .absent => Wire.node 27 [.atom 0]
  | .present payload => Wire.node 27 [.atom 1, payload.tree]
  | .equal kind left right => Wire.node 28 [kind.tree, left.tree, right.tree]

def Raw.Claim.tree : Raw.Claim → Wire.Tree
  | .returned expected => Wire.node 20 [expected.tree]
  | .both left right => Wire.node 21 [left.tree, right.tree]
  | .guard condition claim => Wire.node 22 [condition.tree, claim.tree]

/-- Version 1, entry kinds, the returned kind, then the claim. -/
def contract (inputs : List Kind) (claim : Raw.Claim) : Wire.Tree :=
  Wire.node 29 [.atom 1, Wire.list (inputs.map Kind.tree), Kind.decision.tree, claim.tree]

theorem Kind.tree_inj {a b : Kind} : a.tree = b.tree ↔ a = b := by
  cases a <;> cases b <;> simp [Kind.tree]

theorem word_val_inj {a b : U32} : a.val = b.val ↔ a = b := by
  constructor
  · intro same
    exact U32.bv_eq_imp_eq a b (BitVec.eq_of_toNat_eq same)
  · rintro rfl
    rfl

theorem Raw.Term.tree_inj {a b : Raw.Term} : a.tree = b.tree ↔ a = b := by
  induction a generalizing b <;> cases b <;>
    simp_all [Raw.Term.tree, Symbolic.Wire.node_inj, Kind.tree_inj, word_val_inj]
  all_goals
    rename_i x y
    cases x <;> cases y <;> simp

theorem Raw.Claim.tree_inj {a b : Raw.Claim} : a.tree = b.tree ↔ a = b := by
  induction a generalizing b <;> cases b <;>
    simp_all [Raw.Claim.tree, Symbolic.Wire.node_inj, Raw.Term.tree_inj]

theorem contract_inj {ia ib : List Kind} {a b : Raw.Claim} :
    contract ia a = contract ib b ↔ ia = ib ∧ a = b := by
  have kinds : ∀ x y : Kind, x.tree = y.tree → x = y := fun _ _ => Kind.tree_inj.mp
  simp [contract, Symbolic.Wire.node_inj, Symbolic.Wire.list_inj, List.map_inj_right kinds,
    Raw.Claim.tree_inj]

theorem contract_encode_inj {ia ib : List Kind} {a b : Raw.Claim}
    (ha : (contract ia a).bounded) (hb : (contract ib b).bounded)
    (same : (contract ia a).encode = (contract ib b).encode) : ia = ib ∧ a = b :=
  contract_inj.mp (Wire.Tree.encode_injective ha hb same)

/-! The `protocol::dispatch` annotation as the HOL reader quotes it. The Python and HOL
encoders must produce the pinned bytes. -/

def dispatchClaim : Claim [.slot, .word, .option] :=
  .returned (.branch (.equal .slot (.entry .here) (.active (.entry (.there .here))))
    (.branch (.equal .option (.entry (.there (.there .here))) (.present (.entry (.there .here))))
      .ready .needsOwner)
    .stale)

theorem dispatchClaim_eval (slot : protocol.Slot) (notification : U32) (owner : Option U32)
    (outcome : protocol.Decision) :
    dispatchClaim.eval (slot, notification, owner, ()) outcome ↔
      outcome = if slot = .Active notification then
        (if owner = some notification then .Ready else .NeedsOwner) else .Stale := by
  simp [dispatchClaim, Claim.eval, Term.eval, Entry.lookup]

set_option maxRecDepth 16384 in
theorem dispatchClaim_wire :
    (contract [.slot, .word, .option] dispatchClaim.quote).bounded ∧
    (contract [.slot, .word, .option] dispatchClaim.quote).encode =
      [1, 0, 29, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 3, 0,
        0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 1, 1, 0, 20, 0, 0, 0, 1, 1, 0, 5, 0, 0, 0, 1, 1,
        0, 28, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        1, 1, 0, 25, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 5, 0, 0, 0, 1, 1, 0, 28, 0, 0, 0, 1, 0, 3,
        0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 27, 0, 0, 0, 1,
        0, 1, 0, 0, 0, 1, 1, 0, 4, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 1, 1, 0, 26, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 26, 0, 0, 0,
        1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 26, 0, 0, 0, 1, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :=
  ⟨by decide, rfl⟩

end Minerva.Verification.Issy.LifecyclePredicate

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Kind.embed_kind' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Kind.embed_kind

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Kind.embed_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Kind.embed_eq

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Entry.lookup_embed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Entry.lookup_embed

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Term.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Term.eval_quote

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Claim.eval_quote' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Claim.eval_quote

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Kind.tree_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Kind.tree_inj

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.word_val_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.word_val_inj

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Raw.Term.tree_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Raw.Term.tree_inj

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.Raw.Claim.tree_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.Raw.Claim.tree_inj

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.contract_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.contract_inj

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.contract_encode_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.contract_encode_inj

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.dispatchClaim_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.dispatchClaim_eval

/-- info: 'Minerva.Verification.Issy.LifecyclePredicate.dispatchClaim_wire' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecyclePredicate.dispatchClaim_wire
