import Vav.Semantics

namespace Vav.Indexed

open Aeneas.Std vav_core

inductive Term (arity : Nat) where
  | lit : Bool → Term arity
  | param : Fin arity → Term arity
  | branch : Term arity → Term arity → Term arity → Term arity

def Env : Nat → Type
  | 0 => Unit
  | arity + 1 => Bool × Env arity

def lookup : {arity : Nat} → Fin arity → Env arity → Bool
  | 0, slot, _ => Fin.elim0 slot
  | _ + 1, slot, inputs => Fin.cases inputs.1 (fun tail => lookup tail inputs.2) slot

variable {arity : Nat}

def eval : Term arity → Env arity → Bool
  | .lit value, _ => value
  | .param slot, inputs => lookup slot inputs
  | .branch condition yes no, inputs =>
      if eval condition inputs then eval yes inputs else eval no inputs

def nodes : Term arity → Nat
  | .lit _ | .param _ => 1
  | .branch condition yes no => 1 + nodes condition + nodes yes + nodes no

def ofScoped : (term : core.Term) → targetScoped arity term → Term arity
  | .Literal value, _ => .lit value
  | .Parameter index, bound => .param ⟨index.val, bound⟩
  | .Choose condition yes no, bounds =>
      .branch (ofScoped condition bounds.1) (ofScoped yes bounds.2.1) (ofScoped no bounds.2.2)

/-- This relation binds extracted values, not their printed or elaborated counterparts. -/
inductive Encodes : core.Term → Term arity → Prop where
  | literal (value : Bool) : Encodes (.Literal value) (.lit value)
  | parameter (index : Usize) (bound : index.val < arity) :
      Encodes (.Parameter index) (.param ⟨index.val, bound⟩)
  | conditional {condition yes no : core.Term} {c y n : Term arity} :
      Encodes condition c → Encodes yes y → Encodes no n →
      Encodes (.Choose condition yes no) (.branch c y n)

def InputsAgree (numbered : Nat → Bool) (inputs : Env arity) : Prop :=
  ∀ slot : Fin arity, numbered slot.val = lookup slot inputs

def Env.ofInputs : (arity : Nat) → (Nat → Bool) → Env arity
  | 0, _ => ()
  | arity + 1, numbered => (numbered 0, ofInputs arity (fun index => numbered (index + 1)))

theorem lookup_ofInputs (slot : Fin arity) (numbered : Nat → Bool) :
    lookup slot (Env.ofInputs arity numbered) = numbered slot.val := by
  induction arity generalizing numbered with
  | zero => exact Fin.elim0 slot
  | succ arity ih =>
      refine Fin.cases ?_ (fun tail => ?_) slot
      · rfl
      · exact ih tail (fun index => numbered (index + 1))

theorem ofInputs_agree (arity : Nat) (numbered : Nat → Bool) :
    InputsAgree numbered (Env.ofInputs arity numbered) :=
  fun slot => (lookup_ofInputs slot numbered).symm

variable {term : core.Term} {indexed left right : Term arity}
  {numbered : Nat → Bool} {inputs : Env arity}

theorem ofScoped_encodes (term : core.Term) (inScope : targetScoped arity term) :
    Encodes term (ofScoped term inScope) := by
  induction term with
  | Literal value => exact .literal value
  | Parameter index => exact .parameter index inScope
  | Choose condition yes no ihc ihy ihn =>
      exact .conditional (ihc inScope.1) (ihy inScope.2.1) (ihn inScope.2.2)

theorem Encodes.inScope (encoding : Encodes term indexed) : targetScoped arity term := by
  induction encoding with
  | literal => trivial
  | parameter _ bound => exact bound
  | conditional _ _ _ ihc ihy ihn => exact ⟨ihc, ihy, ihn⟩

theorem Encodes.canonical (encoding : Encodes term indexed) :
    ofScoped term encoding.inScope = indexed := by
  induction encoding with
  | literal => rfl
  | parameter => rfl
  | conditional _ _ _ ihc ihy ihn =>
      simp only [ofScoped, ihc, ihy, ihn]

theorem Encodes.unique (first : Encodes term left) (second : Encodes term right) :
    left = right := first.canonical.symm.trans second.canonical

theorem encodes_iff_scoped (term : core.Term) :
    (∃ indexed : Term arity, Encodes term indexed) ↔ targetScoped arity term := by
  constructor
  · rintro ⟨_, encoding⟩
    exact encoding.inScope
  · intro inScope
    exact ⟨ofScoped term inScope, ofScoped_encodes term inScope⟩

theorem Encodes.nodes_eq (encoding : Encodes term indexed) : nodes indexed = targetNodes term := by
  induction encoding with
  | literal => rfl
  | parameter => rfl
  | conditional _ _ _ ihc ihy ihn => simp only [nodes, targetNodes, ihc, ihy, ihn]

theorem meaning_corresponds (encoding : Encodes term indexed)
    (agree : InputsAgree numbered inputs) : targetMeaning term numbered = eval indexed inputs := by
  induction encoding with
  | literal => rfl
  | parameter index bound => exact agree ⟨index.val, bound⟩
  | conditional _ _ _ ihc ihy ihn => simp only [targetMeaning, eval, ihc, ihy, ihn]

theorem ofScoped_meaning (term : core.Term) (inScope : targetScoped arity term)
    (numbered : Nat → Bool) :
    eval (ofScoped term inScope) (Env.ofInputs arity numbered) = targetMeaning term numbered :=
  (meaning_corresponds (ofScoped_encodes term inScope) (ofInputs_agree arity numbered)).symm

end Vav.Indexed

/-- info: 'Vav.Indexed.lookup_ofInputs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.lookup_ofInputs

/-- info: 'Vav.Indexed.ofInputs_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.ofInputs_agree

/-- info: 'Vav.Indexed.ofScoped_encodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.ofScoped_encodes

/-- info: 'Vav.Indexed.Encodes.inScope' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Encodes.inScope

/-- info: 'Vav.Indexed.Encodes.canonical' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Encodes.canonical

/-- info: 'Vav.Indexed.Encodes.unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Encodes.unique

/-- info: 'Vav.Indexed.encodes_iff_scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.encodes_iff_scoped

/-- info: 'Vav.Indexed.Encodes.nodes_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Encodes.nodes_eq

/-- info: 'Vav.Indexed.meaning_corresponds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.meaning_corresponds

/-- info: 'Vav.Indexed.ofScoped_meaning' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.ofScoped_meaning
