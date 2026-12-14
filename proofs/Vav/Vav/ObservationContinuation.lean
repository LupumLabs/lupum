import Vav.ObservationDescriptor

/-! Pure vector entries are scoped over captures, labels, and the produced length's finite index. -/

namespace Vav.Observation

open Indexed

inductive Entry (arity : Nat) where
  | value : Indexed.Term arity → Entry arity
  | first : Entry arity
  | last : Entry arity
  | branch : Entry arity → Entry arity → Entry arity → Entry arity

def Entry.eval {arity length : Nat} (entry : Entry arity) (values : Env arity)
    (index : Fin length) : Bool :=
  match entry with
  | .value term => Indexed.eval term values
  | .first => index.val == 0
  | .last => index.val + 1 == length
  | .branch condition yes no =>
      if condition.eval values index then yes.eval values index else no.eval values index

def Entry.reindex {source target : Nat} (entry : Entry source)
    (σ : Substitution source target) : Entry target :=
  match entry with
  | .value term => .value (term.substitute σ)
  | .first => .first
  | .last => .last
  | .branch condition yes no =>
      .branch (condition.reindex σ) (yes.reindex σ) (no.reindex σ)

theorem Entry.eval_reindex {source target length : Nat} (entry : Entry source)
    (σ : Substitution source target) (values : Env target) (index : Fin length) :
    (entry.reindex σ).eval values index = entry.eval (σ.inputs values) index := by
  induction entry with
  | value term => exact eval_substitute σ term values
  | first | last => rfl
  | branch condition yes no ihc ihy ihn => simp only [reindex, eval, ihc, ihy, ihn]

theorem Entry.eval_cast {arity left right : Nat} (entry : Entry arity) (values : Env arity)
    (same : left = right) (index : Fin left) :
    entry.eval values (Fin.cast same index) = entry.eval values index := by
  cases same
  rfl

theorem Entry.reindex_id {arity : Nat} (entry : Entry arity) :
    entry.reindex Indexed.Term.param = entry := by
  induction entry with
  | value term => exact congrArg Entry.value (substitute_id term)
  | first | last => rfl
  | branch condition yes no ihc ihy ihn => simp only [reindex, ihc, ihy, ihn]

theorem Entry.reindex_comp {source middle target : Nat} (entry : Entry source)
    (σ : Substitution source middle) (τ : Substitution middle target) :
    (entry.reindex σ).reindex τ = entry.reindex (fun slot => (σ slot).substitute τ) := by
  induction entry with
  | value term => exact congrArg Entry.value (substitute_comp σ τ term)
  | first | last => rfl
  | branch condition yes no ihc ihy ihn => simp only [reindex, ihc, ihy, ihn]

/-- Observation binders determine the terminal entry context. The finite index is bound at evaluation. -/
def Continuation {arity : Nat} : Descriptor arity → Type
  | .pure _ => Entry arity
  | .observe _ rest => Continuation rest

def Continuation.eval {arity : Nat} (descriptor : Descriptor arity) (body : Continuation descriptor)
    (values : Env arity) (witness : Bool) : Fin (descriptor.eval values witness) → Bool :=
  match descriptor with
  | .pure _ => Entry.eval body values
  | .observe condition rest =>
      Continuation.eval rest body (Indexed.eval condition (witness, values), values) witness

def Continuation.reindex {source target : Nat} (descriptor : Descriptor source)
    (body : Continuation descriptor) (σ : Substitution source target) :
    Continuation (descriptor.reindex σ) :=
  match descriptor with
  | .pure _ => Entry.reindex body σ
  | .observe _ rest => Continuation.reindex rest body σ.lift

theorem Continuation.eval_congr {arity : Nat} (descriptor : Descriptor arity)
    (body : Continuation descriptor) (values : Env arity) {left right : Bool} (same : left = right)
    (i : Fin (descriptor.eval values left)) (j : Fin (descriptor.eval values right))
    (indices : i.val = j.val) : Continuation.eval descriptor body values left i =
      Continuation.eval descriptor body values right j := by
  cases same
  rw [Fin.ext indices]

private theorem eval_inputs {arity : Nat} (descriptor : Descriptor arity) (body : Continuation descriptor)
    {left right : Env arity} (same : left = right) (witness : Bool)
    (i : Fin (descriptor.eval left witness)) (j : Fin (descriptor.eval right witness))
    (indices : i.val = j.val) : Continuation.eval descriptor body left witness i =
      Continuation.eval descriptor body right witness j := by
  cases same
  exact Continuation.eval_congr descriptor body left rfl i j indices

theorem Continuation.eval_reindex {source target : Nat} (descriptor : Descriptor source)
    (body : Continuation descriptor) (σ : Substitution source target)
    (values : Env target) (witness : Bool) (index : Fin ((descriptor.reindex σ).eval values witness)) :
    Continuation.eval (descriptor.reindex σ) (Continuation.reindex descriptor body σ) values witness index =
      Continuation.eval descriptor body (σ.inputs values) witness
        (Fin.cast (descriptor.eval_reindex σ values witness) index) := by
  induction descriptor generalizing target with
  | pure length =>
      exact (Entry.eval_reindex body σ values index).trans (Entry.eval_cast body _ _ index).symm
  | observe condition rest ih =>
      change Continuation rest at body
      simp only [Descriptor.reindex, Continuation.reindex, Continuation.eval]
      erw [ih]
      have inputs : σ.lift.inputs (Indexed.eval (condition.substitute σ.lift) (witness, values), values) =
          (Indexed.eval condition (witness, σ.inputs values), σ.inputs values) := by
        rw [inputs_lift, eval_substitute, inputs_lift]
      exact eval_inputs rest body inputs witness _ _ rfl

theorem Continuation.reindex_id {arity : Nat} (descriptor : Descriptor arity)
    (body : Continuation descriptor) :
    HEq (Continuation.reindex descriptor body Indexed.Term.param) body := by
  induction descriptor with
  | pure length => exact heq_of_eq (Entry.reindex_id body)
  | observe condition rest ih =>
      change HEq (Continuation.reindex rest body (Substitution.lift Indexed.Term.param)) body
      rw [lift_id]
      exact ih body

theorem Continuation.reindex_comp {source middle target : Nat} (descriptor : Descriptor source)
    (body : Continuation descriptor) (σ : Substitution source middle) (τ : Substitution middle target) :
    HEq (Continuation.reindex (descriptor.reindex σ) (Continuation.reindex descriptor body σ) τ)
      (Continuation.reindex descriptor body (fun slot => (σ slot).substitute τ)) := by
  induction descriptor generalizing middle target with
  | pure length => exact heq_of_eq (Entry.reindex_comp body σ τ)
  | observe condition rest ih =>
      change HEq (Continuation.reindex (rest.reindex σ.lift) (Continuation.reindex rest body σ.lift) τ.lift)
        (Continuation.reindex rest body (Substitution.lift (fun slot => (σ slot).substitute τ)))
      erw [lift_comp]
      exact ih body σ.lift τ.lift

structure RecordCode (arity : Nat) where
  descriptor : Descriptor arity
  body : Continuation descriptor

@[ext]
theorem RecordCode.ext {arity : Nat} {left right : RecordCode arity}
    (descriptor : left.descriptor = right.descriptor) (body : HEq left.body right.body) : left = right := by
  cases left
  cases right
  cases descriptor
  cases body
  rfl

def RecordCode.reindex {source target : Nat} (code : RecordCode source)
    (σ : Substitution source target) : RecordCode target :=
  ⟨code.descriptor.reindex σ, Continuation.reindex code.descriptor code.body σ⟩

theorem RecordCode.reindex_id {arity : Nat} (code : RecordCode arity) :
    code.reindex Indexed.Term.param = code := by
  have descriptor := code.descriptor.reindex_id
  have body := Continuation.reindex_id code.descriptor code.body
  exact RecordCode.ext descriptor body

theorem RecordCode.reindex_comp {source middle target : Nat} (code : RecordCode source)
    (σ : Substitution source middle) (τ : Substitution middle target) :
    (code.reindex σ).reindex τ = code.reindex (fun slot => (σ slot).substitute τ) := by
  exact RecordCode.ext (code.descriptor.reindex_comp σ τ)
    (Continuation.reindex_comp code.descriptor code.body σ τ)

def RecordCode.eval {arity : Nat} (code : RecordCode arity) (values : Env arity) (witness : Bool) :
    Σ length : Nat, Fin length → Bool :=
  ⟨code.descriptor.eval values witness, Continuation.eval code.descriptor code.body values witness⟩

private theorem vector_ext {left right : Σ length : Nat, Fin length → Bool}
    (length : left.1 = right.1) (entries : ∀ index, left.2 index = right.2 (Fin.cast length index)) :
    left = right := by
  rcases left with ⟨left, leftEntries⟩
  rcases right with ⟨right, rightEntries⟩
  cases length
  exact congrArg (Sigma.mk left) (funext entries)

theorem RecordCode.eval_reindex {source target : Nat} (code : RecordCode source)
    (σ : Substitution source target) (values : Env target) (witness : Bool) :
    (code.reindex σ).eval values witness = code.eval (σ.inputs values) witness := by
  exact vector_ext (code.descriptor.eval_reindex σ values witness)
    (Continuation.eval_reindex code.descriptor code.body σ values witness)

end Vav.Observation

/-- info: 'Vav.Observation.Entry.eval_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Entry.eval_reindex

/-- info: 'Vav.Observation.Entry.eval_cast' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Entry.eval_cast

/-- info: 'Vav.Observation.Entry.reindex_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Entry.reindex_id

/-- info: 'Vav.Observation.Entry.reindex_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Entry.reindex_comp

/-- info: 'Vav.Observation.Continuation.eval_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Continuation.eval_congr

/-- info: 'Vav.Observation.Continuation.eval_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Continuation.eval_reindex

/-- info: 'Vav.Observation.Continuation.reindex_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Continuation.reindex_id

/-- info: 'Vav.Observation.Continuation.reindex_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Continuation.reindex_comp

/-- info: 'Vav.Observation.RecordCode.ext' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.ext

/-- info: 'Vav.Observation.RecordCode.reindex_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.reindex_id

/-- info: 'Vav.Observation.RecordCode.reindex_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.reindex_comp

/-- info: 'Vav.Observation.RecordCode.eval_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.eval_reindex

/-- info: 'Vav.Observation.Continuation' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Observation.Continuation

/-- info: 'Vav.Observation.RecordCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode
