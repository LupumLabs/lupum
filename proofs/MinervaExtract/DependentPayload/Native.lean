import DependentPayload.Admission
import DependentPayload.Evaluation
import MinervaOrder.FutureEvidenceCallablePayloadTransport

namespace DependentPayload

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence.Polynomial
open MinervaOrder.FutureEvidence.Polynomial.Coefficients

def clauseFormula (size : ℕ) : (atoms : List Std.Usize) → ValidAtoms size atoms → Formula size 0
  | [], _ => .const none
  | atom :: atoms, valid =>
    .inter (.const (some ⟨atom.val, valid atom (by simp)⟩))
      (clauseFormula size atoms (fun a ha => valid a (by simp [ha])))

def regionFormula (size : ℕ) : (clauses : List Clause) → ValidRegion size clauses → Formula size 0
  | [], _ => .empty
  | clause :: clauses, valid =>
    .union (clauseFormula size clause.atoms.val (valid clause (by simp)))
      (regionFormula size clauses (fun c hc => valid c (by simp [hc])))

theorem clauseFormula_eval (world : List Bool) (atoms : List Std.Usize)
    (valid : ValidAtoms world.length atoms) (input : Fin 0 → Bool) :
    (clauseFormula world.length atoms valid).eval (fun i => world[i.val]) input =
      clauseValue world atoms := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
    have hn := valid atom (by simp)
    simp only [clauseFormula, Formula.eval, Expr.truth, constantBits]
    rw [show Expr.truth (constantBits (fun i : Fin world.length => world[i.val])) input
        (clauseFormula world.length atoms _) = clauseValue world atoms from ih _]
    simp [clauseValue, hn]

theorem regionFormula_eval (world : List Bool) (clauses : List Clause)
    (valid : ValidRegion world.length clauses) (input : Fin 0 → Bool) :
    (regionFormula world.length clauses valid).eval (fun i => world[i.val]) input =
      regionValue world clauses := by
  induction clauses with
  | nil => rfl
  | cons clause clauses ih =>
    change ((clauseFormula world.length clause.atoms.val _).eval _ input ||
      (regionFormula world.length clauses _).eval _ input) = _
    rw [clauseFormula_eval, ih]
    rfl

def indexFormula {size : ℕ} {index : Index} {payload : Payload}
    (valid : ValidInputs size index payload) : CallablePair size 0 where
  lower := regionFormula size index.lower.clauses.val valid.lower
  upper := .union (regionFormula size index.lower.clauses.val valid.lower)
    (regionFormula size index.extension.clauses.val valid.extension)
  normalized fixed input := by
    let lower := (regionFormula size index.lower.clauses.val valid.lower).eval fixed input
    let extension := (regionFormula size index.extension.clauses.val valid.extension).eval fixed input
    change lower ≤ (lower || extension)
    cases lower <;> cases extension <;> decide

def nativeSeal : dependent_payload.Seal → PayloadRecord.Seal
  | .Empty => .empty
  | .Lower => .lower
  | .UpperInput => .upperInput

universe u

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}

def WorldAgrees (world : Slice Bool) (layout : Layout Atom world.val.length 0 root)
    (target : Finset Atom) : Prop :=
  ∀ i : Fin world.val.length, world.val[i.val] = decide (layout.names (.inl i) ∈ target)

theorem truth_region (world : Slice Bool) (layout : Layout Atom world.val.length 0 root)
    (scope : root ⟶ target) (agrees : WorldAgrees world layout target)
    (clauses : List Clause) (valid : ValidRegion world.val.length clauses) :
    PayloadRecord.truth layout scope (regionFormula world.val.length clauses valid) =
      regionValue world.val clauses := by
  unfold PayloadRecord.truth
  rw [← funext agrees]
  exact regionFormula_eval _ _ _ _

theorem choose_agrees (world : Slice Bool) (index : Index) (payload : Payload)
    (valid : ValidInputs world.val.length index payload)
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target) :
    PayloadRecord.choose layout scope (indexFormula valid)
      (regionFormula world.val.length payload.input.clauses.val valid.input) payload.bits.val =
      match chooseSeal payload.bits.val (regionValue world.val index.lower.clauses.val)
        (regionValue world.val index.extension.clauses.val)
        (regionValue world.val payload.input.clauses.val) with
      | .Ok tag => some (nativeSeal tag)
      | .Err _ => none := by
  have hl : PayloadRecord.truth layout scope (indexFormula valid).lower =
      regionValue world.val index.lower.clauses.val := truth_region _ _ _ agrees _ _
  have hu : PayloadRecord.truth layout scope (indexFormula valid).upper =
      (regionValue world.val index.lower.clauses.val ||
        regionValue world.val index.extension.clauses.val) := by
    change (PayloadRecord.truth layout scope (regionFormula _ _ valid.lower) ||
      PayloadRecord.truth layout scope (regionFormula _ _ valid.extension)) = _
    rw [truth_region _ _ _ agrees, truth_region _ _ _ agrees]
  rw [PayloadRecord.choose, hl, hu, truth_region _ _ _ agrees]
  cases regionValue world.val index.lower.clauses.val <;>
    cases regionValue world.val index.extension.clauses.val <;>
    cases regionValue world.val payload.input.clauses.val <;>
    cases payload.bits.val <;> rfl

theorem returned_contract {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest)) :
    ValidInputs world.val.length index payload ∧ remaining.val = rest.val + work index payload ∧
      ∃ tag, chooseSeal payload.bits.val (regionValue world.val index.lower.clauses.val)
        (regionValue world.val index.extension.clauses.val)
        (regionValue world.val payload.input.clauses.val) = .Ok tag ∧
        record = ⟨world, index, payload, tag⟩ := by
  obtain ⟨out, he, hm⟩ := pack world index payload remaining
  rw [returned] at he
  cases Result.ok.inj he
  exact pack_success hm.symm

def returnedInputs {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest)) :
    ValidInputs world.val.length index payload := (returned_contract returned).1

def returnedNames {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest)) :
    ValidInputs world.val.length record.index record.payload := by
  obtain ⟨valid, _, tag, _, rfl⟩ := returned_contract returned
  exact valid

def returnedRecord {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target) :
    PayloadRecord.Record layout scope (indexFormula (returnedInputs returned)) where
  input := regionFormula world.val.length payload.input.clauses.val (returnedInputs returned).input
  bits := payload.bits.val
  tag := nativeSeal record.tag
  checked := by
    obtain ⟨_, _, tag, chosen, eq⟩ := returned_contract returned
    rw [choose_agrees _ _ _ _ _ _ agrees, chosen, eq]

theorem returnedRecord_bits {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target) :
    (returnedRecord returned layout scope agrees).decode.bits = record.payload.bits.val := by
  obtain ⟨_, _, tag, _, eq⟩ := returned_contract returned
  change payload.bits.val = record.payload.bits.val
  rw [eq]

theorem returnedRecord_input {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target) :
    (returnedRecord returned layout scope agrees).decode.input =
      ((regionFormula world.val.length record.payload.input.clauses.val
        (returnedNames returned).input).native layout).restrict scope := by
  obtain ⟨_, _, tag, _, rfl⟩ := returned_contract returned
  rfl

theorem returnedRecord_index {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target) :
    ((indexFormula (returnedInputs returned)).native layout).restrict scope =
      ((indexFormula (returnedNames returned)).native layout).restrict scope := by
  obtain ⟨_, _, tag, _, rfl⟩ := returned_contract returned
  rfl

theorem returnedRecord_packed {world : Slice Bool} {index : Index} {payload : Payload}
    {remaining rest : Std.Usize} {record : dependent_payload.Record}
    (returned : dependent_payload.pack world index payload remaining = ok (.Ok record, rest))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target) :
    PayloadRecord.pack layout scope (indexFormula (returnedInputs returned))
      (regionFormula world.val.length payload.input.clauses.val (returnedInputs returned).input)
      payload.bits.val = some (returnedRecord returned layout scope agrees) :=
  PayloadRecord.pack_record (returnedRecord returned layout scope agrees)

theorem ready_returns (world : Slice Bool) (index : Index) (payload : Payload)
    (valid : ValidInputs world.val.length index payload) (remaining : Std.Usize)
    (enough : work index payload ≤ remaining.val)
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target)
    (ready : (PayloadRecord.pack layout scope (indexFormula valid)
      (regionFormula world.val.length payload.input.clauses.val valid.input) payload.bits.val).isSome = true) :
    ∃ record rest, dependent_payload.pack world index payload remaining = ok (.Ok record, rest) ∧
      rest.val = remaining.val - work index payload := by
  rw [PayloadRecord.pack_isSome, choose_agrees _ _ _ _ _ _ agrees] at ready
  generalize hc : chooseSeal payload.bits.val (regionValue world.val index.lower.clauses.val)
    (regionValue world.val index.extension.clauses.val)
    (regionValue world.val payload.input.clauses.val) = selected at ready
  cases selected with
  | Err e => simp at ready
  | Ok tag =>
    obtain ⟨⟨r, rest⟩, he, hm⟩ := pack world index payload remaining
    rw [pack_complete _ _ _ valid _ enough, finish, hc] at hm
    simp only [observe, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, hrest⟩
    exact ⟨_, rest, he, hrest⟩

theorem not_admitted_returns (world : Slice Bool) (index : Index) (payload : Payload)
    (valid : ValidInputs world.val.length index payload) (remaining : Std.Usize)
    (enough : work index payload ≤ remaining.val)
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target)
    (refused : (PayloadRecord.pack layout scope (indexFormula valid)
      (regionFormula world.val.length payload.input.clauses.val valid.input) payload.bits.val).isSome = false) :
    ∃ rest, dependent_payload.pack world index payload remaining = ok (.Err .NotAdmitted, rest) ∧
      rest.val = remaining.val - work index payload := by
  rw [PayloadRecord.pack_isSome, choose_agrees _ _ _ _ _ _ agrees] at refused
  have chosen : chooseSeal payload.bits.val (regionValue world.val index.lower.clauses.val)
      (regionValue world.val index.extension.clauses.val)
      (regionValue world.val payload.input.clauses.val) = .Err .NotAdmitted := by
    generalize hc : chooseSeal payload.bits.val (regionValue world.val index.lower.clauses.val)
      (regionValue world.val index.extension.clauses.val)
      (regionValue world.val payload.input.clauses.val) = selected at refused ⊢
    cases selected with
    | Ok tag => simp at refused
    | Err e => rw [chooseSeal_error hc]
  obtain ⟨⟨r, rest⟩, he, hm⟩ := pack world index payload remaining
  rw [pack_complete _ _ _ valid _ enough, finish, chosen] at hm
  simp only [observe, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, hrest⟩
  exact ⟨rest, he, hrest⟩

end DependentPayload

/-- info: 'DependentPayload.clauseFormula_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.clauseFormula_eval

/-- info: 'DependentPayload.regionFormula_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.regionFormula_eval

/-- info: 'DependentPayload.truth_region' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.truth_region

/-- info: 'DependentPayload.choose_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.choose_agrees

/-- info: 'DependentPayload.returned_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returned_contract

/-- info: 'DependentPayload.returnedRecord_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returnedRecord_bits

/-- info: 'DependentPayload.returnedRecord_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returnedRecord_input

/-- info: 'DependentPayload.returnedRecord_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returnedRecord_index

/-- info: 'DependentPayload.returnedRecord_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returnedRecord_packed

/-- info: 'DependentPayload.ready_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.ready_returns

/-- info: 'DependentPayload.not_admitted_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.not_admitted_returns

/-- info: 'DependentPayload.returnedRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returnedRecord

/-- info: 'DependentPayload.returnedInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returnedInputs

/-- info: 'DependentPayload.returnedNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.returnedNames
