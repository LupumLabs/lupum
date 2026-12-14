import MinervaOrder.FutureEvidenceCallablePayload

/-!
# Completed finite payload records

The naming layout stays rooted at its original world. Current truth is checked
at the actual future endpoint; a canonical seal records the successful branch.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord

open CategoryTheory Seeds NativeCallable

universe u

variable {Atom : Type u} [DecidableEq Atom] {static fresh : Nat}
  {root target endpoint : Finset Atom}

inductive Seal where
  | empty
  | lower
  | upperInput
  deriving DecidableEq

def truth (layout : Layout Atom static fresh root) (_scope : root ⟶ target)
    (formula : Formula static fresh) : Bool :=
  formula.eval (fun i => decide (layout.names (.inl i) ∈ target))
    (fun i => decide (layout.names (.inr i) ∈ target))

def choose (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (index : CallablePair static fresh) (input : Formula static fresh) (bits : List Bool) :
    Option Seal :=
  if bits.isEmpty then some .empty
  else if truth layout scope index.lower then some .lower
  else if truth layout scope index.upper && truth layout scope input then some .upperInput
  else none

theorem choose_isSome (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (index : CallablePair static fresh) (input : Formula static fresh) (bits : List Bool) :
    (choose layout scope index input bits).isSome = true ↔
      bits = [] ∨ truth layout scope index.lower = true ∨
        truth layout scope index.upper = true ∧ truth layout scope input = true := by
  cases bits <;>
    cases lower : truth layout scope index.lower <;>
    cases upper : truth layout scope index.upper <;>
    cases input : truth layout scope input <;>
    simp [choose, lower, upper, input]

structure Record (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (index : CallablePair static fresh) where
  input : Formula static fresh
  bits : List Bool
  tag : Seal
  checked : choose layout scope index input bits = some tag

namespace Record

variable {layout : Layout Atom static fresh root} {scope : root ⟶ target}
  {index : CallablePair static fresh}

@[ext]
theorem ext {p q : Record layout scope index} (input : p.input = q.input)
    (bits : p.bits = q.bits) : p = q := by
  cases p with
  | mk pi pb ps pc =>
    cases q with
    | mk qi qb qs qc =>
      dsimp at input bits
      subst qi
      subst qb
      have seals : ps = qs := Option.some.inj (pc.symm.trans qc)
      subst qs
      rfl

end Record

def pack (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (index : CallablePair static fresh) (input : Formula static fresh) (bits : List Bool) :
    Option (Record layout scope index) :=
  match selected : choose layout scope index input bits with
  | none => none
  | some tag => some ⟨input, bits, tag, selected⟩

theorem pack_isSome (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (index : CallablePair static fresh) (input : Formula static fresh) (bits : List Bool) :
    (pack layout scope index input bits).isSome = (choose layout scope index input bits).isSome := by
  unfold pack
  split <;> rename_i selected <;> exact (congrArg Option.isSome selected).symm

theorem pack_input {layout : Layout Atom static fresh root} {scope : root ⟶ target}
    {index : CallablePair static fresh} {input : Formula static fresh} {bits : List Bool}
    {record : Record layout scope index} (returned : pack layout scope index input bits = some record) :
    record.input = input := by
  unfold pack at returned
  split at returned
  · contradiction
  · cases Option.some.inj returned
    rfl

theorem pack_bits {layout : Layout Atom static fresh root} {scope : root ⟶ target}
    {index : CallablePair static fresh} {input : Formula static fresh} {bits : List Bool}
    {record : Record layout scope index} (returned : pack layout scope index input bits = some record) :
    record.bits = bits := by
  unfold pack at returned
  split at returned
  · contradiction
  · cases Option.some.inj returned
    rfl

theorem pack_record {layout : Layout Atom static fresh root} {scope : root ⟶ target}
    {index : CallablePair static fresh} (record : Record layout scope index) :
    pack layout scope index record.input record.bits = some record := by
  unfold pack
  split
  · rename_i impossible
    rw [record.checked] at impossible
    contradiction
  · congr 1
    exact Record.ext rfl rfl

theorem current_region (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (formula : Formula static fresh) :
    PUnit.unit ∈ ((formula.native layout).restrict scope).app (𝟙 target) ↔
      truth layout scope formula = true := by
  change PUnit.unit ∈ (formula.native layout).app (scope ≫ 𝟙 target) ↔ _
  rw [Category.comp_id, show scope = homOfLE (leOfHom scope) from Subsingleton.elim _ _]
  exact Formula.mem_native _ _ _

theorem current_output (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (index : CallablePair static fresh) (input : Formula static fresh) :
    PUnit.unit ∈ (NativeCallable.apply ((index.native layout).restrict scope)
      ((input.native layout).restrict scope)).app (𝟙 target) ↔
      truth layout scope index.lower = true ∨
        truth layout scope index.upper = true ∧ truth layout scope input = true := by
  rw [NativeCallable.mem_apply]
  change (PUnit.unit ∈ ((index.lower.native layout).restrict scope).app (𝟙 target) ∨
    PUnit.unit ∈ ((index.upper.native layout).restrict scope).app (𝟙 target) ∧
      PUnit.unit ∈ ((input.native layout).restrict scope).app (𝟙 target)) ↔ _
  rw [current_region, current_region, current_region]

theorem pack_admitted (layout : Layout Atom static fresh root) (scope : root ⟶ target)
    (index : CallablePair static fresh) (input : Formula static fresh) (bits : List Bool) :
    (pack layout scope index input bits).isSome = true ↔
      bits = [] ∨ PUnit.unit ∈ (NativeCallable.apply ((index.native layout).restrict scope)
        ((input.native layout).restrict scope)).app (𝟙 target) := by
  rw [pack_isSome, choose_isSome, current_output]

noncomputable def Record.decode {layout : Layout Atom static fresh root} {scope : root ⟶ target}
    {index : CallablePair static fresh} (record : Record layout scope index) :
    Payload ((index.native layout).restrict scope) where
  input := (record.input.native layout).restrict scope
  bits := record.bits
  admitted := (pack_admitted layout scope index record.input record.bits).mp (by
    rw [pack_record]
    rfl)

theorem decode_input {layout : Layout Atom static fresh root} {scope : root ⟶ target}
    {index : CallablePair static fresh} (record : Record layout scope index) :
    record.decode.input = (record.input.native layout).restrict scope := rfl

theorem decode_bits {layout : Layout Atom static fresh root} {scope : root ⟶ target}
    {index : CallablePair static fresh} (record : Record layout scope index) :
    record.decode.bits = record.bits := rfl

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Seal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Seal

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.truth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.truth

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.choose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.choose

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.choose_isSome' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.choose_isSome

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.ext

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_isSome

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_record' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_record

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.current_region' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.current_region

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.current_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.current_output

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.pack_admitted

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.decode

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.decode_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.decode_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.decode_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.decode_bits
