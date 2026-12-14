import Minerva.Verification.ReceiptIndexedResumeExamples
import Minerva.Verification.VavTelescopeCommittedPrefixExamples
import Minerva.Verification.VavTelescopeSymbolicCost

/-! Generate the ordered copy demands from the Vav telescope syntax and its reached slots. -/

namespace Minerva.Verification.VavTelescopeSymbolicCostNative

open Aeneas Aeneas.Std Result vav_core Vav.TelescopeSubstitution
open Minerva.Verification.VavTelescopeComposeChargeContract (Substitution)
open Minerva.Verification.VavTelescopeCharging (charge_literal_entries_iff)
open Minerva.Verification.VavTelescopeIteration (advance_return)
open Minerva.Verification.VavTelescopeOwnedComposition (owned_return)
open Minerva.Verification.VavTelescopeCommittedPrefix
open Minerva.Verification.VavTelescopeCommittedPrefixExamples
open scoped Minerva.Verification.VavTelescopeComposeChargeContract

/-- A literal supplies its demand directly. A parameter reads the reached slot. -/
inductive FieldDemand where
  | constant (entries : Usize)
  | slot (index : Usize)

def FieldDemand.evaluate (slotCharges : List Usize) : FieldDemand → Option Usize
  | .constant entries => some entries
  | .slot index => slotCharges[index.val]?

def deriveDemand : telescope.substitution.Term → FieldDemand
  | .Parameter index => .slot index
  | .Literal value => .constant (Model.valueCost value)

/-- A lookup reads the reached term's charge. A surviving parameter and scalar
literal cost zero, and a vector literal costs its actual number of entries. -/
def reachedCharge (before : List telescope.substitution.Term)
    (term : telescope.substitution.Term) : Option Usize :=
  (Model.replace before term).map Model.literalCost

/-- Evaluating the recipe needs only the charges of the reached slots. -/
theorem evaluate_deriveDemand (before : List telescope.substitution.Term)
    (term : telescope.substitution.Term) :
    (deriveDemand term).evaluate (before.map Model.literalCost) = reachedCharge before term := by
  cases term <;> simp [deriveDemand, FieldDemand.evaluate, reachedCharge, Model.replace, Model.literalCost]

private theorem replace_at {generator before candidate : Substitution}
    (composed : Model.Composes generator.terms before.terms candidate.terms)
    (index : Nat) (inside : index < generator.terms.val.length) :
    Model.replace before.terms.val generator.terms.val[index] =
      some (candidate.terms.val[index]'(by have := composed.count; omega)) := by
  have sizeBound := alloc.vec.Vec.len_ineq generator.terms
  let field := Usize.ofNatCore index (by scalar_tac)
  have value : field.val = index := Usize.ofNatCore_val_eq _
  simpa only [value] using composed.field field (by rw [value]; exact inside)

private theorem reached {generator before candidate : Substitution}
    (composed : Model.Composes generator.terms before.terms candidate.terms)
    (term : telescope.substitution.Term) (member : term ∈ generator.terms.val) :
    ((deriveDemand term).evaluate (before.terms.val.map Model.literalCost)).isSome := by
  obtain ⟨index, inside, rfl⟩ := List.mem_iff_getElem.mp member
  simp [evaluate_deriveDemand, reachedCharge, replace_at composed index inside]

/-- Traverse the actual generator terms in field order, including repeated lookups. -/
def orderedCharges (generator before candidate : Substitution)
    (composed : Model.Composes generator.terms before.terms candidate.terms) : List Nat :=
  let slotCharges := before.terms.val.map Model.literalCost
  generator.terms.val.pmap (P := fun term => ((deriveDemand term).evaluate slotCharges).isSome)
    (fun term inside => (((deriveDemand term).evaluate slotCharges).get inside).val)
    (reached composed)

theorem orderedCharges_eq (generator before candidate : Substitution)
    (composed : Model.Composes generator.terms before.terms candidate.terms) :
    orderedCharges generator before candidate composed =
      candidate.terms.val.map (fun term => (Model.literalCost term).val) := by
  apply List.ext_getElem
  · simp [orderedCharges, composed.count]
  · intro field leftBound rightBound
    have inside : field < generator.terms.val.length := by simpa [orderedCharges] using leftBound
    simp only [orderedCharges, List.getElem_pmap, List.getElem_map]
    exact congrArg UScalar.val (Option.get_of_eq_some _ (by
      simp [evaluate_deriveDemand, reachedCharge, replace_at composed field inside]))

/-- The demand at each symbolic field is exactly what generated preflight reads. -/
theorem replaced_cost_at (generator before candidate : Substitution)
    (composed : Model.Composes generator.terms before.terms candidate.terms)
    (index : Usize) (inside : index.val < generator.terms.val.length) :
    ∃ cost : Usize, telescope.substitution.replaced_cost generator.terms.val[index.val]
        (alloc.vec.Vec.deref before.terms) = ok cost ∧
      (orderedCharges generator before candidate composed)[index.val]? = some cost.val := by
  have candidateBound : index.val < candidate.terms.val.length := composed.count ▸ inside
  refine ⟨Model.literalCost candidate.terms.val[index.val], replaced_cost_spec _ _ _
    (composed.field index inside), ?_⟩
  rw [orderedCharges_eq, List.getElem?_map, List.getElem?_eq_getElem candidateBound]
  rfl

/-- A checked return realizes the complete symbolic outcome with machine-sized witnesses. -/
def MatchesOutcome (actual : Result (core.result.Result Cut Refusal)) :
    VavTelescopeSymbolicCost.Outcome Operation Substitution → Prop
  | .complete current remaining =>
    Model.Admitted current ∧ ∃ balance : Usize,
      balance.val = remaining ∧ actual = ok (.Ok ⟨current, balance⟩)
  | .refused occurrence field demand forecast retained entry =>
    Model.Admitted retained ∧ ∃ balance nativeField nativeDemand nativeForecast : Usize,
      balance.val = entry ∧ nativeField.val = field ∧ nativeDemand.val = demand ∧
        nativeForecast.val = forecast ∧ actual = ok (.Err ⟨⟨retained, balance⟩, occurrence,
          .Composition occurrence.position occurrence.arrow (.Entries nativeField nativeDemand nativeForecast)⟩)

private def stepOutcome (operation : Operation) (before : Cut) (candidate : Substitution) :
    VavTelescopeSymbolicCost.FieldResult → VavTelescopeSymbolicCost.Outcome Operation Substitution
  | .paid remaining => .complete candidate remaining
  | .refused field demand forecast => .refused operation field demand forecast before.obj before.value.val

private theorem step_scan (operation : Operation) (before : Cut) (candidate : Substitution)
    (generatorTyped : Model.Admitted operation.generator) (beforeTyped : Model.Admitted before.obj)
    (matching : operation.generator.source = before.obj.target)
    (source : candidate.source = before.obj.source) (target : candidate.target = operation.generator.target)
    (composed : Model.Composes operation.generator.terms before.obj.terms candidate.terms) :
    MatchesOutcome (step operation before) (stepOutcome operation before candidate
      (VavTelescopeSymbolicCost.scanFields
        (orderedCharges operation.generator before.obj candidate composed) 0 before.value.val)) := by
  obtain ⟨terms, checked, returned, built, typed, spending⟩ :=
    composition_spec operation.generator before.obj generatorTyped beforeTyped matching before.value
  let builtMap : Substitution := ⟨before.obj.source, operation.generator.target, terms⟩
  have termsMatch : terms = candidate.terms := Subtype.ext (by
    apply List.ext_getElem (built.count.trans composed.count.symm)
    intro field leftBound _
    have inside : field < operation.generator.terms.val.length := built.count ▸ leftBound
    exact Option.some.inj ((replace_at (candidate := builtMap) built field inside).symm.trans
      (replace_at composed field inside)))
  have mapMatches : (⟨before.obj.source, operation.generator.target, terms⟩ : Substitution) = candidate := by
    cases candidate
    simp_all
  rw [mapMatches] at typed returned
  rw [termsMatch] at spending
  rw [orderedCharges_eq]
  cases checked with
  | Ok remaining =>
    have conserved : (candidate.terms.val.map (fun term => (Model.literalCost term).val)).sum + remaining.val =
        before.value.val := by
      change Model.prefixCost candidate.terms.val Model.literalCost candidate.terms.val.length +
        remaining.val = before.value.val at spending
      unfold Model.prefixCost at spending
      rwa [List.take_of_length_le (by simp)] at spending
    rw [(VavTelescopeSymbolicCost.scanFields_paid_iff _ 0 _ _).mpr conserved]
    have charged := (charge_literal_entries_iff (alloc.vec.Vec.deref candidate.terms) before.value
      (.Ok remaining)).mpr spending
    exact ⟨typed, remaining, rfl, by simp [step, advance_return, owned_return, returned, Model.finish, charged]⟩
  | Err cause =>
    cases cause with
    | Context => exact False.elim spending
    | Entries field demand forecast =>
      obtain ⟨inside, _, conserved, actual, denied⟩ := spending
      rw [(VavTelescopeSymbolicCost.scanFields_refused_iff _ _ _ _ _).mpr
        ⟨by simpa using inside, conserved, by simp [actual], denied⟩]
      exact ⟨beforeTyped, before.value, field, demand, forecast, rfl, rfl, rfl, rfl,
        by simp [step, advance_return, owned_return, returned, Model.finish]⟩

private def symbolicOperation (operation : Operation) (before candidate : Substitution)
    (composed : Model.Composes operation.generator.terms before.terms candidate.terms) :
    VavTelescopeSymbolicCost.Operation Operation Substitution :=
  ⟨operation, candidate, orderedCharges operation.generator before candidate composed⟩

/-- The singleton forecast realizes exactly the generated operation at its entry balance. -/
theorem single_operation_predicts (operation : Operation) (before : Cut) (candidate : Substitution)
    (generatorTyped : Model.Admitted operation.generator) (beforeTyped : Model.Admitted before.obj)
    (matching : operation.generator.source = before.obj.target)
    (source : candidate.source = before.obj.source) (target : candidate.target = operation.generator.target)
    (composed : Model.Composes operation.generator.terms before.obj.terms candidate.terms) :
    MatchesOutcome (step operation before)
      (VavTelescopeSymbolicCost.predict
        [⟨operation, candidate, orderedCharges operation.generator before.obj candidate composed⟩]
        before.obj before.value.val).outcome := by
  rw [VavTelescopeSymbolicCost.predict_eq_scan]
  have contact := step_scan operation before candidate generatorTyped beforeTyped matching source target composed
  cases checked : VavTelescopeSymbolicCost.scanFields
      (orderedCharges operation.generator before.obj candidate composed) 0 before.value.val <;>
    simpa [VavTelescopeSymbolicCost.scan, VavTelescopeSymbolicCost.Observation.prepend, stepOutcome,
      checked] using contact

/-- The first operation introduces the length and vector. The second reads the vector twice. -/
def introductionDuplication (left right : Bool) : List (VavTelescopeSymbolicCost.Operation Operation Substitution) :=
  [symbolicOperation (introduce left right) initial (introduced left right) (introduce_composes left right),
    symbolicOperation duplicateOp (introduced left right) (completed left right) (duplicate_composes left right)]

theorem introductionDuplication_charges (left right : Bool) :
    (introductionDuplication left right).map (·.charges) = [[0, 2], [0, 2, 2]] := rfl

/-- For every representable cap the classifier predicts the actual two-operation return. -/
theorem introduction_duplication_predicts (left right : Bool) (cap : Usize) :
    MatchesOutcome (runTwo (introduce left right) duplicateOp ⟨initial, cap⟩)
      (VavTelescopeSymbolicCost.predict (introductionDuplication left right) initial cap.val).outcome := by
  rw [VavTelescopeSymbolicCost.predict_eq_scan]
  let first := symbolicOperation (introduce left right) initial (introduced left right) (introduce_composes left right)
  let second := symbolicOperation duplicateOp (introduced left right) (completed left right) (duplicate_composes left right)
  change MatchesOutcome (runTwo first.label second.label ⟨initial, cap⟩)
    (VavTelescopeSymbolicCost.scan [first, second] initial cap.val).outcome
  have firstContact : MatchesOutcome (step first.label ⟨initial, cap⟩)
      (stepOutcome first.label ⟨initial, cap⟩ first.candidate
        (VavTelescopeSymbolicCost.scanFields first.charges 0 cap.val)) :=
    step_scan first.label ⟨initial, cap⟩ first.candidate (introduced_admitted left right) initial_admitted
      rfl rfl rfl (introduce_composes left right)
  cases firstScan : VavTelescopeSymbolicCost.scanFields first.charges 0 cap.val with
  | paid entry =>
    rw [firstScan] at firstContact
    obtain ⟨firstTyped, balance, balanceValue, firstStep⟩ := firstContact
    have secondContact : MatchesOutcome (step second.label ⟨first.candidate, balance⟩)
        (stepOutcome second.label ⟨first.candidate, balance⟩ second.candidate
          (VavTelescopeSymbolicCost.scanFields second.charges 0 entry)) := by
      rw [← balanceValue]
      exact step_scan second.label ⟨first.candidate, balance⟩ second.candidate duplicate_admitted firstTyped
        (duplicate_matches left right) rfl rfl (duplicate_composes left right)
    cases secondScan : VavTelescopeSymbolicCost.scanFields second.charges 0 entry with
    | paid remaining =>
      rw [secondScan] at secondContact
      obtain ⟨secondTyped, residual, residualValue, secondStep⟩ := secondContact
      simp only [VavTelescopeSymbolicCost.scan, firstScan, secondScan]
      exact ⟨secondTyped, residual, residualValue, by simpa [runTwo, firstStep] using secondStep⟩
    | refused field demand forecast =>
      rw [secondScan] at secondContact
      obtain ⟨secondTyped, retained, nativeField, nativeDemand, nativeForecast, retainedValue,
        fieldValue, demandValue, forecastValue, secondStep⟩ := secondContact
      simp only [VavTelescopeSymbolicCost.scan, firstScan, secondScan]
      exact ⟨secondTyped, retained, nativeField, nativeDemand, nativeForecast, retainedValue.trans balanceValue,
        fieldValue, demandValue, forecastValue, by simpa [runTwo, firstStep] using secondStep⟩
  | refused field demand forecast =>
    rw [firstScan] at firstContact
    obtain ⟨firstTyped, retained, nativeField, nativeDemand, nativeForecast, retainedValue,
      fieldValue, demandValue, forecastValue, firstStep⟩ := firstContact
    simp only [VavTelescopeSymbolicCost.scan, firstScan]
    exact ⟨firstTyped, retained, nativeField, nativeDemand, nativeForecast, retainedValue,
      fieldValue, demandValue, forecastValue, by simp [runTwo, firstStep]⟩

section Receipt

open vave.continuation.sequence
open Minerva.Verification.Vave.ReceiptIndexedBind (Observes)
open Minerva.Verification.Vave.ReceiptIndexedBind.Examples (Replay entries native_field_pause_resume)
open Minerva.Verification.ReceiptIndexedResume.Examples (copyRecipe)

/-- The actual issued receipt furnishes the ordered fields for the two Vav operations. -/
theorem issued_receipt_copy_predicts (bit useLast : Bool) (cap : Usize) :
    ∃ (r : Replay false bit useLast) (fields : List Bool),
      Journal.receipt r.paused.journal 0#usize = ok (some r.first) ∧
      Residual.record_for_tail r.paused 0#usize = ok (some r.value) ∧
      Observes r.value r.first fields ∧ fields.length = 2 ∧
      let recipe := copyRecipe fields
      let route := introductionDuplication (fields[0]?.getD false) (fields[1]?.getD false)
      MatchesOutcome (runTwo recipe.introduce recipe.duplicate ⟨initial, cap⟩)
        (VavTelescopeSymbolicCost.predict route initial cap.val).outcome := by
  obtain ⟨r⟩ := native_field_pause_resume false bit useLast
  refine ⟨r, entries false bit, r.initiallyRecorded, r.read, r.observes, rfl, ?_⟩
  exact introduction_duplication_predicts bit (!bit) cap

end Receipt

end Minerva.Verification.VavTelescopeSymbolicCostNative

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.FieldDemand' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.FieldDemand

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.FieldDemand.evaluate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.FieldDemand.evaluate

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.deriveDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.deriveDemand

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.reachedCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.reachedCharge

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.evaluate_deriveDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.evaluate_deriveDemand

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.orderedCharges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.orderedCharges

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.orderedCharges_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.orderedCharges_eq

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.replaced_cost_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.replaced_cost_at

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.MatchesOutcome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.MatchesOutcome

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.single_operation_predicts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.single_operation_predicts

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.introductionDuplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.introductionDuplication

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.introductionDuplication_charges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.introductionDuplication_charges

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.introduction_duplication_predicts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.introduction_duplication_predicts

/-- info: 'Minerva.Verification.VavTelescopeSymbolicCostNative.issued_receipt_copy_predicts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeSymbolicCostNative.issued_receipt_copy_predicts
