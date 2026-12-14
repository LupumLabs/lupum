import Minerva.Verification.VavTelescopeCharging
import Minerva.Integration.SuccessExecution

/-! A joint contract for two existing generated functions on changing outputs.
No joined Rust caller, source selection, owner contact or native frame is certified. -/

namespace Minerva.Verification.VavTelescopeComposeChargeContract

open Aeneas
open Aeneas.Std hiding lift
open Result vav_core Vav.TelescopeSubstitution
open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution
open Minerva.Verification.VavTelescopeCharging

abbrev Substitution := telescope.substitution.Substitution

/-- Endpoints retain complete accumulated maps; the label retains the chosen generator. -/
inductive Joint : Substitution → Substitution → Type where
  | compose {before after : Substitution} (generator : Substitution) : Joint before after

scoped instance jointQuiver : Quiver Substitution where
  Hom := Joint

def outputCost (output : Substitution) : Nat :=
  Model.prefixCost output.terms.val Model.literalCost output.terms.val.length

/-- Compose preflights and charge debits using the same original allowance. -/
def successful : Success (fun _ : Substitution => Usize) :=
  fun {before after} event allowance remaining =>
    match event with
    | .compose generator =>
      compose_telescope_substitution generator before allowance = ok (.Ok after) ∧
      quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance =
        ok (.Ok remaining)

abbrev Configuration := Vertex (fun _ : Substitution => Usize) successful

def configuration (substitution : Substitution) (allowance : Usize) : Configuration :=
  ⟨substitution, allowance⟩

/-- The same complete Spending outcome controls the actual composition preflight. -/
theorem composition_return_of_spending (generator before after : Substitution)
    (sameContext : generator.source = before.target)
    (source : after.source = before.source) (target : after.target = generator.target)
    (composed : Model.Composes generator.terms before.terms after.terms)
    (allowance : Usize) (checked : core.result.Result Usize telescope.substitution.ExpansionError)
    (spent : Model.Spending after.terms.val Model.literalCost allowance after.terms.val.length checked) :
    compose_telescope_substitution generator before allowance = ok (Model.finish after checked) := by
  obtain ⟨actual, run, actualSpent⟩ :=
    compose_terms_spec generator.terms before.terms after.terms allowance composed
  have one := (charge_literal_entries_iff (alloc.vec.Vec.deref after.terms) allowance actual).mpr actualSpent
  have two := (charge_literal_entries_iff (alloc.vec.Vec.deref after.terms) allowance checked).mpr spent
  have same : actual = checked := Result.ok.inj (one.symm.trans two)
  subst actual
  have retained : telescope.substitution.Substitution.mk before.source generator.target after.terms = after := by
    cases after
    simp_all
  cases checked <;>
    simp [compose_telescope_substitution, telescope.substitution.Substitution.compose,
      same_context_spec, sameContext, run, Model.finish, retained,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem successful_semantics (generator before after : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance remaining : Usize)
    (returned : successful (.compose generator : Joint before after) allowance remaining) :
    after.source = before.source ∧ after.target = generator.target ∧
      Model.Composes generator.terms before.terms after.terms ∧ Model.Admitted after ∧
      outputCost after ≤ allowance.val ∧ outputCost after + remaining.val = allowance.val := by
  obtain ⟨source, target, composed, admitted, fits⟩ :=
    composition_success generator before after generatorAdmitted beforeAdmitted sameContext allowance returned.1
  exact ⟨source, target, composed, admitted, fits,
    (charge_literal_entries_remaining (alloc.vec.Vec.deref after.terms) allowance remaining returned.2).1⟩

theorem successful_iff (generator before after : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance remaining : Usize) :
    successful (.compose generator : Joint before after) allowance remaining ↔
      after.source = before.source ∧ after.target = generator.target ∧
        Model.Composes generator.terms before.terms after.terms ∧
        outputCost after + remaining.val = allowance.val := by
  constructor
  · intro returned
    obtain ⟨source, target, composed, _, _, conserved⟩ :=
      successful_semantics generator before after generatorAdmitted beforeAdmitted sameContext allowance remaining returned
    exact ⟨source, target, composed, conserved⟩
  · rintro ⟨source, target, composed, conserved⟩
    have spent : Model.Spending after.terms.val Model.literalCost allowance after.terms.val.length (.Ok remaining) :=
      conserved
    exact ⟨composition_return_of_spending generator before after sameContext source target composed allowance (.Ok remaining) spent,
      (charge_literal_entries_iff (alloc.vec.Vec.deref after.terms) allowance (.Ok remaining)).mpr spent⟩

/-- Charging adds no success-domain restriction after an admitted actual composition. -/
theorem success_domain_iff (generator before after : Substitution)
    (generatorAdmitted : Model.Admitted generator) (beforeAdmitted : Model.Admitted before)
    (sameContext : generator.source = before.target) (allowance : Usize) :
    (∃ remaining, successful (.compose generator : Joint before after) allowance remaining) ↔
      compose_telescope_substitution generator before allowance = ok (.Ok after) := by
  constructor
  · rintro ⟨_, returned⟩
    exact returned.1
  · intro composed
    have fits := (composition_success generator before after generatorAdmitted beforeAdmitted sameContext allowance composed).2.2.2.2
    obtain ⟨remaining, charged⟩ :=
      (charge_literal_entries_success_iff (alloc.vec.Vec.deref after.terms) allowance).mpr fits
    exact ⟨remaining, composed, charged⟩

/-- Function returns determine both the complete changed output and its residual. -/
theorem output_residual_deterministic (generator before left right : Substitution)
    (allowance leftRemaining rightRemaining : Usize)
    (one : successful (.compose generator : Joint before left) allowance leftRemaining)
    (two : successful (.compose generator : Joint before right) allowance rightRemaining) :
    left = right ∧ leftRemaining = rightRemaining := by
  have same : left = right := core.result.Result.Ok.inj (Result.ok.inj (one.1.symm.trans two.1))
  subst right
  exact ⟨rfl, core.result.Result.Ok.inj (Result.ok.inj (one.2.symm.trans two.2))⟩

theorem successful_conservation (generator before after : Substitution) (allowance remaining : Usize)
    (returned : successful (.compose generator : Joint before after) allowance remaining) :
    outputCost after + remaining.val = allowance.val ∧
      remaining.val = allowance.val - outputCost after :=
  charge_literal_entries_remaining (alloc.vec.Vec.deref after.terms) allowance remaining returned.2

def allowanceObservation (value : Configuration) : ℤ := value.value.val

theorem successful_delta (generator before after : Substitution) (allowance remaining : Usize)
    (returned : successful (.compose generator : Joint before after) allowance remaining) :
    (remaining.val : ℤ) - (allowance.val : ℤ) = -(outputCost after : ℤ) := by
  have conservation := (successful_conservation generator before after allowance remaining returned).1
  omega

def jointEdge (generator before after : Substitution) (allowance remaining : Usize)
    (composed : compose_telescope_substitution generator before allowance = ok (.Ok after))
    (charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = ok (.Ok remaining)) :
    configuration before allowance ⟶ configuration after remaining :=
  ⟨.compose generator, composed, charged⟩

theorem jointEdge_differential (generator before after : Substitution) (allowance remaining : Usize)
    (composed : compose_telescope_substitution generator before allowance = ok (.Ok after))
    (charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = ok (.Ok remaining)) :
    differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation
      (configuration before allowance) (configuration after remaining)
      (jointEdge generator before after allowance remaining composed charged) = -(outputCost after : ℤ) := by
  rw [scalar_differential_apply]
  exact successful_delta generator before after allowance remaining ⟨composed, charged⟩

/-- Data construction consumes supplied actual outputs, not existential domain proofs. -/
def recordStep (generator before after : Substitution) (allowance remaining : Usize)
    (composed : compose_telescope_substitution generator before allowance = ok (.Ok after))
    (charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = ok (.Ok remaining)) :
    Execution (system (fun _ : Substitution => Usize) successful)
      (configuration before allowance) (configuration after remaining) :=
  .cons (middle := configuration after remaining) ⟨before, after, .compose generator⟩
    ⟨rfl, rfl, composed, charged⟩ (.nil (configuration after remaining))

theorem recordStep_lift (generator before after : Substitution) (allowance remaining : Usize)
    (composed : compose_telescope_substitution generator before allowance = ok (.Ok after))
    (charged : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) allowance = ok (.Ok remaining)) :
    lift (recordStep generator before after allowance remaining composed charged) =
      (jointEdge generator before after allowance remaining composed charged).toPath := rfl

/-- The second operation uses both the first actual changed output and its residual. -/
def recordTwo (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstCompose : compose_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondCompose : compose_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    Execution (system (fun _ : Substitution => Usize) successful)
      (configuration before allowance) (configuration after remaining) :=
  (recordStep firstGenerator before middle allowance intermediate firstCompose firstCharge).append
    (recordStep secondGenerator middle after intermediate remaining secondCompose secondCharge)

theorem recordTwo_contact (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstCompose : compose_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondCompose : compose_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    recordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
      firstCompose firstCharge secondCompose secondCharge =
      .cons (middle := configuration middle intermediate) ⟨before, middle, .compose firstGenerator⟩
        ⟨rfl, rfl, firstCompose, firstCharge⟩
        (.cons (middle := configuration after remaining) ⟨middle, after, .compose secondGenerator⟩
          ⟨rfl, rfl, secondCompose, secondCharge⟩ (.nil (configuration after remaining))) := rfl

theorem recordTwo_lift (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstCompose : compose_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondCompose : compose_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    lift (recordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
      firstCompose firstCharge secondCompose secondCharge) =
      (jointEdge firstGenerator before middle allowance intermediate firstCompose firstCharge).toPath.comp
        (jointEdge secondGenerator middle after intermediate remaining secondCompose secondCharge).toPath := rfl

theorem recordTwo_trace (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstCompose : compose_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondCompose : compose_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    occurrences (erasePath (lift (recordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
      firstCompose firstCharge secondCompose secondCharge))) =
      [⟨before, middle, .compose firstGenerator⟩, ⟨middle, after, .compose secondGenerator⟩] :=
  erase_lift_word (recordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
    firstCompose firstCharge secondCompose secondCharge)

theorem recordTwo_total_cost (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstCompose : compose_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondCompose : compose_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    outputCost middle + outputCost after + remaining.val = allowance.val := by
  have firstCost := (successful_conservation firstGenerator before middle allowance intermediate
    ⟨firstCompose, firstCharge⟩).1
  have secondCost := (successful_conservation secondGenerator middle after intermediate remaining
    ⟨secondCompose, secondCharge⟩).1
  change outputCost middle + intermediate.val = allowance.val at firstCost
  change outputCost after + remaining.val = intermediate.val at secondCost
  omega

theorem recordTwo_semantics (firstGenerator secondGenerator before middle after : Substitution)
    (firstAdmitted : Model.Admitted firstGenerator) (secondAdmitted : Model.Admitted secondGenerator)
    (beforeAdmitted : Model.Admitted before)
    (firstContext : firstGenerator.source = before.target)
    (secondContext : secondGenerator.source = firstGenerator.target)
    (allowance intermediate remaining : Usize)
    (firstCompose : compose_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondCompose : compose_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    Model.Admitted middle ∧ Model.Admitted after ∧
      middle.source = before.source ∧ middle.target = firstGenerator.target ∧
      after.source = before.source ∧ after.target = secondGenerator.target ∧
      Model.Composes firstGenerator.terms before.terms middle.terms ∧
      Model.Composes secondGenerator.terms middle.terms after.terms ∧
      outputCost middle + outputCost after + remaining.val = allowance.val := by
  obtain ⟨middleSource, middleTarget, firstComposes, middleAdmitted, _, _⟩ :=
    successful_semantics firstGenerator before middle firstAdmitted beforeAdmitted firstContext allowance intermediate
      ⟨firstCompose, firstCharge⟩
  obtain ⟨afterSource, afterTarget, secondComposes, afterAdmitted, _, _⟩ :=
    successful_semantics secondGenerator middle after secondAdmitted middleAdmitted
      (secondContext.trans middleTarget.symm) intermediate remaining ⟨secondCompose, secondCharge⟩
  exact ⟨middleAdmitted, afterAdmitted, middleSource, middleTarget,
    afterSource.trans middleSource, afterTarget, firstComposes, secondComposes,
    recordTwo_total_cost firstGenerator secondGenerator before middle after allowance intermediate remaining
      firstCompose firstCharge secondCompose secondCharge⟩

theorem recordTwo_observation (firstGenerator secondGenerator before middle after : Substitution)
    (allowance intermediate remaining : Usize)
    (firstCompose : compose_telescope_substitution firstGenerator before allowance = ok (.Ok middle))
    (firstCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref middle.terms) allowance = ok (.Ok intermediate))
    (secondCompose : compose_telescope_substitution secondGenerator middle intermediate = ok (.Ok after))
    (secondCharge : quiver_charging.charge_literal_entries (alloc.vec.Vec.deref after.terms) intermediate = ok (.Ok remaining)) :
    wordSum (scalarTransport (R := ℤ) (M := ℤ))
      (differential (scalarTransport (R := ℤ) (M := ℤ)) allowanceObservation)
      (lift (recordTwo firstGenerator secondGenerator before middle after allowance intermediate remaining
        firstCompose firstCharge secondCompose secondCharge)) = -((outputCost middle + outputCost after : Nat) : ℤ) := by
  rw [scalar_wordSum_telescope]
  have accounted := recordTwo_total_cost firstGenerator secondGenerator before middle after allowance intermediate remaining
    firstCompose firstCharge secondCompose secondCharge
  change (remaining.val : ℤ) - (allowance.val : ℤ) = _
  omega

theorem composition_refusal_no_success (generator before : Substitution) (allowance : Usize)
    (error : telescope.substitution.ExpansionError)
    (refused : compose_telescope_substitution generator before allowance = ok (.Err error)) :
    ∀ after remaining, ¬ successful (.compose generator : Joint before after) allowance remaining := by
  rintro after remaining returned
  have accepted := returned.1
  rw [refused] at accepted
  cases accepted

end Minerva.Verification.VavTelescopeComposeChargeContract

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Substitution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Substitution

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Joint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Joint

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Joint.compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Joint.compose

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.jointQuiver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.jointQuiver

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.outputCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.outputCost

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.successful

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.Configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.Configuration

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.configuration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.configuration

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.composition_return_of_spending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.composition_return_of_spending

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.successful_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.successful_semantics

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.successful_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.successful_iff

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.success_domain_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.success_domain_iff

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.output_residual_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.output_residual_deterministic

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.successful_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.successful_conservation

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.allowanceObservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.allowanceObservation

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.successful_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.successful_delta

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.jointEdge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.jointEdge

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.jointEdge_differential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.jointEdge_differential

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordStep

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordStep_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordStep_lift

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_contact

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_lift

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_trace

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_total_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_total_cost

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_semantics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_semantics

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.recordTwo_observation

/-- info: 'Minerva.Verification.VavTelescopeComposeChargeContract.composition_refusal_no_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavTelescopeComposeChargeContract.composition_refusal_no_success
