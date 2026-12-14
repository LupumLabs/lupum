import Vav.IndexedSubstitution
import Vav.Certified

/-! Finite assignment declarations retain a Boolean condition and two static lengths. -/

namespace Vav.SupportedAssignment

open Indexed Aeneas Aeneas.Std Result vav_core
open MinervaExtract.ResultModel

structure Code (parameters : Nat) where
  condition : Indexed.Term (parameters + 1)
  whenFalse : Nat
  whenTrue : Nat

def Code.eval {parameters : Nat} (code : Code parameters)
    (inputs : Env parameters) (witness : Bool) : Nat :=
  if Indexed.eval code.condition (witness, inputs) then code.whenTrue else code.whenFalse

def Code.reindex {source target : Nat} (code : Code source)
    (σ : Substitution source target) : Code target where
  condition := code.condition.substitute σ.lift
  whenFalse := code.whenFalse
  whenTrue := code.whenTrue

theorem Code.reindex_id {parameters : Nat} (code : Code parameters) :
    code.reindex Indexed.Term.param = code := by
  cases code
  simp only [Code.reindex, lift_id, substitute_id]

theorem Code.reindex_comp {source middle target : Nat} (code : Code source)
    (σ : Substitution source middle) (τ : Substitution middle target) :
    (code.reindex σ).reindex τ = code.reindex (fun slot => (σ slot).substitute τ) := by
  simp only [Code.reindex, substitute_comp, lift_comp]

theorem Code.eval_reindex {source target : Nat} (code : Code source)
    (σ : Substitution source target) (inputs : Env target) (witness : Bool) :
    (code.reindex σ).eval inputs witness = code.eval (σ.inputs inputs) witness := by
  simp only [Code.eval, Code.reindex, eval_substitute, inputs_lift]

/-- Slot zero is the witness; the remaining slots retain declaration order. -/
structure Checked (parameters : Nat) (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8) where
  lowering : CheckedLowering expression scope term arity bytes
  witness_arity : arity.val = parameters + 1
  whenFalse : Nat
  whenTrue : Nat

namespace Checked

variable {parameters : Nat} {expression : core.Expression} {scope : Fin 9}
  {term : core.Term} {arity : Usize} {bytes : Slice U8}

def code (checked : Checked parameters expression scope term arity bytes) : Code parameters where
  condition := cast (congrArg Indexed.Term checked.witness_arity) checked.lowering.indexed
  whenFalse := checked.whenFalse
  whenTrue := checked.whenTrue

theorem parameters_bound (checked : Checked parameters expression scope term arity bytes) :
    parameters < 8 := by
  have bound := scope.isLt
  have same := checked.lowering.arity_eq.symm.trans checked.witness_arity
  omega

/-- Only the checked arity equality changes the environment's type. -/
def inputs (checked : Checked parameters expression scope term arity bytes)
    (values : Env parameters) (witness : Bool) : Env arity.val :=
  cast (congrArg Env checked.witness_arity.symm) (witness, values)

private theorem eval_cast {source target : Nat} (same : source = target)
    (term : Indexed.Term source) (inputs : Env target) :
    Indexed.eval (cast (congrArg Indexed.Term same) term) inputs =
      Indexed.eval term (cast (congrArg Env same.symm) inputs) := by
  subst same
  rfl

theorem condition_source (checked : Checked parameters expression scope term arity bytes)
    (values : Env parameters) (witness : Bool) (numbered : Nat → Bool)
    (agree : InputsAgree numbered (checked.inputs values witness)) :
    Indexed.eval checked.code.condition (witness, values) = sourceMeaning expression numbered := by
  unfold code
  rw [eval_cast checked.witness_arity]
  exact checked.lowering.meaning numbered (checked.inputs values witness) agree

theorem condition_source_inputs (checked : Checked parameters expression scope term arity bytes)
    (values : Env parameters) (witness : Bool) :
    Indexed.eval checked.code.condition (witness, values) =
      sourceMeaning expression (checked.inputs values witness).numbered :=
  checked.condition_source values witness _ (Env.numbered_agree _)

theorem eval_source (checked : Checked parameters expression scope term arity bytes)
    (values : Env parameters) (witness : Bool) (numbered : Nat → Bool)
    (agree : InputsAgree numbered (checked.inputs values witness)) :
    checked.code.eval values witness =
      if sourceMeaning expression numbered then checked.whenTrue else checked.whenFalse :=
  congrArg (fun result => if result then checked.whenTrue else checked.whenFalse)
    (checked.condition_source values witness numbered agree)

theorem eval_source_inputs (checked : Checked parameters expression scope term arity bytes)
    (values : Env parameters) (witness : Bool) :
    checked.code.eval values witness =
      if sourceMeaning expression (checked.inputs values witness).numbered
      then checked.whenTrue else checked.whenFalse :=
  checked.eval_source values witness _ (Env.numbered_agree _)

end Checked

/-- Attach the declaration only to a successful result of the extracted calls. -/
def lower (parameters : Nat) (expression : core.Expression) (scope : Fin 9)
    (arity : Usize) (bytes : Slice U8) (inScope : sourceScoped scope.val expression)
    (witnessArity : arity.val = parameters + 1) (whenFalse whenTrue : Nat) :
    Dependent.Computation (Σ term, Checked parameters expression scope term arity bytes)
      check.EncodingError :=
  Dependent.chain (CheckedLowering.lower expression scope arity bytes inScope)
    (fun result => ok (.Ok ⟨result.1, ⟨result.2, witnessArity, whenFalse, whenTrue⟩⟩))

theorem lower_erases (parameters : Nat) (expression : core.Expression) (scope : Fin 9)
    (arity : Usize) (bytes : Slice U8) (inScope : sourceScoped scope.val expression)
    (witnessArity : arity.val = parameters + 1) (whenFalse whenTrue : Nat) :
    Dependent.chain (lower parameters expression scope arity bytes inScope
      witnessArity whenFalse whenTrue) (fun result => ok (.Ok ⟨result.1, result.2.lowering⟩)) =
      CheckedLowering.lower expression scope arity bytes inScope := by
  unfold lower
  rw [Dependent.chain_assoc]
  cases CheckedLowering.lower expression scope arity bytes inScope with
  | ok result => cases result <;> rfl
  | fail | div => rfl

theorem lower_return (parameters : Nat) (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression)
    (witnessArity : arity.val = parameters + 1) (whenFalse whenTrue : Nat)
    (lowered : core.lower expression = ok term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())) :
    lower parameters expression scope arity bytes inScope witnessArity whenFalse whenTrue =
      ok (.Ok ⟨term, ⟨CheckedLowering.ofResults expression scope term arity bytes inScope
        lowered accepted, witnessArity, whenFalse, whenTrue⟩⟩) := by
  unfold lower
  rw [CheckedLowering.lower_return expression scope term arity bytes inScope lowered accepted]
  rfl

end Vav.SupportedAssignment

/-- info: 'Vav.SupportedAssignment.Code' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code

/-- info: 'Vav.SupportedAssignment.Code.eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.eval

/-- info: 'Vav.SupportedAssignment.Code.reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.reindex

/-- info: 'Vav.SupportedAssignment.Code.reindex_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.reindex_id

/-- info: 'Vav.SupportedAssignment.Code.reindex_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.reindex_comp

/-- info: 'Vav.SupportedAssignment.Code.eval_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.eval_reindex

/-- info: 'Vav.SupportedAssignment.Checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked

/-- info: 'Vav.SupportedAssignment.Checked.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.code

/-- info: 'Vav.SupportedAssignment.Checked.parameters_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.parameters_bound

/-- info: 'Vav.SupportedAssignment.Checked.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.inputs

/-- info: 'Vav.SupportedAssignment.Checked.eval_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.eval_source

/-- info: 'Vav.SupportedAssignment.Checked.eval_source_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.eval_source_inputs

/-- info: 'Vav.SupportedAssignment.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.lower

/-- info: 'Vav.SupportedAssignment.lower_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.lower_erases

/-- info: 'Vav.SupportedAssignment.lower_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.lower_return

/-- info: 'Vav.SupportedAssignment.Checked.condition_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.condition_source

/-- info: 'Vav.SupportedAssignment.Checked.condition_source_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.condition_source_inputs
