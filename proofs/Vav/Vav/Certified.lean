import Vav.Contract
import ResultModel.Dependent

namespace Vav.CheckedLowering

open Aeneas Aeneas.Std Result vav_core
open MinervaExtract.ResultModel

/-- Certification retains the exact checker result; only successful unit gains data. -/
def validate (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression) (lowered : core.lower expression = ok term) :
    Dependent.Computation (CheckedLowering expression scope term arity bytes) check.EncodingError :=
  Dependent.chain
    (Dependent.certifyType (fun _ : Unit => CheckedLowering expression scope term arity bytes)
      (check.validate term
        (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes)
      (fun result accepted => by
        cases result
        exact ofResults expression scope term arity bytes inScope lowered accepted))
    (fun result => ok (.Ok result.2))

theorem validate_erases (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression) (lowered : core.lower expression = ok term) :
    Dependent.chain (validate expression scope term arity bytes inScope lowered)
      (fun _ => ok (.Ok ())) = check.validate term
        (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes := by
  unfold validate
  rw [Dependent.chain_assoc]
  exact Dependent.certifyType_erases _ _ _

theorem validate_return (expression : core.Expression) (scope : Fin 9)
    (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression) (lowered : core.lower expression = ok term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())) :
    validate expression scope term arity bytes inScope lowered =
      ok (.Ok (ofResults expression scope term arity bytes inScope lowered accepted)) := by
  unfold validate
  rw [Dependent.certifyType_of_return _ _ _ _ accepted]
  rfl

/-- The dependent pair retains the target returned by the actual lowerer. -/
def lower (expression : core.Expression) (scope : Fin 9) (arity : Usize) (bytes : Slice U8)
    (inScope : sourceScoped scope.val expression) :
    Dependent.Computation (Σ term, CheckedLowering expression scope term arity bytes)
      check.EncodingError :=
  match lowered : core.lower expression with
  | .ok term => Dependent.chain (validate expression scope term arity bytes inScope lowered)
      (fun checked => ok (.Ok ⟨term, checked⟩))
  | .fail error => fail error
  | .div => div

theorem lower_erases (expression : core.Expression) (scope : Fin 9) (arity : Usize)
    (bytes : Slice U8) (inScope : sourceScoped scope.val expression) :
    Dependent.chain (lower expression scope arity bytes inScope)
      (fun returned => ok (.Ok returned.1)) = (do
        let term ← core.lower expression
        Dependent.chain (check.validate term
          (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes)
          (fun _ => ok (.Ok term))) := by
  unfold lower
  split
  next term lowered =>
    simp only [lowered, bind_tc_ok]
    rw [Dependent.chain_assoc]
    have erased := validate_erases expression scope term arity bytes inScope lowered
    have mapped := congrArg (fun result => Dependent.chain result (fun _ => ok (.Ok term))) erased
    rw [Dependent.chain_assoc] at mapped
    simpa only [Dependent.chain] using mapped
  next error failed => simp [failed, Dependent.chain]
  next diverged => simp [diverged, Dependent.chain]

theorem lower_return (expression : core.Expression) (scope : Fin 9) (term : core.Term)
    (arity : Usize) (bytes : Slice U8) (inScope : sourceScoped scope.val expression)
    (lowered : core.lower expression = ok term)
    (accepted : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Ok ())) :
    lower expression scope arity bytes inScope =
      ok (.Ok ⟨term, ofResults expression scope term arity bytes inScope lowered accepted⟩) := by
  unfold lower
  split
  next actual returned =>
    have same : actual = term := Result.ok.inj (returned.symm.trans lowered)
    subst actual
    rw [validate_return expression scope term arity bytes inScope lowered accepted]
    rfl
  next error failed => rw [lowered] at failed; cases failed
  next diverged => rw [lowered] at diverged; cases diverged

theorem lower_refusal (expression : core.Expression) (scope : Fin 9) (term : core.Term)
    (arity : Usize) (bytes : Slice U8) (inScope : sourceScoped scope.val expression)
    (lowered : core.lower expression = ok term) (error : check.EncodingError)
    (refused : check.validate term
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) arity bytes = ok (.Err error)) :
    lower expression scope arity bytes inScope = ok (.Err error) := by
  have erased := lower_erases expression scope arity bytes inScope
  simp only [lowered, bind_tc_ok, refused, Dependent.chain] at erased
  cases returned : lower expression scope arity bytes inScope with
  | ok inner => cases inner <;> simp_all
  | fail error => simp_all
  | div => simp_all

end Vav.CheckedLowering

/-- info: 'Vav.CheckedLowering.validate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.validate

/-- info: 'Vav.CheckedLowering.validate_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.validate_erases

/-- info: 'Vav.CheckedLowering.validate_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.validate_return

/-- info: 'Vav.CheckedLowering.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.lower

/-- info: 'Vav.CheckedLowering.lower_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.lower_erases

/-- info: 'Vav.CheckedLowering.lower_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.lower_return

/-- info: 'Vav.CheckedLowering.lower_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.CheckedLowering.lower_refusal
