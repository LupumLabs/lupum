import Vav.AssignmentAdmission
import Vav.NativeAssignment

/-! Realization requires source scope and success of the actual extracted calls. -/

namespace Vav.AssignmentRealization

open Aeneas Aeneas.Std Result vav_core AssignmentAdmission

/-- Shared borrows erase to values; the retained subject still needs provenance. -/
structure Realizes (expression : core.Expression) (scope : Fin 9)
    (declaration : assignment.Declaration) : Prop where
  source_scoped : sourceScoped scope.val expression
  lowered : lower_term expression
    (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) =
      ok declaration.condition.term
  validated : check_encoding declaration.condition.term declaration.condition.term.arity
    declaration.condition.bytes = ok (.Ok declaration.condition)
  admitted : admit_assignment declaration.condition declaration.lengths = ok (.Ok declaration)

theorem Realizes.ofResults (expression : core.Expression) (scope : Fin 9)
    (lowered : term.Term) (arity : Usize) (bytes : Slice U8)
    (condition : encoding.CheckedBytes) (lengths : assignment.Lengths)
    (declaration : assignment.Declaration)
    (inScope : sourceScoped scope.val expression)
    (loweredRun : lower_term expression
      (Usize.ofNatCore scope.val (by have := scope.isLt; scalar_tac)) = ok lowered)
    (checkedRun : check_encoding lowered arity bytes = ok (.Ok condition))
    (admittedRun : admit_assignment condition lengths = ok (.Ok declaration)) :
    Realizes expression scope declaration := by
  obtain ⟨validated, sameCondition⟩ := (check_encoding_iff lowered arity bytes condition).mp checkedRun
  have sameArity := ((Checker.validate_term_iff lowered.body lowered.arity arity bytes).mp
    validated).2.1
  obtain ⟨retained, lengthsRetained, _⟩ := admit_sound condition lengths declaration admittedRun
  refine ⟨inScope, ?_, ?_, ?_⟩
  · simpa only [retained, sameCondition] using loweredRun
  · simpa only [retained, sameCondition, sameArity] using checkedRun
  · simpa only [retained, lengthsRetained] using admittedRun

/-- Machine lengths embed in the existing natural-indexed semantic fragment. -/
def Realizes.checked {expression : core.Expression} {scope : Fin 9}
    {declaration : assignment.Declaration} (realized : Realizes expression scope declaration) :
    SupportedAssignment.Checked declaration.«parameters».val expression scope
      declaration.condition.term.body declaration.condition.term.arity declaration.condition.bytes := by
  have lowered := ((lower_term_iff _ _ _).mp realized.lowered).1
  have sameScope := ((lower_term_iff _ _ _).mp realized.lowered).2
  have validated := ((check_encoding_iff _ _ _ _).mp realized.validated).1
  have witness := (admit_sound _ _ _ realized.admitted).2.2.1.symm
  refine ⟨CheckedLowering.ofResults _ _ _ _ _ realized.source_scoped lowered ?_,
    witness, declaration.lengths.when_false.val, declaration.lengths.when_true.val⟩
  simpa only [sameScope] using validated

theorem Realizes.lengths {expression : core.Expression} {scope : Fin 9}
    {declaration : assignment.Declaration} (realized : Realizes expression scope declaration) :
    realized.checked.whenFalse = declaration.lengths.when_false.val ∧
      realized.checked.whenTrue = declaration.lengths.when_true.val := ⟨rfl, rfl⟩

theorem Realizes.eval_source {expression : core.Expression} {scope : Fin 9}
    {declaration : assignment.Declaration} (realized : Realizes expression scope declaration)
    (values : Indexed.Env declaration.«parameters».val) (witness : Bool) :
    realized.checked.code.eval values witness =
      if sourceMeaning expression (realized.checked.inputs values witness).numbered
      then declaration.lengths.when_true.val else declaration.lengths.when_false.val :=
  realized.checked.eval_source_inputs values witness

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence
open FunctorToTypesSlice RestrictedEvidence

universe u

theorem Realizes.lookup_source {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
    {expression : core.Expression} {scope : Fin 9} {declaration : assignment.Declaration}
    (realized : Realizes expression scope declaration)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env declaration.«parameters».val) {c : C} (R : Behavior A c)
    (w : (Assignment.support A).obj ⟨c, R⟩) :
    Assignment.lookup (realized.checked.code.interpret readout values R) w =
      if sourceMeaning expression
        (realized.checked.inputs values (readout.app c w.val).down).numbered
      then declaration.lengths.when_true.val else declaration.lengths.when_false.val :=
  realized.checked.lookup_source_inputs readout values R w

end Vav.AssignmentRealization

/-- info: 'Vav.AssignmentRealization.Realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentRealization.Realizes

/-- info: 'Vav.AssignmentRealization.Realizes.ofResults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentRealization.Realizes.ofResults

/-- info: 'Vav.AssignmentRealization.Realizes.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentRealization.Realizes.checked

/-- info: 'Vav.AssignmentRealization.Realizes.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentRealization.Realizes.lengths

/-- info: 'Vav.AssignmentRealization.Realizes.eval_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentRealization.Realizes.eval_source

/-- info: 'Vav.AssignmentRealization.Realizes.lookup_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.AssignmentRealization.Realizes.lookup_source
