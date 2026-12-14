import MinervaOrder.FutureEvidenceUniformAssignment
import Vav.SubstitutionExecution

/-! Checked Boolean declarations instantiate the uniform assignment equivalence. -/

namespace Vav.SupportedAssignment

open CategoryTheory MinervaOrder.FutureEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {parameters : Nat}

def Code.uniform (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    Assignment.Uniform A (ULift.{u} (Indexed.Env parameters)) where
  app R values := code.interpret readout values.down R
  world R f values := code.interpret_world readout values.down R f
  restrict incl values := code.interpret_restrict readout values.down incl

theorem Code.uniform_readout (code : Code parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (c : C) (values : Indexed.Env parameters) (a : A.obj c) :
    ((code.uniform readout).readout.app c (ULift.up values, a)).down =
      code.eval values (readout.app c a).down := rfl

theorem Code.uniform_reindex {target : Nat} (code : Code parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    (code.reindex σ).uniform readout =
      (code.uniform readout).reindex (fun values => ULift.up (σ.inputs values.down)) := by
  apply Assignment.Uniform.ext
  intro c R values
  exact code.interpret_reindex σ readout values.down R

end Vav.SupportedAssignment

namespace Vav.SubstitutionExecution

open Aeneas Aeneas.Std Result vav_core Indexed SupportedAssignment
open CategoryTheory MinervaOrder.FutureEvidence

universe u

/-- The actual returned declaration preserves the family at every behavior and parameter value. -/
theorem assignment_uniform {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
    {source : Nat} (original declaration : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (σ : Substitution source declaration.«parameters».val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : assignment.Quotation)
    (returned : substitute_assignment original declaration.«parameters» replacements = ok (.Ok packet))
    (view : declaration_quoted_assignment packet = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    realized.checked.code.uniform readout =
      ((Code.mk indexed original.lengths.when_false.val original.lengths.when_true.val).uniform readout).reindex
        (fun values => ULift.up (σ.inputs values.down)) := by
  rw [assignment_code original declaration indexed encodes σ replacements entries packet returned view realized]
  exact Code.uniform_reindex _ σ readout

end Vav.SubstitutionExecution

/-- info: 'Vav.SupportedAssignment.Code.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.uniform

/-- info: 'Vav.SupportedAssignment.Code.uniform_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.uniform_readout

/-- info: 'Vav.SupportedAssignment.Code.uniform_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.uniform_reindex

/-- info: 'Vav.SubstitutionExecution.assignment_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_uniform
