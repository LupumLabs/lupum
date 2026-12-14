import Vav.ObservationDescriptor
import Vav.UniformAssignment

/-! Observation syntax denotes uniform families and retains the checked Boolean source instance. -/

namespace Vav.Observation

open CategoryTheory MinervaOrder.FutureEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {parameters : Nat}

def Descriptor.observation (descriptor : Descriptor parameters)
    (witness : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    MinervaOrder.RestrictedEvidence.product
      ((Functor.const C).obj (ULift.{u} (Indexed.Env parameters))) A ⟶
        (Functor.const C).obj (ULift.{u} descriptor.Labels) where
  app _ := ↾fun (values, a) => ULift.up (descriptor.capture values.down (witness.app _ a).down)
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun result => ULift.up (descriptor.capture x.1.down result.down))
      (witness.naturality_apply f x.2)

def Descriptor.readout (descriptor : Descriptor parameters)
    (witness : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    Assignment.Readout A (ULift.{u} (Indexed.Env parameters)) where
  app _ := ↾fun (values, a) => ULift.up (descriptor.eval values.down (witness.app _ a).down)
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun result => ULift.up (descriptor.eval x.1.down result.down))
      (witness.naturality_apply f x.2)

theorem Descriptor.readout_factorization (descriptor : Descriptor parameters)
    (witness : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (c : C) (values : Indexed.Env parameters) (a : A.obj c) :
    ((descriptor.readout witness).app c (ULift.up values, a)).down =
      descriptor.runBody values ((descriptor.observation witness).app c (ULift.up values, a)).down :=
  descriptor.factorization values (witness.app c a).down

def Descriptor.uniform (descriptor : Descriptor parameters)
    (witness : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    Assignment.Uniform A (ULift.{u} (Indexed.Env parameters)) :=
  Assignment.Uniform.ofReadout (descriptor.readout witness)

theorem Descriptor.uniform_reindex {target : Nat} (descriptor : Descriptor parameters)
    (σ : Indexed.Substitution parameters target)
    (witness : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    (descriptor.reindex σ).uniform witness =
      (descriptor.uniform witness).reindex (fun values => ULift.up (σ.inputs values.down)) := by
  apply Assignment.Uniform.ext
  intro c R values
  apply Assignment.ext
  intro d f a member
  exact descriptor.eval_reindex σ values.down (witness.app d a).down

end Vav.Observation

namespace Vav.SupportedAssignment

open CategoryTheory MinervaOrder.FutureEvidence

universe u

variable {parameters : Nat}

def Code.descriptor (code : Code parameters) : Observation.Descriptor parameters :=
  .observe code.condition
    (.pure (.branch (.param 0) (.literal code.whenTrue) (.literal code.whenFalse)))

theorem Code.descriptor_eval (code : Code parameters)
    (values : Indexed.Env parameters) (witness : Bool) :
    code.descriptor.eval values witness = code.eval values witness := rfl

theorem Code.descriptor_reindex {target : Nat} (code : Code parameters)
    (σ : Indexed.Substitution parameters target) :
    (code.reindex σ).descriptor = code.descriptor.reindex σ := rfl

theorem Code.descriptor_uniform {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
    (code : Code parameters) (witness : A ⟶ (Functor.const C).obj (ULift.{u} Bool)) :
    code.descriptor.uniform witness = code.uniform witness := by
  apply Assignment.Uniform.ext
  intro c R values
  apply Assignment.ext
  intro d f a member
  rfl

theorem Checked.descriptor_source {expression : vav_core.core.Expression} {scope : Fin 9}
    {term : vav_core.core.Term} {arity : Aeneas.Std.Usize} {bytes : Aeneas.Std.Slice Aeneas.Std.U8}
    (checked : Checked parameters expression scope term arity bytes)
    (values : Indexed.Env parameters) (witness : Bool) :
    checked.code.descriptor.eval values witness =
      if sourceMeaning expression (checked.inputs values witness).numbered
      then checked.whenTrue else checked.whenFalse :=
  checked.eval_source_inputs values witness

end Vav.SupportedAssignment

namespace Vav.SubstitutionExecution

open Aeneas Aeneas.Std Result vav_core Indexed SupportedAssignment

/-- Fresh returned source realizes substitution through the descriptor's observation binder. -/
theorem assignment_descriptor {source : Nat} (original declaration : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (σ : Substitution source declaration.«parameters».val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : assignment.Quotation)
    (returned : substitute_assignment original declaration.«parameters» replacements = ok (.Ok packet))
    (view : declaration_quoted_assignment packet = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration) :
    realized.checked.code.descriptor =
      (Code.mk indexed original.lengths.when_false.val original.lengths.when_true.val).descriptor.reindex σ := by
  rw [assignment_code original declaration indexed encodes σ replacements entries packet returned view realized]
  rfl

end Vav.SubstitutionExecution

/-- info: 'Vav.Observation.Descriptor.observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.observation

/-- info: 'Vav.Observation.Descriptor.readout_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.readout_factorization

/-- info: 'Vav.Observation.Descriptor.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.uniform

/-- info: 'Vav.Observation.Descriptor.uniform_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.uniform_reindex

/-- info: 'Vav.SupportedAssignment.Code.descriptor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.descriptor

/-- info: 'Vav.SupportedAssignment.Code.descriptor_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.descriptor_eval

/-- info: 'Vav.SupportedAssignment.Code.descriptor_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.descriptor_reindex

/-- info: 'Vav.SupportedAssignment.Code.descriptor_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.descriptor_uniform

/-- info: 'Vav.SupportedAssignment.Checked.descriptor_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.descriptor_source

/-- info: 'Vav.SubstitutionExecution.assignment_descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_descriptor
