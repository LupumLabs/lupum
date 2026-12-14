import Vav.ObservationRecord

/-! Checked length sources bind pure vector bodies through the actual substitution owner. -/

namespace Vav.SupportedAssignment

open Observation

variable {parameters : Nat}

/-- Slot zero is the observed condition; the remaining slots are immutable captures. -/
def Code.recordCode (code : Code parameters) (body : Entry (parameters + 1)) : RecordCode parameters :=
  ⟨code.descriptor, body⟩

theorem Code.recordCode_eval (code : Code parameters) (body : Entry (parameters + 1))
    (values : Indexed.Env parameters) (witness : Bool) :
    (code.recordCode body).eval values witness =
      let label := Indexed.eval code.condition (witness, values)
      ⟨if label then code.whenTrue else code.whenFalse,
        fun index => body.eval (label, values) index⟩ := rfl

theorem Code.recordCode_reindex {target : Nat} (code : Code parameters)
    (body : Entry (parameters + 1)) (σ : Indexed.Substitution parameters target) :
    (code.reindex σ).recordCode (body.reindex σ.lift) = (code.recordCode body).reindex σ := rfl

theorem Checked.recordCode_source {expression : vav_core.core.Expression} {scope : Fin 9}
    {term : vav_core.core.Term} {arity : Aeneas.Std.Usize} {bytes : Aeneas.Std.Slice Aeneas.Std.U8}
    (checked : Checked parameters expression scope term arity bytes)
    (body : Entry (parameters + 1)) (values : Indexed.Env parameters) (witness : Bool) :
    (checked.code.recordCode body).eval values witness =
      let label := sourceMeaning expression (checked.inputs values witness).numbered
      ⟨if label then checked.whenTrue else checked.whenFalse,
        fun index => body.eval (label, values) index⟩ := by
  change (⟨if Indexed.eval checked.code.condition (witness, values)
      then checked.whenTrue else checked.whenFalse,
    fun index => body.eval (Indexed.eval checked.code.condition (witness, values), values) index⟩ :
      Σ length, Fin length → Bool) = _
  rw [checked.condition_source_inputs values witness]

end Vav.SupportedAssignment

namespace Vav.SubstitutionExecution

open Aeneas Aeneas.Std Result vav_core Indexed SupportedAssignment Observation
open CategoryTheory MinervaOrder.FutureEvidence

universe u

/-- Extracted substitution returns the condition; the body follows structural reindexing. -/
theorem assignment_recordCode {source : Nat} (original declaration : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (body : Entry (source + 1)) (σ : Substitution source declaration.«parameters».val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : assignment.Quotation)
    (returned : substitute_assignment original declaration.«parameters» replacements = ok (.Ok packet))
    (view : declaration_quoted_assignment packet = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration) :
    realized.checked.code.recordCode (body.reindex σ.lift) =
      ((Code.mk indexed original.lengths.when_false.val original.lengths.when_true.val).recordCode body).reindex σ := by
  rw [assignment_code original declaration indexed encodes σ replacements entries packet returned view realized]
  rfl

theorem assignment_record {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
    {source : Nat} (original declaration : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (body : Entry (source + 1)) (σ : Substitution source declaration.«parameters».val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (packet : assignment.Quotation)
    (returned : substitute_assignment original declaration.«parameters» replacements = ok (.Ok packet))
    (view : declaration_quoted_assignment packet = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env declaration.«parameters».val) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    HEq ((realized.checked.code.recordCode (body.reindex σ.lift)).record readout values R witness)
      (((Code.mk indexed original.lengths.when_false.val original.lengths.when_true.val).recordCode body).record
        readout (σ.inputs values) R witness) := by
  rw [assignment_recordCode original declaration indexed encodes body σ replacements entries packet returned view realized]
  exact RecordCode.record_reindex _ σ readout values R witness

end Vav.SubstitutionExecution

/-- info: 'Vav.SupportedAssignment.Code.recordCode_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.recordCode_reindex

/-- info: 'Vav.SupportedAssignment.Checked.recordCode_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Checked.recordCode_source

/-- info: 'Vav.SubstitutionExecution.assignment_recordCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_recordCode

/-- info: 'Vav.SubstitutionExecution.assignment_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExecution.assignment_record

/-- info: 'Vav.SupportedAssignment.Code.recordCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.recordCode

/-- info: 'Vav.SupportedAssignment.Code.recordCode_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.SupportedAssignment.Code.recordCode_eval
