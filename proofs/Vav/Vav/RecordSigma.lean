import Vav.RecordBinding
import MinervaOrder.FutureEvidenceAssignmentSigma

namespace Vav.Observation

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {parameters : Nat}

def RecordCode.expanded (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (totalFunctor (Assignment.recordEntries (A := A) ((Functor.const C).obj (ULift.{u} Bool)))).obj c :=
  ⟨⟨(code.context readout values R).2, witness⟩, (code.record readout values R witness).2⟩

theorem RecordCode.expanded_record (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (Assignment.recordDisplayIso ((Functor.const C).obj (ULift.{u} Bool))).hom.app c
      (code.expanded readout values R witness) =
        ⟨(code.context readout values R).2, code.record readout values R witness⟩ := rfl

theorem RecordCode.expanded_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.reindex σ).expanded readout values R witness =
      code.expanded readout (σ.inputs values) R witness := by
  apply ((Assignment.recordDisplayIso (A := A) ((Functor.const C).obj (ULift.{u} Bool))).app c).toEquiv.injective
  change (⟨((code.reindex σ).context readout values R).2,
      (code.reindex σ).record readout values R witness⟩ :
        (totalFunctor (Assignment.record ((Functor.const C).obj (ULift.{u} Bool)))).obj c) =
    ⟨(code.context readout (σ.inputs values) R).2, code.record readout (σ.inputs values) R witness⟩
  apply Sigma.ext
  · change (⟨R, ((code.descriptor.reindex σ).uniform readout).app R ⟨values⟩⟩ :
      (totalFunctor (Assignment.assign A)).obj c) =
        ⟨R, (code.descriptor.uniform readout).app R ⟨σ.inputs values⟩⟩
    exact congrArg (fun family => (⟨R, family.app R ⟨values⟩⟩ :
      (totalFunctor (Assignment.assign A)).obj c)) (code.descriptor.uniform_reindex σ readout)
  · exact code.record_reindex σ readout values R witness

theorem RecordCode.eliminate_record (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩)
    (P Q : (totalFunctor (Assignment.record (A := A)
      ((Functor.const C).obj (ULift.{u} Bool)))).Elements ⥤ Type u)
    (branch : RestrictedEvidence.reindex (Assignment.recordDisplayIso ((Functor.const C).obj (ULift.{u} Bool))).hom P ⟶
      RestrictedEvidence.reindex (Assignment.recordDisplayIso ((Functor.const C).obj (ULift.{u} Bool))).hom Q)
    (input : P.obj ⟨c, ⟨(code.context readout values R).2, code.record readout values R witness⟩⟩) :
    ((Assignment.recordElimination _ P Q).symm branch).app
      ⟨c, ⟨(code.context readout values R).2, code.record readout values R witness⟩⟩ input =
        branch.app ⟨c, code.expanded readout values R witness⟩ input :=
  congrArg (fun f => f.app ⟨c, code.expanded readout values R witness⟩ input)
    (Assignment.recordElimination_beta _ branch)

theorem RecordCode.eliminate_computation (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩)
    (P Q : Algebra (totalFunctor (Assignment.record (A := A)
      ((Functor.const C).obj (ULift.{u} Bool)))).Elements)
    (branch : (Algebra.reindex (Assignment.recordDisplayIso ((Functor.const C).obj (ULift.{u} Bool))).hom).obj P ⟶
      (Algebra.reindex (Assignment.recordDisplayIso ((Functor.const C).obj (ULift.{u} Bool))).hom).obj Q)
    (input : P.A.obj ⟨c, ⟨(code.context readout values R).2, code.record readout values R witness⟩⟩) :
    ((Assignment.recordComputationElimination _ P Q).symm branch).f.app
      ⟨c, ⟨(code.context readout values R).2, code.record readout values R witness⟩⟩ input =
        branch.f.app ⟨c, code.expanded readout values R witness⟩ input :=
  congrArg (fun f => f.f.app ⟨c, code.expanded readout values R witness⟩ input)
    (Assignment.recordComputationElimination_beta _ branch)

end Vav.Observation

namespace Vav.RecordSigma

open Aeneas Aeneas.Std Result vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice Observation Indexed

/-- The complete public read interface, without inspecting body or capture representation. -/
@[ext]
structure Observation (W : Type) where
  witness : W
  label : Bool
  length : Nat
  get : Usize → Result (Option Bool)

def observe {W : Type} (result : record.Record W) : Observation W :=
  ⟨result.witness, result.label, result.length.val, get_record result⟩

def observeRecord {C : Type} [Category.{0} C] {A : C ⥤ Type} {c : C}
    (context : (totalFunctor (Assignment.assign A)).obj c)
    (label : Bool)
    (value : (Assignment.record ((Functor.const C).obj (ULift Bool))).obj ⟨c, context⟩) :
    Observation (A.obj c) :=
  ⟨value.1.val, label, Assignment.lookup context.2 value.1,
    fun index => if h : index.val < Assignment.lookup context.2 value.1
      then ok (some (value.2 ⟨index.val, h⟩).down) else ok none⟩

/-- Machine reads determine every entry when the semantic length is representable. -/
theorem observeRecord_eq_iff {C : Type} [Category.{0} C] {A : C ⥤ Type} {c : C}
    (context : (totalFunctor (Assignment.assign A)).obj c) (label : Bool)
    {left right : (Assignment.record ((Functor.const C).obj (ULift Bool))).obj ⟨c, context⟩}
    (bounded : Assignment.lookup context.2 left.1 ≤ Usize.max) :
    observeRecord context label left = observeRecord context label right ↔ left = right := by
  constructor
  · intro same
    rcases left with ⟨w, entries⟩
    rcases right with ⟨v, other⟩
    have witnesses : w = v := Subtype.ext (congrArg Observation.witness same)
    subst v
    suffices equal : entries = other by rw [equal]
    funext index
    have representable : index.val ≤ Usize.max := Nat.le_trans (Nat.le_of_lt index.isLt) bounded
    let machine := Usize.ofNatCore index.val (by scalar_tac)
    have reads := congrArg (fun observation => observation.get machine) same
    have inside : machine.val < Assignment.lookup context.2 w := index.isLt
    simp only [observeRecord, dif_pos inside] at reads
    exact congrArg ULift.up (Option.some.inj (Result.ok.inj reads))
  · rintro rfl
    rfl

theorem bind_observation {C : Type} [Category.{0} C] {A : C ⥤ Type}
    (program : record.Program) (declaration : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (entry : Entry (declaration.«parameters».val + 1))
    (checked : RecordSource.Checked program.body entry)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Env declaration.«parameters».val) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩)
    (captures : Slice Bool) (agree : Evaluation.Captures values captures)
    (result : record.Record (A.obj c))
    (returned : bind_record program witness.val (readout.app c witness.val).down captures = ok (.Ok result)) :
    let code := realized.checked.code.recordCode entry
    observe result = observeRecord (code.context readout values R).2
      (Indexed.eval realized.checked.code.condition ((readout.app c witness.val).down, values))
      (code.record readout values R witness) := by
  have fields := RecordBinding.bind_get program declaration view realized entry checked witness.val
    (readout.app c witness.val).down values captures agree result returned
  have bound := RecordBinding.bind_return program declaration view realized witness.val
    (readout.app c witness.val).down values captures agree
  rw [returned] at bound
  have label := congrArg record.Record.label (core.result.Result.Ok.inj (Result.ok.inj bound))
  exact Observation.ext fields.1 label fields.2.1 (funext fields.2.2)

end Vav.RecordSigma

/-- info: 'Vav.Observation.RecordCode.expanded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.expanded

/-- info: 'Vav.Observation.RecordCode.expanded_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.expanded_record

/-- info: 'Vav.Observation.RecordCode.expanded_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.expanded_reindex

/-- info: 'Vav.Observation.RecordCode.eliminate_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.eliminate_record

/-- info: 'Vav.Observation.RecordCode.eliminate_computation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.eliminate_computation

/-- info: 'Vav.RecordSigma.Observation' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.RecordSigma.Observation

/-- info: 'Vav.RecordSigma.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.observe

/-- info: 'Vav.RecordSigma.observeRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.observeRecord

/-- info: 'Vav.RecordSigma.bind_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.bind_observation

/-- info: 'Vav.RecordSigma.observeRecord_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.observeRecord_eq_iff
