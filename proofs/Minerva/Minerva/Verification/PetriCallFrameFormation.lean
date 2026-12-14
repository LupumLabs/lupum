import Minerva.Verification.PetriCallFrameEvaluation
import Minerva.Verification.PetriCallFrameTypedReturn
import Minerva.Affect.Formation

/-!
# Checked observations in the formation grammar

Constant diagrams interpret complete generated data uniformly over all matching
environments. Evaluation supplies a section of a formed value family; result
substitution supplies its context map. Neither construction interprets native
authority, effectful calls, or arbitrary computation-indexed dependencies.
-/

namespace Minerva.Verification.PetriCallFrame.ObservationFormation

open CategoryTheory MinervaOrder FunctorToTypesSlice FutureEvidence
open _root_.Petri.CallFrame

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

abbrev contextDiagram (C : Type u) [Category.{u} C] (context : ValueContext) : C ⥤ Type u :=
  (Functor.const C).obj (ULift.{u} (Realization context))

abbrev datumDiagram (C : Type u) [Category.{u} C] (type : ValueType) : C ⥤ Type u :=
  (Functor.const C).obj (ULift.{u} (TypedDatum type))

def contextTail (context : ValueContext) : Minerva.Affect.Formation.Tail A :=
  .constant (contextDiagram C context)

def valueCode (context : ValueContext) (type : ValueType) :
    Minerva.Affect.Formation.Value (contextTail (A := A) context) :=
  .constant _ (datumDiagram C type)

def evaluationMap {context : ValueContext} {type : ValueType} (value : TypedValue context type) :
    contextDiagram C context ⟶ datumDiagram C type :=
  (Functor.const C).map (↾fun environment => ⟨value.evaluate environment.down⟩)

def contextMap {source target : Nat} {substitution : ResultSubstitution source target}
    {before after : ValueContext} (typed : substitution.Typed before after) :
    contextDiagram C after ⟶ contextDiagram C before :=
  (Functor.const C).map (↾fun environment => ⟨typed.pullback environment.down⟩)

def substitution {source target : Nat} {mapping : ResultSubstitution source target}
    {before after : ValueContext} (typed : mapping.Typed before after) :
    Minerva.Affect.Formation.Substitution (contextTail (A := A) after) (contextTail before) :=
  .constant (contextMap typed)

def valueSection {context : ValueContext} {type : ValueType} (value : TypedValue context type) :
    Section (valueCode (A := A) context type).interpret where
  app point := ↾fun _ => ⟨value.evaluate point.2.2.down⟩
  naturality left right arrow := by
    ext ignored
    change ULift.up (value.evaluate right.2.2.down) = ULift.up (value.evaluate left.2.2.down)
    have same : left.2.2 = right.2.2 := congrArg (fun entry => entry.2) arrow.property
    rw [same]

theorem section_exact {context : ValueContext} {type : ValueType} (value : TypedValue context type)
    (point : (totalFunctor (contextTail (A := A) context).context).Elements) :
    decode point.2.2.down.inputs point.2.2.down.results value.val =
      some (((valueSection (A := A) value).app point PUnit.unit).down.val) :=
  value.decode_evaluate point.2.2.down

theorem evaluation_substitution {source target : Nat}
    {mapping : ResultSubstitution source target} {before after : ValueContext}
    (typed : mapping.Typed before after) {type : ValueType} (value : TypedValue before type) :
    evaluationMap (C := C) (value.substitute typed) = contextMap typed ≫ evaluationMap value := by
  ext point environment
  change ULift.up ((value.substitute typed).evaluate environment.down) =
    ULift.up (value.evaluate (typed.pullback environment.down))
  rw [TypedValue.evaluate_substitute]

theorem substitution_identity (context : ValueContext) :
    (substitution (A := A) (ResultSubstitution.Typed.identity context)).interpret.map =
      (Minerva.Affect.Formation.Substitution.id (contextTail context)).interpret.map := by
  ext point environment
  change ULift.up ((ResultSubstitution.Typed.identity context).pullback environment.down) = environment
  rw [ResultSubstitution.Typed.pullback_identity]
  rfl

theorem substitution_composition {first middle last : Nat}
    {left : ResultSubstitution first middle} {right : ResultSubstitution middle last}
    {before between after : ValueContext}
    (leftTyped : left.Typed before between) (rightTyped : right.Typed between after) :
    (substitution (A := A) (leftTyped.comp rightTyped)).interpret.map =
      ((substitution rightTyped).comp (substitution leftTyped)).interpret.map := by
  ext point environment
  change ULift.up ((leftTyped.comp rightTyped).pullback environment.down) =
    ULift.up (leftTyped.pullback (rightTyped.pullback environment.down))
  rw [ResultSubstitution.Typed.pullback_comp]

theorem section_substitution {source target : Nat}
    {mapping : ResultSubstitution source target} {before after : ValueContext}
    (typed : mapping.Typed before after) {type : ValueType} (value : TypedValue before type)
    (point : (totalFunctor (contextTail (A := A) after).context).Elements) :
    (valueSection (A := A) (value.substitute typed)).app point PUnit.unit =
      (valueSection (A := A) value).app
        ⟨point.1, (totalNatTrans (substitution typed).interpret.map).app point.1 point.2⟩ PUnit.unit := by
  change ULift.up ((value.substitute typed).evaluate point.2.2.down) =
    ULift.up (value.evaluate (typed.pullback point.2.2.down))
  rw [TypedValue.evaluate_substitute]

theorem returned_exact (inputs : Inputs) (earlier : List Datum) (returned : Datum) (world : C) :
    ((evaluationMap (C := C) (typedReturn inputs earlier returned)).app world
      ⟨Realization.ofValues inputs (earlier ++ [returned])⟩).down.val = returned :=
  (typedReturn inputs earlier returned).evaluate_eq _ returned (decode_returned inputs earlier returned)

theorem returned_projection_exact (inputs : Inputs) (earlier : List Datum) (returned : Datum)
    (field : Field) (type : ValueType) (valid : projectType (typeOf returned) field = some type)
    (world : C) :
    some (((evaluationMap (C := C)
      (typedReturnProjection inputs earlier returned field type valid)).app world
      ⟨Realization.ofValues inputs (earlier ++ [returned])⟩).down.val) = projectDatum returned field :=
  ((typedReturnProjection inputs earlier returned field type valid).decode_evaluate
    (Realization.ofValues inputs (earlier ++ [returned]))).symm.trans
      (decode_returned_projection inputs earlier returned field)

open minerva.metis.petri

theorem execute_record_observation (inputs : Inputs) (earlier : List Datum) (arguments : List Value)
    (source owner : fusion.Execution) (request : fusion.Request) (commit : Bool)
    (record : fusion.Record) (world : C)
    (decoded : decodeValues inputs earlier arguments =
      some [.owner source, .request request, .boolean commit])
    (actual : fusion.Execution.execute source request commit = .ok (owner, record)) :
    callMeaning inputs earlier
      ⟨"minerva::metis::petri::fusion::Execution::execute", arguments⟩ =
        some (.ok (.pair (.owner owner) (.record record))) ∧
    ((evaluationMap (C := C) (typedReturnProjection inputs earlier
      (.pair (.owner owner) (.record record)) (.tuple 1) .record rfl)).app world
      ⟨Realization.ofValues inputs (earlier ++ [.pair (.owner owner) (.record record)])⟩).down.val =
        .record record ∧
    callMeaning inputs (earlier ++ [.pair (.owner owner) (.record record)])
      (retiredCall earlier.length) = some (do
        let content ← fusion.Record.retired record
        pure (optional Datum.content content)) := by
  obtain ⟨producer, _, consumer⟩ := execute_return_retired inputs earlier arguments source owner
    request commit record decoded actual
  refine ⟨producer, ?_, consumer⟩
  exact Option.some.inj (returned_projection_exact inputs earlier
    (.pair (.owner owner) (.record record)) (.tuple 1) .record rfl world)

end Minerva.Verification.PetriCallFrame.ObservationFormation

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.section_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.section_exact

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.evaluation_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.evaluation_substitution

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.substitution_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.substitution_identity

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.substitution_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.substitution_composition

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.section_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.section_substitution

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.returned_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.returned_exact

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.returned_projection_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.returned_projection_exact

/-- info: 'Minerva.Verification.PetriCallFrame.ObservationFormation.execute_record_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.ObservationFormation.execute_record_observation
