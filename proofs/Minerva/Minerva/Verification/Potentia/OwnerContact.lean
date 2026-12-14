import Potentia.OwnerContact.Artifact
import Minerva.Verification.Potentia.MapCompositionGuard

namespace Minerva.Verification.Potentia.OwnerContact
open Aeneas Aeneas.Std Aeneas.Std.Result _root_.Potentia.OwnerContact

variable {Ref : Type}

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev MapResult (Ref : Type) := RResult (MapRecord Ref) potentia.path_mapping.PathMapError

def newArguments (source target : Ref) (vertices : Vertices) (substitution : Substitution) :
    List (Dynamic Ref) :=
  [⟨.ref .quiver, source⟩, ⟨.ref .quiver, target⟩, ⟨.vertices, vertices⟩, ⟨.substitution, substitution⟩]

def wrapperArguments (first next : MapRecord Ref) : List (Dynamic Ref) :=
  [⟨.ref .map, first⟩, ⟨.ref .map, next⟩]

def checkedArguments (first next : MapRecord Ref) (same : Bool) : List (Dynamic Ref) :=
  wrapperArguments first next ++ [⟨.bool, same⟩]

-- This constructor value form is proved against the decoded body below.
def newValue (oracle : Oracle Ref) (source target : Ref) (vertices : Vertices)
    (substitution : Substitution) : Result (MapResult Ref) := do
  let checked ← oracle.validateVertices vertices
  match checked with
  | .Err e => ok (.Err e)
  | .Ok _ =>
    let checked ← oracle.validateImages source target vertices substitution
    match checked with
    | .Err e => ok (.Err e)
    | .Ok _ => ok (.Ok ⟨source, target, vertices, substitution⟩)

-- The proof below splits only opaque numeric-call outcomes.
theorem constructor_value (oracle : Oracle Ref) (source target : Ref)
    (vertices : Vertices) (substitution : Substitution) (fuel : Nat) :
    (execute (fuel + 128) production oracle 7 (newArguments source target vertices substitution)).eraseEvents =
      lifted (newValue oracle source target vertices substitution) := by
  cases hv : oracle.validateVertices vertices with
  | fail error =>
    simp [execute, production, constructorBody, runBlock, runCall, args, entry,
      newArguments, evalExpr, _root_.Potentia.OwnerContact.get, _root_.Potentia.OwnerContact.put, Outcome.bind, Outcome.eraseEvents, lifted,
      newValue, hv ]
  | div =>
    simp [execute, production, constructorBody, runBlock, runCall, args, entry,
      newArguments, evalExpr, _root_.Potentia.OwnerContact.get, _root_.Potentia.OwnerContact.put, Outcome.bind, Outcome.eraseEvents, lifted,
      newValue, hv ]
  | ok checked =>
    cases checked with
    | Err error =>
      simp [execute, production, constructorBody, runBlock, runCall, args, entry,
        newArguments, evalExpr, _root_.Potentia.OwnerContact.get, _root_.Potentia.OwnerContact.put, Outcome.bind, Outcome.eraseEvents, lifted,
        newValue, hv ]
      rfl
    | Ok val =>
      cases hi : oracle.validateImages source target vertices substitution with
      | fail error =>
        simp [execute, production, constructorBody, runBlock, runCall, args, entry,
          newArguments, evalExpr, _root_.Potentia.OwnerContact.get, _root_.Potentia.OwnerContact.put, Outcome.bind, Outcome.eraseEvents, lifted,
          newValue, hv, hi ]
      | div =>
        simp [execute, production, constructorBody, runBlock, runCall, args, entry,
          newArguments, evalExpr, _root_.Potentia.OwnerContact.get, _root_.Potentia.OwnerContact.put, Outcome.bind, Outcome.eraseEvents, lifted,
          newValue, hv, hi ]
      | ok checked =>
        cases checked with
        | Err error =>
          simp [execute, production, constructorBody, runBlock, runCall, args, entry,
            newArguments, evalExpr, _root_.Potentia.OwnerContact.get, _root_.Potentia.OwnerContact.put, Outcome.bind, Outcome.eraseEvents, lifted,
            newValue, hv, hi ]
          rfl
        | Ok val =>
          simp [execute, production, constructorBody, runBlock, runCall, args, entry,
            newArguments, evalExpr, _root_.Potentia.OwnerContact.get, _root_.Potentia.OwnerContact.put, Outcome.bind, Outcome.eraseEvents, lifted,
            newValue, hv, hi ]
          rfl

def ptrEvent (first next : MapRecord Ref) : Event Ref :=
  ⟨1385, 29, [⟨.raw, first.target⟩, ⟨.raw, next.source⟩]⟩

def helperEvent (first next : MapRecord Ref) (same : Bool) : Event Ref :=
  ⟨1391, 30, checkedArguments first next same⟩

theorem helper_false (oracle : Oracle Ref) (first next : MapRecord Ref) :
    Exec 512 production oracle 30 (checkedArguments first next false)
      (.returned (.Err (.Map .WrongQuiv)) []) := by
  rfl

def constructorEvents (source target : Ref) (vertices : Vertices) (substitution : Substitution) :
    List (Event Ref) :=
  [⟨1044, 25, [⟨.ref .vertices, vertices⟩]⟩,
   ⟨1053, 18, [⟨.result .unit .mapError, .Ok ()⟩]⟩,
   ⟨1113, 26, [⟨.ref .quiver, source⟩, ⟨.ref .quiver, target⟩,
     ⟨.ref .vertices, vertices⟩, ⟨.ref .substitution, substitution⟩]⟩,
   ⟨1125, 18, [⟨.result .unit .mapError, .Ok ()⟩]⟩]

def helperEvents (first next : MapRecord Ref) (vertices : Vertices) (substitution : Substitution) :
    List (Event Ref) :=
  [⟨2288, 5, [⟨.ref .substitution, first.substitution⟩, ⟨.ref .substitution, next.substitution⟩]⟩,
   ⟨2338, 153, [⟨.ref .vertices, first.vertices⟩, ⟨.ref .vertices, next.vertices⟩]⟩,
   ⟨2357, 7, newArguments first.source next.target vertices substitution⟩] ++
   constructorEvents first.source next.target vertices substitution

/-- A framed row interpretation used to exhibit admitted executions. -/
def admittedRows (compare : Ref → Ref → Result Bool)
    (vertices : Vertices) (substitution : Substitution) : Oracle Ref where
  ptrEq := compare
  subThen := fun _ _ => .ok (.Ok substitution)
  composeVertices := fun _ _ => .ok vertices
  validateVertices := fun _ => .ok (.Ok ())
  validateImages := fun _ _ _ _ => .ok (.Ok ())

/-- No return-owner or copied-field receipt is supplied. -/
theorem helper_block_complete (compare : Ref → Ref → Result Bool) (first next : MapRecord Ref)
    (vertices : Vertices) (substitution : Substitution) (fuel : Nat) :
    runBlock (fuel + 256) production (admittedRows compare vertices substitution)
      helperBody (entry (checkedArguments first next true)) =
      .returned (.done (.Ok ⟨first.source, next.target, vertices, substitution⟩))
        (helperEvents first next vertices substitution) := by
  rfl

def wrapperPending (first next : MapRecord Ref) : Option (Pending Ref) :=
  nextCall wrapperBody (entry (wrapperArguments first next))

def helperPending (first next : MapRecord Ref) (returnedBool : Bool) : Option (Pending Ref) := do
  let pending ← wrapperPending first next
  resumeBool pending returnedBool

/-- Actual decoded assignments select the complete intermediate roots. -/
theorem comparison_operands (first next : MapRecord Ref) :
    (wrapperPending first next).map Pending.event = some (ptrEvent first next) := by
  rfl

/-- The primitive's returned Bool is stored, then selected as the helper operand. -/
theorem bool_forwarded (first next : MapRecord Ref) (returnedBool : Bool) :
    (helperPending first next returnedBool).map Pending.event =
      some (helperEvent first next returnedBool) := by
  rfl

/-- The decoded wrapper suffix copies every normal helper result, including complete Err values. -/
theorem wrapper_returned (oracle : Oracle Ref) (first next : MapRecord Ref) (returnedBool : Bool)
    (value : MapResult Ref) :
    (helperPending first next returnedBool).map (fun p => resumeMap production oracle p value) =
      some (.returned (.done value) []) := by
  rfl

/-- A local comparison row is enough to exhibit a complete admitted fragment run. -/
theorem wrapper_row_run (first next : MapRecord Ref) (vertices : Vertices)
    (substitution : Substitution) (returnedBool : Bool) :
    Exec 512 production (admittedRows (fun _ _ => .ok returnedBool) vertices substitution)
      9 (wrapperArguments first next)
      (.returned
        (if returnedBool then .Ok ⟨first.source, next.target, vertices, substitution⟩ else .Err (.Map .WrongQuiv))
        ([ptrEvent first next, helperEvent first next returnedBool] ++
          if returnedBool then helperEvents first next vertices substitution else [])) := by
  cases returnedBool <;> rfl

/-- Every admitted normal constructor result copies every supplied field. -/
theorem constructor_success_fields (oracle : Oracle Ref) (source target : Ref)
    (vertices : Vertices) (substitution : Substitution) (output : MapRecord Ref)
    (events : List (Event Ref))
    (returned : Exec 512 production oracle 7 (newArguments source target vertices substitution)
      (.returned (.Ok output) events)) :
    output = ⟨source, target, vertices, substitution⟩ := by
  have seen := congrArg Outcome.eraseEvents returned
  rw [constructor_value oracle source target vertices substitution 384] at seen
  cases hv : oracle.validateVertices vertices with
  | fail error => simp [newValue, lifted, Outcome.eraseEvents, hv] at seen
  | div => simp [newValue, lifted, Outcome.eraseEvents, hv] at seen
  | ok checked =>
    cases checked with
    | Err error => simp [newValue, lifted, Outcome.eraseEvents, hv] at seen
    | Ok val =>
      cases hi : oracle.validateImages source target vertices substitution with
      | fail error => simp [newValue, lifted, Outcome.eraseEvents, hv, hi] at seen
      | div => simp [newValue, lifted, Outcome.eraseEvents, hv, hi] at seen
      | ok checked =>
        cases checked with
        | Err error => simp [newValue, lifted, Outcome.eraseEvents, hv, hi] at seen
        | Ok val =>
          simpa only [newValue, hv, hi, Bind.bind, Std.bind, lifted, Outcome.eraseEvents,
            Outcome.returned.injEq, core.result.Result.Ok.injEq, and_true] using seen.symm

/-- Entry binding and decoding precede every selected operation. -/
def RelatedMap {State MapRef Ref T U : Type} {V A W B IMAGE : Usize}
    (state : State) (load : State → MapRef → Option (MapRecord Ref))
    (sourceDecode : State → Ref → Option (potentia.quiver.Quiv T V A))
    (targetDecode : State → Ref → Option (potentia.quiver.Quiv U W B))
    (mapRef : MapRef) (observed : MapRecord Ref)
    (generated : potentia.path_mapping.PathMap T U V A W B IMAGE) : Prop :=
  load state mapRef = some observed ∧
  sourceDecode state observed.source = some generated.source ∧
  targetDecode state observed.target = some generated.target ∧
  observed.vertices = ⟨V, generated.vertices⟩ ∧
  observed.substitution = ⟨A, IMAGE, generated.substitution⟩

/-- Complete loaded operands select the references consumed by the existing guard law. -/
theorem grounded_guard_refines {State MapRef Ref T U X Owner Location : Type}
    [DecidableEq Owner] {V A W B IMAGE Z C NEXT : Usize} (OUTPUT : Usize)
    (state : State) (load : State → MapRef → Option (MapRecord Ref))
    (sourceDecode : State → Ref → Option (potentia.quiver.Quiv T V A))
    (middleDecode : State → Ref → Option (potentia.quiver.Quiv U W B))
    (targetDecode : State → Ref → Option (potentia.quiver.Quiv X Z C))
    (firstRef nextRef : MapRef) (firstObserved nextObserved : MapRecord Ref)
    (first : potentia.path_mapping.PathMap T U V A W B IMAGE)
    (next : potentia.path_mapping.PathMap U X W B Z C NEXT)
    (firstRelated : RelatedMap state load sourceDecode middleDecode firstRef firstObserved first)
    (nextRelated : RelatedMap state load middleDecode targetDecode nextRef nextObserved next)
    (world : Minerva.Verification.KripkeQuiver.CarrierIdentity.World Owner Location)
    (native : Minerva.Verification.KripkeQuiver.CarrierIdentity.Native Ref Location)
    (firstOwner nextOwner : Owner)
    (firstTarget : Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets
      world native firstObserved.target firstOwner)
    (nextTarget : Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets
      world native nextObserved.source nextOwner) :
    load state firstRef = some firstObserved ∧ load state nextRef = some nextObserved ∧
    potentia.path_mapping.PathMap.then_checked OUTPUT first next
        (native.guard firstObserved.target nextObserved.source) =
      potentia.path_mapping.PathMap.then_checked OUTPUT first next (decide (firstOwner = nextOwner)) := by
  exact ⟨firstRelated.1, nextRelated.1,
    Minerva.Verification.Potentia.composition_guard_refines OUTPUT world native firstTarget nextTarget first next⟩

/-- The local opaque comparison row, grounded operands and decoded prefix meet here. -/
theorem grounded_owner_contact {State MapRef Ref T U X Owner Location : Type}
    [DecidableEq Owner] {V A W B IMAGE Z C NEXT : Usize} (OUTPUT : Usize)
    (state : State) (load : State → MapRef → Option (MapRecord Ref))
    (sourceDecode : State → Ref → Option (potentia.quiver.Quiv T V A))
    (middleDecode : State → Ref → Option (potentia.quiver.Quiv U W B))
    (targetDecode : State → Ref → Option (potentia.quiver.Quiv X Z C))
    (firstRef nextRef : MapRef) (firstObserved nextObserved : MapRecord Ref)
    (first : potentia.path_mapping.PathMap T U V A W B IMAGE)
    (next : potentia.path_mapping.PathMap U X W B Z C NEXT)
    (firstRelated : RelatedMap state load sourceDecode middleDecode firstRef firstObserved first)
    (nextRelated : RelatedMap state load middleDecode targetDecode nextRef nextObserved next)
    (world : Minerva.Verification.KripkeQuiver.CarrierIdentity.World Owner Location)
    (native : Minerva.Verification.KripkeQuiver.CarrierIdentity.Native Ref Location)
    (firstOwner nextOwner : Owner)
    (firstTarget : Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets
      world native firstObserved.target firstOwner)
    (nextTarget : Minerva.Verification.KripkeQuiver.CarrierIdentity.Targets
      world native nextObserved.source nextOwner)
    (returnedBool : Bool)
    (primitiveRow : returnedBool = native.guard firstObserved.target nextObserved.source)
    (vertices : Std.Array Usize V)
    (substitution : potentia.word_substitution.WordSubstitution A OUTPUT) :
    load state firstRef = some firstObserved ∧ load state nextRef = some nextObserved ∧
    (wrapperPending firstObserved nextObserved).map Pending.event =
      some (ptrEvent firstObserved nextObserved) ∧
    (helperPending firstObserved nextObserved returnedBool).map Pending.event =
      some (helperEvent firstObserved nextObserved (decide (firstOwner = nextOwner))) ∧
    Exec 512 production
      (admittedRows (fun _ _ => .ok returnedBool) ⟨V, vertices⟩ ⟨A, OUTPUT, substitution⟩)
      9 (wrapperArguments firstObserved nextObserved)
      (.returned
        (if decide (firstOwner = nextOwner) then
          .Ok ⟨firstObserved.source, nextObserved.target, ⟨V, vertices⟩, ⟨A, OUTPUT, substitution⟩⟩
        else .Err (.Map .WrongQuiv))
        ([ptrEvent firstObserved nextObserved,
          helperEvent firstObserved nextObserved (decide (firstOwner = nextOwner))] ++
          if decide (firstOwner = nextOwner) then
            helperEvents firstObserved nextObserved ⟨V, vertices⟩ ⟨A, OUTPUT, substitution⟩ else [])) ∧
    potentia.path_mapping.PathMap.then_checked OUTPUT first next
        (native.guard firstObserved.target nextObserved.source) =
      potentia.path_mapping.PathMap.then_checked OUTPUT first next (decide (firstOwner = nextOwner)) := by
  have same : returnedBool = decide (firstOwner = nextOwner) := primitiveRow.trans
    (Minerva.Verification.KripkeQuiver.CarrierIdentity.guard_eq_owner world native firstTarget nextTarget)
  refine ⟨firstRelated.1, nextRelated.1, comparison_operands firstObserved nextObserved, ?_, ?_, ?_⟩
  · simpa only [same] using bool_forwarded firstObserved nextObserved returnedBool
  · simpa only [same] using wrapper_row_run firstObserved nextObserved
      ⟨V, vertices⟩ ⟨A, OUTPUT, substitution⟩ returnedBool
  · exact Minerva.Verification.Potentia.composition_guard_refines
      OUTPUT world native firstTarget nextTarget first next

end Minerva.Verification.Potentia.OwnerContact


/-- info: 'Minerva.Verification.Potentia.OwnerContact.MapResult' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.MapResult

/-- info: 'Minerva.Verification.Potentia.OwnerContact.newArguments' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.newArguments

/-- info: 'Minerva.Verification.Potentia.OwnerContact.wrapperArguments' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.wrapperArguments

/-- info: 'Minerva.Verification.Potentia.OwnerContact.checkedArguments' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.checkedArguments

/-- info: 'Minerva.Verification.Potentia.OwnerContact.newValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.newValue

/-- info: 'Minerva.Verification.Potentia.OwnerContact.constructor_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.constructor_value

/-- info: 'Minerva.Verification.Potentia.OwnerContact.ptrEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.ptrEvent

/-- info: 'Minerva.Verification.Potentia.OwnerContact.helperEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.helperEvent

/-- info: 'Minerva.Verification.Potentia.OwnerContact.helper_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.helper_false

/-- info: 'Minerva.Verification.Potentia.OwnerContact.constructorEvents' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.constructorEvents

/-- info: 'Minerva.Verification.Potentia.OwnerContact.helperEvents' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.helperEvents

/-- info: 'Minerva.Verification.Potentia.OwnerContact.admittedRows' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.admittedRows

/-- info: 'Minerva.Verification.Potentia.OwnerContact.helper_block_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.helper_block_complete

/-- info: 'Minerva.Verification.Potentia.OwnerContact.wrapperPending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.wrapperPending

/-- info: 'Minerva.Verification.Potentia.OwnerContact.helperPending' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.helperPending

/-- info: 'Minerva.Verification.Potentia.OwnerContact.comparison_operands' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.comparison_operands

/-- info: 'Minerva.Verification.Potentia.OwnerContact.bool_forwarded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.bool_forwarded

/-- info: 'Minerva.Verification.Potentia.OwnerContact.wrapper_returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.wrapper_returned

/-- info: 'Minerva.Verification.Potentia.OwnerContact.wrapper_row_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.wrapper_row_run

/-- info: 'Minerva.Verification.Potentia.OwnerContact.constructor_success_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.constructor_success_fields

/-- info: 'Minerva.Verification.Potentia.OwnerContact.RelatedMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.RelatedMap

/-- info: 'Minerva.Verification.Potentia.OwnerContact.grounded_guard_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.grounded_guard_refines

/-- info: 'Minerva.Verification.Potentia.OwnerContact.grounded_owner_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.grounded_owner_contact
