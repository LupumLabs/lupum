import Minerva.Verification.PetriCallFrameScope

/-!
# Typed observations of actual returned values

Admission retains the canonical reflected syntax and complete generated payloads.
Presence is a refinement: an absent optional value cannot supply a payload field.
These types classify observations; they do not authorize copying native owners.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

inductive ValueType where
  | boolean | index | scalar | prepared | choice | source | application
  | selection | request | owner | record | content | state | report
  | reference (value : ValueType)
  | pair (first second : ValueType)
  | absent
  | present (value : ValueType)
  deriving DecidableEq, Repr

def typeOf : Datum → ValueType
  | .boolean _ => .boolean
  | .index _ => .index
  | .scalar _ => .scalar
  | .prepared _ => .prepared
  | .choice _ => .choice
  | .source _ => .source
  | .application _ => .application
  | .selection _ => .selection
  | .request _ => .request
  | .owner _ => .owner
  | .record _ => .record
  | .content _ => .content
  | .state _ => .state
  | .report _ => .report
  | .reference value => .reference (typeOf value)
  | .pair first second => .pair (typeOf first) (typeOf second)
  | .absent => .absent
  | .present value => .present (typeOf value)

structure ValueContext where
  inputs : String → Option ValueType
  results : List ValueType

def contextOf (inputs : Inputs) (results : List Datum) : ValueContext where
  inputs key := ((inputs.find? (fun entry => entry.1 == key)).map Prod.snd).map typeOf
  results := results.map typeOf

def projectType : ValueType → Field → Option ValueType
  | .reference value, .deref => some value
  | .pair left _, .tuple 0 => some left
  | .pair _ right, .tuple 1 => some right
  | .present value, .named "core::option::Option.Some.0" => some value
  | .prepared, .named "vave::petri::Prepared.source" => some .source
  | .prepared, .named "vave::petri::Prepared.first_index" => some .index
  | .prepared, .named "vave::petri::Prepared.first" => some .choice
  | .prepared, .named "vave::petri::Prepared.then" => some .choice
  | .choice, .named "vave::petri::Choice.when_false" => some .request
  | .choice, .named "vave::petri::Choice.when_true" => some .request
  | .selection, .named "vave::petri::Selection.value" => some .boolean
  | _, _ => none

def constructType : String → List ValueType → Option ValueType
  | "vave::petri::Selection", [.index, .boolean] => some .selection
  | "vave::petri::State::NotSelected", [] => some .state
  | "vave::petri::State::Stopped", [.selection, .record] => some .state
  | "vave::petri::State::SelectionRefused", [.selection, .record, .index] => some .state
  | "vave::petri::State::Continued", [.selection, .record, .selection, .record] => some .state
  | "vave::petri::Report", [.reference .prepared, .boolean, .boolean, .state] => some .report
  | "core::option::Option::None", [] => some .absent
  | "core::option::Option::Some", [value] => some (.present value)
  | _, _ => none

mutual
  def infer (context : ValueContext) : Value → Option ValueType
    | .input key => context.inputs key
    | .result index => context.results[index]?
    | .usize 0 | .usize 1 => some .index
    | .usize _ => none
    | .equal left right => do
      let .scalar ← infer context left | none
      let .scalar ← infer context right | none
      pure .boolean
    | .reference value => do pure (.reference (← infer context value))
    | .tuple values => do
      let [left, right] ← inferValues context values | none
      pure (.pair left right)
    | .construct label values => do constructType label (← inferValues context values)
    | .project value field => do projectType (← infer context value) field
  termination_by value => sizeOf value

  def inferValues (context : ValueContext) : List Value → Option (List ValueType)
    | [] => some []
    | value :: values => do
      let first ← infer context value
      let rest ← inferValues context values
      pure (first :: rest)
  termination_by values => sizeOf values
end

abbrev TypedValue (context : ValueContext) (type : ValueType) :=
  { value : Value // infer context value = some type }

def checkTypedValue (context : ValueContext) (type : ValueType) (value : Value) :
    Option (TypedValue context type) :=
  if valid : infer context value = some type then some ⟨value, valid⟩ else none

theorem checkTypedValue_exact (context : ValueContext) (type : ValueType) (value : Value) :
    (checkTypedValue context type value).map Subtype.val =
      if infer context value = some type then some value else none := by
  simp only [checkTypedValue]
  split <;> simp_all

theorem projectType_exact (value : Datum) (field : Field) :
    projectType (typeOf value) field = (projectDatum value field).map typeOf := by
  cases value <;> cases field <;> simp [projectType, projectDatum, typeOf]
  all_goals split <;> simp_all [typeOf]

@[simp] private theorem typeOf_index (datum : Datum) :
    typeOf datum = .index ↔ ∃ value, datum = .index value := by
  cases datum <;> simp [typeOf]

@[simp] private theorem typeOf_boolean (datum : Datum) :
    typeOf datum = .boolean ↔ ∃ value, datum = .boolean value := by
  cases datum <;> simp [typeOf]

@[simp] private theorem typeOf_selection (datum : Datum) :
    typeOf datum = .selection ↔ ∃ value, datum = .selection value := by
  cases datum <;> simp [typeOf]

@[simp] private theorem typeOf_record (datum : Datum) :
    typeOf datum = .record ↔ ∃ value, datum = .record value := by
  cases datum <;> simp [typeOf]

@[simp] private theorem typeOf_state (datum : Datum) :
    typeOf datum = .state ↔ ∃ value, datum = .state value := by
  cases datum <;> simp [typeOf]

@[simp] private theorem typeOf_prepared (datum : Datum) :
    typeOf datum = .prepared ↔ ∃ value, datum = .prepared value := by
  cases datum <;> simp [typeOf]

@[simp] private theorem typeOf_preparedReference (datum : Datum) :
    typeOf datum = .reference .prepared ↔ ∃ value, datum = .reference (.prepared value) := by
  cases datum <;> simp [typeOf]

theorem constructType_exact (label : String) (values : List Datum) :
    constructType label (values.map typeOf) = (constructDatum label values).map typeOf := by
  unfold constructDatum
  split <;> simp_all [constructType, typeOf]
  all_goals split <;> simp_all [List.map_eq_cons_iff]
  all_goals grind

mutual
  theorem infer_exact (inputs : Inputs) (results : List Datum) (value : Value) :
      infer (contextOf inputs results) value = (decode inputs results value).map typeOf := by
    cases value with
    | input => simp only [infer, decode, contextOf]
    | result index => simp [infer, decode, contextOf, List.getElem?_map]
    | usize value => cases value with
      | zero => simp [infer, decode, typeOf]
      | succ value => cases value <;> simp [infer, decode, typeOf]
    | equal left right =>
      simp only [infer, decode, infer_exact inputs results left, infer_exact inputs results right]
      cases hl : decode inputs results left with
      | none => rfl
      | some left =>
        cases left <;> simp [typeOf]
        cases hr : decode inputs results right with
        | none => rfl
        | some right => cases right <;> rfl
    | reference value =>
      simp only [infer, decode, infer_exact inputs results value]
      cases decode inputs results value <;> rfl
    | project value field =>
      simp only [infer, decode, infer_exact inputs results value]
      cases decode inputs results value with
      | none => rfl
      | some value => exact projectType_exact value field
    | construct label values =>
      simp only [infer, decode, inferValues_exact inputs results values]
      cases decodeValues inputs results values with
      | none => rfl
      | some values => exact constructType_exact label values
    | tuple values =>
      simp only [infer, decode, inferValues_exact inputs results values]
      cases decodeValues inputs results values with
      | none => rfl
      | some values =>
        cases values with
        | nil => rfl
        | cons first values =>
          cases values with
          | nil => rfl
          | cons second values => cases values <;> rfl
  termination_by sizeOf value

  theorem inferValues_exact (inputs : Inputs) (results : List Datum) (values : List Value) :
      inferValues (contextOf inputs results) values =
        (decodeValues inputs results values).map (List.map typeOf) := by
    cases values with
    | nil => simp [inferValues, decodeValues]
    | cons value values =>
      simp only [inferValues, decodeValues, infer_exact inputs results value,
        inferValues_exact inputs results values]
      cases decode inputs results value <;> cases decodeValues inputs results values <;> rfl
  termination_by sizeOf values
end

theorem TypedValue.decodes {inputs : Inputs} {results : List Datum} {type : ValueType}
    (value : TypedValue (contextOf inputs results) type) :
    ∃ returned, decode inputs results value.val = some returned ∧ typeOf returned = type := by
  have checked := value.property
  rw [infer_exact] at checked
  exact Option.map_eq_some_iff.mp checked

theorem TypedValue.scoped {inputs : Inputs} {results : List Datum} {type : ValueType}
    (value : TypedValue (contextOf inputs results) type) : inScope results.length value.val = true := by
  obtain ⟨returned, actual, _⟩ := value.decodes
  exact decode_scoped inputs results value.val returned actual

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.checkTypedValue_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.checkTypedValue_exact

/-- info: 'Minerva.Verification.PetriCallFrame.projectType_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.projectType_exact

/-- info: 'Minerva.Verification.PetriCallFrame.constructType_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.constructType_exact

/-- info: 'Minerva.Verification.PetriCallFrame.infer_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.infer_exact

/-- info: 'Minerva.Verification.PetriCallFrame.inferValues_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.inferValues_exact

/-- info: 'Minerva.Verification.PetriCallFrame.TypedValue.decodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypedValue.decodes

/-- info: 'Minerva.Verification.PetriCallFrame.TypedValue.scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.TypedValue.scoped
