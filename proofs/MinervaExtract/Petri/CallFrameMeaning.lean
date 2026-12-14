import Petri.ClientCallProfile
import Petri.ClientSelection

/-! Canonical generated values and calls interpret the reflected symbolic profile. -/

namespace Petri.CallFrame

open Aeneas Aeneas.Std Result
open minerva.metis.petri

/-- Tags validate the type-erased profile boundary; payloads retain complete generated values. -/
inductive Datum where
  | boolean (value : Bool)
  | index (value : Usize)
  | scalar (value : U64)
  | prepared (value : vave.petri.Prepared)
  | choice (value : vave.petri.Choice)
  | source (value : vav.vector.CapturedView)
  | application (value : vav.vector.ViewApplication)
  | selection (value : vave.petri.Selection)
  | request (value : fusion.Request)
  | owner (value : fusion.Execution)
  | record (value : fusion.Record)
  | content (value : affine.AffineContent)
  | state (value : vave.petri.State)
  | report (value : vave.petri.Report)
  | reference (value : Datum)
  | pair (first second : Datum)
  | absent
  | present (value : Datum)

def optional (encode : α → Datum) : Option α → Datum
  | none => .absent
  | some value => .present (encode value)

abbrev Inputs := List (String × Datum)

def inputValues (prepared : vave.petri.Prepared) (owner : fusion.Execution)
    (commit nextCommit : Bool) : Inputs :=
  [("prepared", .prepared prepared), ("owner", .owner owner),
    ("commit", .boolean commit), ("next_commit", .boolean nextCommit)]

def projectDatum : Datum → Field → Option Datum
  | .reference value, .deref => some value
  | .pair left _, .tuple 0 => some left
  | .pair _ right, .tuple 1 => some right
  | .present value, .named "core::option::Option.Some.0" => some value
  | .prepared value, .named "vave::petri::Prepared.source" => some (.source value.source)
  | .prepared value, .named "vave::petri::Prepared.first_index" => some (.index value.first_index)
  | .prepared value, .named "vave::petri::Prepared.first" => some (.choice value.first)
  | .prepared value, .named "vave::petri::Prepared.then" => some (.choice value.«then»)
  | .choice value, .named "vave::petri::Choice.when_false" => some (.request value.when_false)
  | .choice value, .named "vave::petri::Choice.when_true" => some (.request value.when_true)
  | .selection value, .named "vave::petri::Selection.value" => some (.boolean value.value)
  | _, _ => none

def constructDatum : String → List Datum → Option Datum
  | "vave::petri::Selection", [.index index, .boolean value] => some (.selection ⟨index, value⟩)
  | "vave::petri::State::NotSelected", [] => some (.state .NotSelected)
  | "vave::petri::State::Stopped", [.selection selected, .record first] =>
    some (.state (.Stopped selected first))
  | "vave::petri::State::SelectionRefused", [.selection selected, .record first, .index index] =>
    some (.state (.SelectionRefused selected first index))
  | "vave::petri::State::Continued", [.selection selected, .record first, .selection next, .record tail] =>
    some (.state (.Continued selected first next tail))
  | "vave::petri::Report", [.reference (.prepared source), .boolean commit, .boolean nextCommit, .state state] =>
    some (.report ⟨source, commit, nextCommit, state⟩)
  | "core::option::Option::None", [] => some .absent
  | "core::option::Option::Some", [value] => some (.present value)
  | _, _ => none

mutual
  def decode (inputs : Inputs) (results : List Datum) : Value → Option Datum
    | .input key => (inputs.find? (fun entry => entry.1 == key)).map Prod.snd
    | .result index => results[index]?
    | .usize 0 => some (.index 0#usize)
    | .usize 1 => some (.index 1#usize)
    | .usize _ => none
    | .equal left right => do
      let .scalar left ← decode inputs results left | none
      let .scalar right ← decode inputs results right | none
      pure (.boolean (decide (left = right)))
    | .reference value => do pure (.reference (← decode inputs results value))
    | .tuple values => do
      let [left, right] ← decodeValues inputs results values | none
      pure (.pair left right)
    | .construct label values => do constructDatum label (← decodeValues inputs results values)
    | .project value field => do projectDatum (← decode inputs results value) field
  termination_by value => sizeOf value

  def decodeValues (inputs : Inputs) (results : List Datum) : List Value → Option (List Datum)
    | [] => some []
    | value :: rest => do
      let value ← decode inputs results value
      let rest ← decodeValues inputs results rest
      pure (value :: rest)
  termination_by values => sizeOf values
end

/-- Unknown signatures fail decoding; generated failure and divergence stay inside `Result`. -/
def invoke : String → List Datum → Option (Result Datum)
  | "vave::petri::Choice::select", [.choice choice, .boolean value] =>
    some (do
      let value ← vave.petri.Choice.select choice value
      pure (.request value))
  | "vave::petri::select", [.reference (.source source), .index index] =>
    some (do
      let value ← vave.petri.select source index
      pure (optional .selection value))
  | "vave::petri::Selection::new", [.application application] =>
    some (do
      let value ← vave.petri.Selection.new application
      pure (.selection value))
  | "vave::petri::continuation_index", [.content content] =>
    some (do
      let value ← vave.petri.continuation_index content
      pure (.index value))
  | "minerva::metis::petri::fusion::Execution::execute", [.owner owner, .request request, .boolean commit] =>
    some (do
      let (owner, record) ← fusion.Execution.execute owner request commit
      pure (.pair (.owner owner) (.record record)))
  | "minerva::metis::petri::fusion::Record::retired", [.reference (.record record)] =>
    some (do
      let value ← fusion.Record.retired record
      pure (optional .content value))
  | "minerva::metis::petri::affine::AffineContent::numerator", [.content content] =>
    some (do
      let value ← affine.AffineContent.numerator content
      pure (.scalar value))
  | "minerva::metis::petri::affine::AffineContent::denominator", [.content content] =>
    some (do
      let value ← affine.AffineContent.denominator content
      pure (.scalar value))
  | "vav::vector::CapturedView::apply", [.reference (.source source), .index index] =>
    some (do
      let value ← vav.vector.CapturedView.apply source index
      pure (optional .application value))
  | "vav::vector::ViewApplication::index", [.reference (.application application)] =>
    some (do
      let value ← vav.vector.ViewApplication.impl.index application
      pure (.index value))
  | "vav::vector::ViewApplication::value", [.reference (.application application)] =>
    some (do
      let value ← vav.vector.ViewApplication.impl.value application
      pure (.boolean value))
  | "vave::petri::Prepared::run_state", [.reference (.prepared source), .owner owner,
      .boolean commit, .boolean nextCommit] =>
    some (do
      let (owner, state) ← vave.petri.Prepared.run_state source owner commit nextCommit
      pure (.pair (.owner owner) (.state state)))
  | _, _ => none

def callMeaning (inputs : Inputs) (results : List Datum) (call : Call) : Option (Result Datum) := do
  invoke call.name (← decodeValues inputs results call.arguments)

/-- A call can read only the results preceding it in this same profile. -/
def Calls (inputs : Inputs) (earlier : List Datum) : List Call → List Datum → Prop
  | [], [] => True
  | call :: calls, value :: values =>
    callMeaning inputs earlier call = some (ok value) ∧ Calls inputs (earlier ++ [value]) calls values
  | _, _ => False

def branchValue : Datum → Option Bool
  | .boolean value => some value
  | .absent => some false
  | .present _ => some true
  | _ => none

def gateMeaning (inputs : Inputs) (results : List Datum) (gate : Gate) : Prop :=
  (decode inputs results gate.value).bind branchValue = some gate.some

structure Meaning (inputs : Inputs) (observation : Observation) (returned : Datum) where
  results : List Datum
  calls : Calls inputs [] observation.calls results
  gates : ∀ gate ∈ observation.gates, gateMeaning inputs results gate
  result : decode inputs results observation.returned = some returned

theorem decode_unreturned (inputs : Inputs) (results : List Datum) (index : Nat)
    (outside : results.length ≤ index) : decode inputs results (.result index) = none := by
  simp [decode, List.getElem?_eq_none outside]

theorem Calls.length {inputs : Inputs} {earlier values : List Datum} {calls : List Call}
    (valid : Calls inputs earlier calls values) : values.length = calls.length := by
  induction calls generalizing earlier values with
  | nil => cases values <;> simp_all [Calls]
  | cons call calls ih =>
    cases values with
    | nil => cases valid
    | cons value values => simpa using ih valid.2

theorem Calls.deterministic {inputs : Inputs} {earlier left right : List Datum} {calls : List Call}
    (first : Calls inputs earlier calls left) (second : Calls inputs earlier calls right) : left = right := by
  induction calls generalizing earlier left right with
  | nil => cases left <;> cases right <;> simp_all [Calls]
  | cons call calls ih =>
    cases left with
    | nil => cases first
    | cons left rest =>
      cases right with
      | nil => cases second
      | cons right tail =>
        have equal := Result.ok.inj (Option.some.inj (first.1.symm.trans second.1))
        cases equal
        exact congrArg (List.cons left) (ih first.2 second.2)

theorem Calls.take {inputs : Inputs} {earlier values : List Datum} {calls : List Call}
    (valid : Calls inputs earlier calls values) (count : Nat) :
    Calls inputs earlier (calls.take count) (values.take count) := by
  induction count generalizing earlier calls values with
  | zero => trivial
  | succ count ih =>
    cases calls with
    | nil => cases values <;> simp_all [Calls]
    | cons call calls =>
      cases values with
      | nil => cases valid
      | cons value values => exact ⟨valid.1, ih valid.2⟩

theorem Meaning.branch_agrees {inputs : Inputs} {firstPath secondPath : Observation}
    {firstReturn secondReturn : Datum} (first : Meaning inputs firstPath firstReturn)
    (second : Meaning inputs secondPath secondReturn) (index : Nat) (left right : Bool)
    (sameCalls : firstPath.calls.take (index + 1) = secondPath.calls.take (index + 1))
    (firstGate : ⟨.result index, left⟩ ∈ firstPath.gates)
    (secondGate : ⟨.result index, right⟩ ∈ secondPath.gates) : left = right := by
  have firstCalls := first.calls.take (index + 1)
  rw [sameCalls] at firstCalls
  have equal := firstCalls.deterministic (second.calls.take (index + 1))
  have atIndex := congrArg (fun values => values[index]?) equal
  simp only [List.getElem?_take_of_succ] at atIndex
  have leftGate := first.gates _ firstGate
  have rightGate := second.gates _ secondGate
  simp only [gateMeaning, decode] at leftGate rightGate
  rw [atIndex] at leftGate
  exact Option.some.inj (leftGate.symm.trans rightGate)

theorem Meaning.unique {inputs : Inputs} {observation : Observation} {left right : Datum}
    (first : Meaning inputs observation left) (second : Meaning inputs observation right) : left = right := by
  have values := first.calls.deterministic second.calls
  exact Option.some.inj (first.result.symm.trans (values ▸ second.result))

end Petri.CallFrame

/-- info: 'Petri.CallFrame.decode_unreturned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.decode_unreturned

/-- info: 'Petri.CallFrame.Calls.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.Calls.length

/-- info: 'Petri.CallFrame.Calls.deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.Calls.deterministic

/-- info: 'Petri.CallFrame.Calls.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.Calls.take

/-- info: 'Petri.CallFrame.Meaning.branch_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.Meaning.branch_agrees

/-- info: 'Petri.CallFrame.Meaning.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.Meaning.unique
