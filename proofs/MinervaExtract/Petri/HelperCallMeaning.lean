import Petri.CallFrameMeaning

/-! Canonical helper returns admit the corresponding reflected instruction frames. -/

namespace Petri.CallFrame

open Aeneas Aeneas.Std Result
open minerva.metis.petri

inductive Helper where
  | choose (choice : vave.petri.Choice) (value : Bool)
  | index (content : affine.AffineContent)
  | selection (application : vav.vector.ViewApplication)
  | select (source : vav.vector.CapturedView) (index : Usize)

def Helper.name : Helper → String
  | .choose _ _ => client ++ "Choice::select"
  | .index _ => client ++ "continuation_index"
  | .selection _ => client ++ "Selection::new"
  | .select _ _ => client ++ "select"

def Helper.arguments : Helper → List Datum
  | .choose choice value => [.choice choice, .boolean value]
  | .index content => [.content content]
  | .selection application => [.application application]
  | .select source position => [.reference (.source source), .index position]

def Helper.inputs : Helper → Inputs
  | .choose choice value => [("choice", .choice choice), ("value", .boolean value)]
  | .index content => [("retired", .content content)]
  | .selection application => [("application", .application application)]
  | .select source position => [("source", .source source), ("index", .index position)]

def Helper.code : Helper → Code
  | .choose _ _ => Reflected.choose
  | .index _ => Reflected.index
  | .selection _ => Reflected.selection
  | .select _ _ => Reflected.select

def Helper.initial : Helper → Frame
  | .choose _ _ => CallFrame.inputs [.input "choice", .input "value"]
  | .index _ => CallFrame.inputs [.input "retired"]
  | .selection _ => CallFrame.inputs [.input "application"]
  | .select _ _ => CallFrame.inputs [.reference (.input "source"), .input "index"]

/-- Each callee binds its arguments afresh and starts with no returned call values. -/
structure HelperFrame (helper : Helper) (returned : Datum) where
  observation : Observation
  execution : Executes helper.code helper.initial observation
  meaning : Meaning helper.inputs observation returned

def choiceFrame (choice : vave.petri.Choice) (value : Bool) :
    HelperFrame (.choose choice value) (.request (Client.choose choice value)) := by
  cases value
  · refine ⟨choicePaths[0], (choice_executes_iff _).mpr (by simp [choicePaths]), ⟨[], ?_, ?_, ?_⟩⟩
    · trivial
    · simp [Helper.inputs, choicePaths, gateMeaning, decode, branchValue]
    · simp [Helper.inputs, choicePaths, client, decode, projectDatum, Client.choose]
  · refine ⟨choicePaths[1], (choice_executes_iff _).mpr (by simp [choicePaths]), ⟨[], ?_, ?_, ?_⟩⟩
    · trivial
    · simp [Helper.inputs, choicePaths, gateMeaning, decode, branchValue]
    · simp [Helper.inputs, choicePaths, client, decode, projectDatum, Client.choose]

def indexFrame (content : affine.AffineContent) :
    HelperFrame (.index content) (.index (Client.continuationIndex content)) := by
  let values : List Datum := [.scalar content.fraction.numerator, .scalar content.fraction.denominator]
  have calls : Calls (Helper.index content).inputs [] contentCalls values := by
    simp [Helper.inputs, contentCalls, values, Calls, callMeaning, decode, decodeValues, invoke,
      affine.AffineContent.numerator, affine.AffineContent.denominator, affine.rational.Positive.get]
    exact ⟨rfl, rfl⟩
  by_cases equal : content.fraction.numerator = content.fraction.denominator
  · refine ⟨indexPaths[1], ?_, ⟨values, calls, ?_, ?_⟩⟩
    · exact (normalize_iff _ _ _ helpers_normalize.2.1 _).mp (by simp [indexPaths])
    · simp [indexPaths, values, gateMeaning, decode, branchValue, equal]
    · simp [indexPaths, decode, Client.continuationIndex, equal]
  · refine ⟨indexPaths[0], ?_, ⟨values, calls, ?_, ?_⟩⟩
    · exact (normalize_iff _ _ _ helpers_normalize.2.1 _).mp (by simp [indexPaths])
    · simp [indexPaths, values, gateMeaning, decode, branchValue, equal]
    · simp [indexPaths, decode, Client.continuationIndex, equal]

def selectedApplication (application : vav.vector.ViewApplication) : vave.petri.Selection :=
  ⟨application.index, application.value⟩

def selectionFrame (application : vav.vector.ViewApplication) :
    HelperFrame (.selection application) (.selection (selectedApplication application)) := by
  refine ⟨selectionPaths[0], ?_, ⟨[.index application.index, .boolean application.value], ?_, ?_, ?_⟩⟩
  · exact (normalize_iff _ _ _ helpers_normalize.2.2.1 _).mp (by simp [selectionPaths])
  · simp [selectionPaths, Helper.inputs, Calls, callMeaning, decode, decodeValues, invoke,
      vav.vector.ViewApplication.impl.index, vav.vector.ViewApplication.impl.value]
    exact ⟨rfl, rfl⟩
  · simp [selectionPaths]
  · simp [selectionPaths, Helper.inputs, client, decode, decodeValues, constructDatum, selectedApplication]

def selectFrame (source : vav.vector.CapturedView) (index : Usize)
    (application : Option vav.vector.ViewApplication)
    (applied : vav.vector.CapturedView.apply source index = ok application) :
    HelperFrame (.select source index) (optional (fun value => .selection (selectedApplication value)) application) := by
  cases application with
  | none =>
    refine ⟨selectPaths[0], ?_, ⟨[.absent], ?_, ?_, ?_⟩⟩
    · exact (normalize_iff _ _ _ helpers_normalize.2.2.2 _).mp (by simp [selectPaths])
    · simp [selectPaths, Helper.inputs, applyCall, Calls, callMeaning, decode, decodeValues,
        invoke, applied, optional]
      rfl
    · simp [selectPaths, gateMeaning, decode, branchValue]
    · simp [selectPaths, decode, decodeValues, constructDatum, optional]
  | some application =>
    refine ⟨selectPaths[1], ?_, ⟨[.present (.application application),
      .selection (selectedApplication application)], ?_, ?_, ?_⟩⟩
    · exact (normalize_iff _ _ _ helpers_normalize.2.2.2 _).mp (by simp [selectPaths])
    · simp [selectPaths, Helper.inputs, applyCall, payload, client, Calls, callMeaning,
        decode, decodeValues, projectDatum, invoke, applied, optional,
        vave.petri.Selection.new, vav.vector.ViewApplication.impl.index,
        vav.vector.ViewApplication.impl.value, selectedApplication]
      exact ⟨rfl, rfl⟩
    · simp [selectPaths, gateMeaning, decode, branchValue]
    · simp [selectPaths, decode, decodeValues, constructDatum, optional]

/-- Only the four reflected local declarations can create a helper frame. -/
def Helper.decode : String → List Datum → Option Helper
  | "vave::petri::Choice::select", [.choice choice, .boolean value] => some (.choose choice value)
  | "vave::petri::continuation_index", [.content content] => some (.index content)
  | "vave::petri::Selection::new", [.application application] => some (.selection application)
  | "vave::petri::select", [.reference (.source source), .index position] => some (.select source position)
  | _, _ => none

def Helper.rank : Helper → Nat
  | .select _ _ => 1
  | .choose _ _ | .index _ | .selection _ => 0

theorem Helper.decode_self (helper : Helper) : Helper.decode helper.name helper.arguments = some helper := by
  cases helper <;> rfl

theorem Helper.decode_fields (label : String) (arguments : List Datum) (helper : Helper)
    (decoded : Helper.decode label arguments = some helper) :
    helper.name = label ∧ helper.arguments = arguments := by
  unfold Helper.decode at decoded
  split at decoded <;> cases decoded <;> exact ⟨rfl, rfl⟩

def Helper.frame (helper : Helper) (returned : Datum)
    (actual : invoke helper.name helper.arguments = some (ok returned)) : HelperFrame helper returned := by
  cases helper with
  | choose choice value =>
    simp only [Helper.name, Helper.arguments, client, invoke, Client.choose_eq, bind_tc_ok] at actual
    change some (ok (.request (Client.choose choice value))) = some (ok returned) at actual
    cases Result.ok.inj (Option.some.inj actual)
    exact choiceFrame choice value
  | index content =>
    simp only [Helper.name, Helper.arguments, client, invoke, Client.continuation_index_eq, bind_tc_ok] at actual
    change some (ok (.index (Client.continuationIndex content))) = some (ok returned) at actual
    cases Result.ok.inj (Option.some.inj actual)
    exact indexFrame content
  | selection application =>
    simp only [Helper.name, Helper.arguments, client, invoke, vave.petri.Selection.new,
      vav.vector.ViewApplication.impl.index, vav.vector.ViewApplication.impl.value] at actual
    change some (ok (.selection (selectedApplication application))) = some (ok returned) at actual
    cases Result.ok.inj (Option.some.inj actual)
    exact selectionFrame application
  | select source position =>
    simp [Helper.name, Helper.arguments, client, invoke] at actual
    cases applied : vav.vector.CapturedView.apply source position with
    | fail error =>
      simp [vave.petri.select, applied] at actual
      change fail error = ok returned at actual
      cases actual
    | div =>
      simp [vave.petri.select, applied] at actual
      change div = ok returned at actual
      cases actual
    | ok application =>
      cases application with
      | none =>
        simp only [vave.petri.select, applied, bind_tc_ok] at actual
        change ok .absent = ok returned at actual
        cases Result.ok.inj actual
        exact selectFrame source position none applied
      | some application =>
        simp only [vave.petri.select, applied,
          vave.petri.Selection.new, vav.vector.ViewApplication.impl.index,
          vav.vector.ViewApplication.impl.value, bind_tc_ok] at actual
        change ok (.present (.selection (selectedApplication application))) = ok returned at actual
        cases Result.ok.inj actual
        exact selectFrame source position (some application) applied

def Helper.paths : Helper → List Observation
  | .choose _ _ => choicePaths
  | .index _ => indexPaths
  | .selection _ => selectionPaths
  | .select _ _ => selectPaths

theorem Helper.normalizes (helper : Helper) :
    normalize helper.code helper.initial = some helper.paths := by
  cases helper with
  | choose => exact helpers_normalize.1
  | index => exact helpers_normalize.2.1
  | selection => exact helpers_normalize.2.2.1
  | select => exact helpers_normalize.2.2.2

theorem HelperFrame.path {helper : Helper} {returned : Datum} (frame : HelperFrame helper returned) :
    frame.observation ∈ helper.paths :=
  (normalize_iff _ _ _ helper.normalizes _).mpr frame.execution

def Helper.rankFor : String → Option Nat
  | "vave::petri::select" => some 1
  | "vave::petri::Choice::select" | "vave::petri::continuation_index" | "vave::petri::Selection::new" => some 0
  | _ => none

theorem Helper.rankFor_name (helper : Helper) : Helper.rankFor helper.name = some helper.rank := by
  cases helper <;> rfl

theorem Helper.paths_descend (helper : Helper) :
    helper.paths.all (fun observation => observation.calls.all (fun call =>
      match Helper.rankFor call.name with
      | none => true
      | some rank => decide (rank < helper.rank))) = true := by
  cases helper <;> rfl

theorem HelperFrame.child_rank {helper : Helper} {returned : Datum} (frame : HelperFrame helper returned)
    (call : Call) (member : call ∈ frame.observation.calls) (arguments : List Datum) (child : Helper)
    (decoded : Helper.decode call.name arguments = some child) : child.rank < helper.rank := by
  have descends := List.all_eq_true.mp (List.all_eq_true.mp helper.paths_descend _ frame.path) _ member
  rw [← (Helper.decode_fields _ _ _ decoded).1, Helper.rankFor_name] at descends
  exact of_decide_eq_true descends

theorem Helper.paths_pure (helper : Helper) :
    helper.paths.all (fun observation => observation.calls.all (fun call => call.name != execute)) = true := by
  cases helper <;> rfl

theorem HelperFrame.no_primitive {helper : Helper} {returned : Datum} (frame : HelperFrame helper returned)
    (call : Call) (member : call ∈ frame.observation.calls) : call.name ≠ execute := by
  have pure := List.all_eq_true.mp (List.all_eq_true.mp helper.paths_pure _ frame.path) _ member
  simpa using pure

end Petri.CallFrame

/-- info: 'Petri.CallFrame.Helper.decode_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.Helper.decode_self

/-- info: 'Petri.CallFrame.Helper.decode_fields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.Helper.decode_fields

/-- info: 'Petri.CallFrame.Helper.normalizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.Helper.normalizes

/-- info: 'Petri.CallFrame.HelperFrame.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.HelperFrame.path

/-- info: 'Petri.CallFrame.Helper.rankFor_name' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.Helper.rankFor_name

/-- info: 'Petri.CallFrame.Helper.paths_descend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.Helper.paths_descend

/-- info: 'Petri.CallFrame.HelperFrame.child_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.HelperFrame.child_rank

/-- info: 'Petri.CallFrame.Helper.paths_pure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.Helper.paths_pure

/-- info: 'Petri.CallFrame.HelperFrame.no_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.HelperFrame.no_primitive

/-- info: 'Petri.CallFrame.choiceFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.choiceFrame

/-- info: 'Petri.CallFrame.indexFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.indexFrame

/-- info: 'Petri.CallFrame.selectionFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.selectionFrame

/-- info: 'Petri.CallFrame.selectFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.selectFrame

/-- info: 'Petri.CallFrame.Helper.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.Helper.frame
