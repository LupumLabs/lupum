import Desc.Vave.PetriCallProfile

/-! Kernel normalization of the reflected production instructions. -/

namespace Petri.CallFrame

def client : String := "vave::petri::"
def execute : String := "minerva::metis::petri::fusion::Execution::execute"
def retired : String := "minerva::metis::petri::fusion::Record::retired"

def member (name : String) : Value :=
  .project (.input "prepared") (.named (client ++ "Prepared." ++ name))

def payload (call : Nat) : Value :=
  .project (.result call) (.named "core::option::Option.Some.0")

def coordinate (call index : Nat) : Value := .project (.result call) (.tuple index)

def selectionValue (call : Nat) : Value :=
  .project (payload call) (.named (client ++ "Selection.value"))

def bodyCalls : List Call := [
  ⟨client ++ "select", [.reference (member "source"), member "first_index"]⟩,
  ⟨client ++ "Choice::select", [member "first", selectionValue 0]⟩,
  ⟨execute, [.input "owner", .result 1, .input "commit"]⟩,
  ⟨retired, [.reference (coordinate 2 1)]⟩,
  ⟨client ++ "continuation_index", [payload 3]⟩,
  ⟨client ++ "select", [.reference (member "source"), .result 4]⟩,
  ⟨client ++ "Choice::select", [member "then", selectionValue 5]⟩,
  ⟨execute, [coordinate 2 0, .result 6, .input "next_commit"]⟩]

def returned (owner : Value) (state : String) (fields : List Value) : Value :=
  .tuple [owner, .construct (client ++ "State::" ++ state) fields]

def bodyPaths : List Observation := [
  ⟨[⟨.result 0, false⟩], bodyCalls.take 1, returned (.input "owner") "NotSelected" []⟩,
  ⟨[⟨.result 0, true⟩, ⟨.result 3, false⟩], bodyCalls.take 4,
    returned (coordinate 2 0) "Stopped" [payload 0, coordinate 2 1]⟩,
  ⟨[⟨.result 0, true⟩, ⟨.result 3, true⟩, ⟨.result 5, false⟩], bodyCalls.take 6,
    returned (coordinate 2 0) "SelectionRefused" [payload 0, coordinate 2 1, .result 4]⟩,
  ⟨[⟨.result 0, true⟩, ⟨.result 3, true⟩, ⟨.result 5, true⟩], bodyCalls,
    returned (coordinate 7 0) "Continued" [payload 0, coordinate 2 1, payload 5, coordinate 7 1]⟩]

def wrapperPaths : List Observation := [⟨[],
  [⟨client ++ "Prepared::run_state",
    [.reference (.input "prepared"), .input "owner", .input "commit", .input "next_commit"]⟩],
  .tuple [coordinate 0 0, .construct (client ++ "Report")
    [.reference (.input "prepared"), .input "commit", .input "next_commit", coordinate 0 1]]⟩]

def inputs (values : List Value) : Frame :=
  { values := (List.range' 1 values.length).zip values, live := List.range' 1 values.length }

def choicePaths : List Observation := [
  ⟨[⟨.input "value", false⟩], [],
    .project (.input "choice") (.named (client ++ "Choice.when_false"))⟩,
  ⟨[⟨.input "value", true⟩], [],
    .project (.input "choice") (.named (client ++ "Choice.when_true"))⟩]

def contentCalls : List Call := [
  ⟨"minerva::metis::petri::affine::AffineContent::numerator", [.input "retired"]⟩,
  ⟨"minerva::metis::petri::affine::AffineContent::denominator", [.input "retired"]⟩]

def indexPaths : List Observation := [
  ⟨[⟨.equal (.result 0) (.result 1), false⟩], contentCalls, .usize 0⟩,
  ⟨[⟨.equal (.result 0) (.result 1), true⟩], contentCalls, .usize 1⟩]

def selectionPaths : List Observation := [⟨[], [
  ⟨"vav::vector::ViewApplication::index", [.reference (.input "application")]⟩,
  ⟨"vav::vector::ViewApplication::value", [.reference (.input "application")]⟩],
  .construct (client ++ "Selection") [.result 0, .result 1]⟩]

def applyCall : Call :=
  ⟨"vav::vector::CapturedView::apply", [.reference (.input "source"), .input "index"]⟩

def selectPaths : List Observation := [
  ⟨[⟨.result 0, false⟩], [applyCall], .construct "core::option::Option::None" []⟩,
  ⟨[⟨.result 0, true⟩], [applyCall, ⟨client ++ "Selection::new", [payload 0]⟩],
    .construct "core::option::Option::Some" [.result 1]⟩]

set_option maxRecDepth 4096 in
theorem body_normalizes : normalize Reflected.body initial = some bodyPaths := by rfl

set_option maxRecDepth 4096 in
theorem wrapper_normalizes : normalize Reflected.wrapper initial = some wrapperPaths := by rfl

theorem helpers_normalize :
    normalize Reflected.choose (inputs [.input "choice", .input "value"]) = some choicePaths ∧
    normalize Reflected.index (inputs [.input "retired"]) = some indexPaths ∧
    normalize Reflected.selection (inputs [.input "application"]) = some selectionPaths ∧
    normalize Reflected.select (inputs [.reference (.input "source"), .input "index"]) =
      some selectPaths := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem body_executes_iff (observation : Observation) :
    Executes Reflected.body initial observation ↔ observation ∈ bodyPaths :=
  (normalize_iff _ _ _ body_normalizes observation).symm

theorem wrapper_executes_iff (observation : Observation) :
    Executes Reflected.wrapper initial observation ↔ observation ∈ wrapperPaths :=
  (normalize_iff _ _ _ wrapper_normalizes observation).symm

theorem choice_executes_iff (observation : Observation) :
    Executes Reflected.choose (inputs [.input "choice", .input "value"]) observation ↔
      observation ∈ choicePaths :=
  (normalize_iff _ _ _ helpers_normalize.1 observation).symm

def primitiveCount (observation : Observation) : Nat :=
  (observation.calls.filter (fun call => call.name == execute)).length

theorem body_primitive_counts : bodyPaths.map primitiveCount = [0, 1, 1, 2] := by rfl

theorem body_primitive_bound (observation : Observation)
    (run : Executes Reflected.body initial observation) : primitiveCount observation ≤ 2 := by
  have member := body_executes_iff observation |>.mp run
  simp only [bodyPaths, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide

end Petri.CallFrame

/-- info: 'Petri.CallFrame.body_normalizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.body_normalizes

/-- info: 'Petri.CallFrame.wrapper_normalizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.wrapper_normalizes

/-- info: 'Petri.CallFrame.helpers_normalize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.helpers_normalize

/-- info: 'Petri.CallFrame.body_executes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.body_executes_iff

/-- info: 'Petri.CallFrame.wrapper_executes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.wrapper_executes_iff

/-- info: 'Petri.CallFrame.choice_executes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.choice_executes_iff

/-- info: 'Petri.CallFrame.body_primitive_counts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.body_primitive_counts

/-- info: 'Petri.CallFrame.body_primitive_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.body_primitive_bound
