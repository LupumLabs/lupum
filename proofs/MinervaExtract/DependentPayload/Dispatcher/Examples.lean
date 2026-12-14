import DependentPayload.Dispatcher.Bounds
import DependentPayload.Dispatcher.Execution

namespace DependentPayload.Dispatcher.Examples

open Aeneas Aeneas.Std Result dependent_dispatcher

def captures (value : Bool) : Slice Bool := ⟨[value], by simp; scalar_tac⟩

def guarded : dependent_dispatcher.Source :=
  .Branch (.Choose (.Literal true) (.Parameter 1#usize) (.Literal false))
    (.Collect .One) (.Collect .Two)

def simplified : dependent_dispatcher.Source :=
  .Branch (.Parameter 1#usize) (.Collect .One) (.Collect .Two)

theorem guarded_admitted (value : Bool) :
    Program.new guarded (captures value) 7#usize = ok (.Ok ⟨guarded, captures value⟩, 0#usize) := by
  rw [new_exact]
  rfl

theorem simplified_admitted (value : Bool) :
    Program.new simplified (captures value) 7#usize = ok (.Ok ⟨simplified, captures value⟩, 3#usize) := by
  rw [new_exact]
  rfl

theorem guarded_rewrite (value head : Bool) (capacity work : Usize) :
    Program.run ⟨guarded, captures value⟩ head capacity work =
      Program.run ⟨simplified, captures value⟩ head capacity work := by
  apply rewrite_execution (formed (guarded_admitted value)) (formed (simplified_admitted value)) rfl
  exact .single (.condition _ _ (.yes _ _))

theorem caller_selects_capture (value head : Bool) :
    dependent_dispatcher.run guarded head (captures value) 5#usize 7#usize 6#usize =
      ok (.Ok ⟨if value then .One else .Two, Collection.vector (if value then .One else .Two)⟩,
        0#usize, 1#usize) := by
  rw [run_exact]
  cases value <;> rfl

theorem simplified_selects_capture (value head : Bool) :
    dependent_dispatcher.run simplified head (captures value) 5#usize 7#usize 6#usize =
      ok (.Ok ⟨if value then .One else .Two, Collection.vector (if value then .One else .Two)⟩,
        3#usize, 1#usize) := by
  rw [run_exact]
  cases value <;> rfl

/-- Execution equality does not erase construction costs from the complete caller. -/
theorem admission_cost_observed (value head : Bool) :
    dependent_dispatcher.run guarded head (captures value) 5#usize 7#usize 6#usize ≠
      dependent_dispatcher.run simplified head (captures value) 5#usize 7#usize 6#usize := by
  rw [caller_selects_capture, simplified_selects_capture]
  intro h
  have := congrArg (fun r => match r with | .ok (_, validation, _) => validation.val | _ => 0) h
  contradiction

def invalidUnselected : dependent_dispatcher.Source :=
  .Branch (.Literal true) (.Collect .Zero)
    (.Branch (.Parameter 1#usize) (.Collect .One) (.Collect .Two))

theorem invalid_unselected_refused (head : Bool) :
    dependent_dispatcher.run invalidUnselected head ⟨[], by simp⟩ 5#usize 10#usize 6#usize =
      ok (.Err (.Admission .Parameter), 5#usize, 6#usize) := by
  rw [run_exact]
  rfl

theorem insufficient_admission_work (head value : Bool) :
    dependent_dispatcher.run simplified head (captures value) 5#usize 3#usize 6#usize =
      ok (.Err (.Admission .Work), 0#usize, 6#usize) := by
  rw [run_exact]
  rfl

theorem collection_capacity_precedes_work (head value : Bool) :
    dependent_dispatcher.run simplified head (captures value) 4#usize 4#usize 0#usize =
      ok (.Err (.Collection .Capacity), 0#usize, 0#usize) := by
  rw [run_exact]
  cases value <;> rfl

theorem collection_work_refused (head value : Bool) :
    dependent_dispatcher.run simplified head (captures value) 5#usize 4#usize 4#usize =
      ok (.Err (.Collection .Work), 0#usize, 4#usize) := by
  rw [run_exact]
  cases value <;> rfl

end DependentPayload.Dispatcher.Examples

/-- info: 'DependentPayload.Dispatcher.Examples.captures' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.captures

/-- info: 'DependentPayload.Dispatcher.Examples.guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.guarded

/-- info: 'DependentPayload.Dispatcher.Examples.simplified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.simplified

/-- info: 'DependentPayload.Dispatcher.Examples.guarded_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.guarded_admitted

/-- info: 'DependentPayload.Dispatcher.Examples.simplified_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.simplified_admitted

/-- info: 'DependentPayload.Dispatcher.Examples.guarded_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.guarded_rewrite

/-- info: 'DependentPayload.Dispatcher.Examples.caller_selects_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.caller_selects_capture

/-- info: 'DependentPayload.Dispatcher.Examples.simplified_selects_capture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.simplified_selects_capture

/-- info: 'DependentPayload.Dispatcher.Examples.admission_cost_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.admission_cost_observed

/-- info: 'DependentPayload.Dispatcher.Examples.invalidUnselected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.invalidUnselected

/-- info: 'DependentPayload.Dispatcher.Examples.invalid_unselected_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.invalid_unselected_refused

/-- info: 'DependentPayload.Dispatcher.Examples.insufficient_admission_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.insufficient_admission_work

/-- info: 'DependentPayload.Dispatcher.Examples.collection_capacity_precedes_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.collection_capacity_precedes_work

/-- info: 'DependentPayload.Dispatcher.Examples.collection_work_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Dispatcher.Examples.collection_work_refused
