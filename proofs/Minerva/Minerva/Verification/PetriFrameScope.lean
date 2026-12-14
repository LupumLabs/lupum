import Minerva.Verification.PetriCallFrameScope

/-!
# Scope preservation in reflected execution frames

Stored values and branch operands use only results already recorded in the
current frame. These laws concern symbolic result availability, not value sorts,
call signatures, native ownership or feasibility of either branch.
-/

namespace Minerva.Verification.PetriCallFrame

open _root_.Petri.CallFrame

mutual
  theorem inScope_mono {small large : Nat} (bound : small ≤ large) (value : Value)
      (valid : inScope small value = true) : inScope large value = true := by
    cases value with
    | input | usize => simp only [inScope]
    | result index =>
      simp only [inScope, decide_eq_true_eq] at valid ⊢
      exact Nat.lt_of_lt_of_le valid bound
    | equal left right =>
      simp only [inScope, Bool.and_eq_true] at valid ⊢
      exact ⟨inScope_mono bound left valid.1, inScope_mono bound right valid.2⟩
    | reference value =>
      simp only [inScope] at valid ⊢
      exact inScope_mono bound value valid
    | project value field =>
      simp only [inScope] at valid ⊢
      exact inScope_mono bound value valid
    | tuple values =>
      simp only [inScope] at valid ⊢
      exact valuesInScope_mono bound values valid
    | construct label values =>
      simp only [inScope] at valid ⊢
      exact valuesInScope_mono bound values valid
  termination_by sizeOf value

  theorem valuesInScope_mono {small large : Nat} (bound : small ≤ large) (values : List Value)
      (valid : valuesInScope small values = true) : valuesInScope large values = true := by
    cases values with
    | nil => simp only [valuesInScope]
    | cons value values =>
      simp only [valuesInScope, Bool.and_eq_true] at valid ⊢
      exact ⟨inScope_mono bound value valid.1, valuesInScope_mono bound values valid.2⟩
  termination_by sizeOf values
end

theorem valuesInScope_iff (size : Nat) (values : List Value) :
    valuesInScope size values = true ↔ ∀ value ∈ values, inScope size value = true := by
  induction values with
  | nil => simp [valuesInScope]
  | cons value values ih => simp [valuesInScope, ih]

structure FrameScoped (frame : Frame) : Prop where
  values : ∀ entry ∈ frame.values, inScope frame.calls.length entry.2 = true
  calls : callsInScope 0 frame.calls = true
  gates : ∀ gate ∈ frame.gates, inScope frame.calls.length gate.value = true

theorem project_scoped {size : Nat} {value projected : Value} {field : Field}
    (valid : inScope size value = true) (actual : project value field = some projected) :
    inScope size projected = true := by
  cases field with
  | deref =>
    cases value <;> simp only [project, Option.some.injEq, reduceCtorEq] at actual
    all_goals subst projected; simp only [inScope] at valid ⊢; exact valid
  | named label =>
    cases value <;> simp only [project, Option.some.injEq] at actual
    all_goals subst projected; simp only [inScope] at valid ⊢ <;> exact valid
  | tuple index =>
    cases value with
    | tuple values =>
      simp only [inScope] at valid
      exact (valuesInScope_iff size values).mp valid projected (List.mem_of_getElem? actual)
    | input | result | usize | equal | reference | construct | project =>
      simp only [project, Option.some.injEq] at actual
      subst projected
      simp only [inScope] at valid ⊢ <;> exact valid

theorem projectFields_scoped {size : Nat} {value projected : Value} {fields : List Field}
    (valid : inScope size value = true) (actual : projectFields value fields = some projected) :
    inScope size projected = true := by
  induction fields generalizing value with
  | nil =>
    simp only [projectFields, Option.some.injEq] at actual
    exact actual ▸ valid
  | cons field fields ih =>
    obtain ⟨next, projected, rest⟩ := Option.bind_eq_some_iff.mp actual
    exact ih (project_scoped valid projected) rest

theorem read_scoped {frame : Frame} {place : Place} {value : Value}
    (valid : FrameScoped frame) (actual : frame.read place = some value) :
    inScope frame.calls.length value = true := by
  unfold Frame.read at actual
  split at actual
  · contradiction
  · obtain ⟨entry, found, projected⟩ := Option.bind_eq_some_iff.mp actual
    exact projectFields_scoped (valid.values entry (List.mem_of_find?_eq_some found)) projected

theorem write_scoped {frame next : Frame} {slot : Nat} {value : Value}
    (valid : FrameScoped frame) (inside : inScope frame.calls.length value = true)
    (actual : frame.write slot value = some next) : FrameScoped next := by
  unfold Frame.write at actual
  split at actual
  · cases Option.some.inj actual
    refine ⟨?_, valid.calls, valid.gates⟩
    intro entry member
    simp only [List.mem_cons, List.mem_filter] at member
    rcases member with rfl | ⟨member, _⟩
    · exact inside
    · exact valid.values entry member
  · contradiction

theorem write_calls {frame next : Frame} {slot : Nat} {value : Value}
    (actual : frame.write slot value = some next) : next.calls = frame.calls := by
  unfold Frame.write at actual
  split at actual
  · cases Option.some.inj actual; rfl
  · contradiction

theorem storage_scoped {frame : Frame} (valid : FrameScoped frame) (slot : Nat) (live : Bool) :
    FrameScoped (frame.storage slot live) := by
  refine ⟨?_, valid.calls, valid.gates⟩
  intro entry member
  exact valid.values entry (List.mem_filter.mp member).1

theorem operand_scoped {frame next : Frame} {operand : Operand} {value : Value}
    (valid : FrameScoped frame) (actual : frame.operand operand = some (value, next)) :
    inScope frame.calls.length value = true ∧ FrameScoped next ∧ next.calls = frame.calls := by
  cases operand with
  | constant constant =>
    cases Option.some.inj actual
    exact ⟨by simp [inScope], valid, rfl⟩
  | copy place =>
    obtain ⟨readValue, read, equal⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    exact ⟨read_scoped valid read, valid, rfl⟩
  | move place =>
    simp only [Frame.operand] at actual
    split at actual
    · contradiction
    · obtain ⟨readValue, read, equal⟩ := Option.bind_eq_some_iff.mp actual
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
      exact ⟨read_scoped valid read, ⟨valid.values, valid.calls, valid.gates⟩, rfl⟩

theorem operands_scoped {frame next : Frame} {operands : List Operand} {values : List Value}
    (valid : FrameScoped frame) (actual : frame.operands operands = some (values, next)) :
    valuesInScope frame.calls.length values = true ∧ FrameScoped next ∧ next.calls = frame.calls := by
  induction operands generalizing frame values with
  | nil =>
    cases Option.some.inj actual
    exact ⟨by simp [valuesInScope], valid, rfl⟩
  | cons operand operands ih =>
    obtain ⟨⟨value, middle⟩, read, restActual⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨⟨rest, final⟩, reads, equal⟩ := Option.bind_eq_some_iff.mp restActual
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    obtain ⟨inside, middleValid, middleCalls⟩ := operand_scoped valid read
    obtain ⟨restInside, finalValid, finalCalls⟩ := ih middleValid reads
    refine ⟨?_, finalValid, finalCalls.trans middleCalls⟩
    simp only [valuesInScope, Bool.and_eq_true]
    exact ⟨inside, middleCalls ▸ restInside⟩

theorem rvalue_scoped {frame next : Frame} {rvalue : Rvalue} {value : Value}
    (valid : FrameScoped frame) (actual : frame.rvalue rvalue = some (value, next)) :
    inScope frame.calls.length value = true ∧ FrameScoped next ∧ next.calls = frame.calls := by
  cases rvalue with
  | use operand => exact operand_scoped valid actual
  | reference place =>
    obtain ⟨readValue, read, equal⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    exact ⟨by simpa only [inScope] using read_scoped valid read, valid, rfl⟩
  | equal left right =>
    obtain ⟨⟨leftValue, middle⟩, leftRead, rest⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨⟨rightValue, final⟩, rightRead, equal⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    obtain ⟨leftInside, middleValid, middleCalls⟩ := operand_scoped valid leftRead
    obtain ⟨rightInside, finalValid, finalCalls⟩ := operand_scoped middleValid rightRead
    refine ⟨?_, finalValid, finalCalls.trans middleCalls⟩
    simp only [inScope, Bool.and_eq_true]
    exact ⟨leftInside, middleCalls ▸ rightInside⟩
  | tuple operands =>
    obtain ⟨⟨values, final⟩, reads, equal⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    obtain ⟨inside, finalValid, finalCalls⟩ := operands_scoped valid reads
    exact ⟨by simpa only [inScope] using inside, finalValid, finalCalls⟩
  | construct label operands =>
    obtain ⟨⟨values, final⟩, reads, equal⟩ := Option.bind_eq_some_iff.mp actual
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
    obtain ⟨inside, finalValid, finalCalls⟩ := operands_scoped valid reads
    exact ⟨by simpa only [inScope] using inside, finalValid, finalCalls⟩

theorem assign_scoped {frame next : Frame} {slot : Nat} {value : Rvalue}
    (valid : FrameScoped frame) (actual : frame.assign slot value = some next) : FrameScoped next := by
  obtain ⟨⟨value, middle⟩, evaluated, written⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨inside, middleValid, middleCalls⟩ := rvalue_scoped valid evaluated
  exact write_scoped middleValid (middleCalls.symm ▸ inside) written

theorem callsInScope_append (size : Nat) (left right : List Call) :
    callsInScope size (left ++ right) =
      (callsInScope size left && callsInScope (size + left.length) right) := by
  induction left generalizing size with
  | nil => simp [callsInScope]
  | cons call calls ih =>
    simp only [List.cons_append, callsInScope, ih, List.length_cons, Bool.and_assoc]
    rw [show size + 1 + calls.length = size + (calls.length + 1) by omega]

theorem appendCall_scoped {frame : Frame} (valid : FrameScoped frame) (call : Call)
    (arguments : valuesInScope frame.calls.length call.arguments = true) :
    FrameScoped { frame with calls := frame.calls ++ [call] } := by
  have grows : frame.calls.length ≤ (frame.calls ++ [call]).length := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro entry member
    exact inScope_mono grows entry.2 (valid.values entry member)
  · simp only [callsInScope_append, valid.calls, Nat.zero_add, callsInScope, arguments, Bool.and_self]
  · intro gate member
    exact inScope_mono grows gate.value (valid.gates gate member)

theorem call_scoped {frame next : Frame} {label : String} {arguments : List Operand} {destination : Nat}
    (valid : FrameScoped frame) (actual : frame.call label arguments destination = some next) :
    FrameScoped next := by
  obtain ⟨⟨values, middle⟩, evaluated, written⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨inside, middleValid, middleCalls⟩ := operands_scoped valid evaluated
  apply write_scoped (appendCall_scoped middleValid ⟨label, values⟩ (middleCalls.symm ▸ inside)) ?_ written
  simp [inScope]

theorem gated_scoped {frame : Frame} (valid : FrameScoped frame) (value : Value) (some : Bool)
    (inside : inScope frame.calls.length value = true) : FrameScoped (frame.gated value some) := by
  refine ⟨valid.values, valid.calls, ?_⟩
  intro gate member
  simp only [Frame.gated, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact valid.gates gate member
  · exact inside

theorem finish_scoped {frame : Frame} {observation : Observation}
    (valid : FrameScoped frame) (actual : frame.finish = some observation) :
    observationInScope 0 observation = true := by
  obtain ⟨value, read, equal⟩ := Option.bind_eq_some_iff.mp actual
  cases Option.some.inj equal
  simp only [observationInScope, Nat.zero_add, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨valid.calls, valid.gates⟩, read_scoped valid read⟩

theorem initial_scoped : FrameScoped initial := by
  constructor <;> simp [initial, inScope, callsInScope]

end Minerva.Verification.PetriCallFrame

/-- info: 'Minerva.Verification.PetriCallFrame.inScope_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.inScope_mono
/-- info: 'Minerva.Verification.PetriCallFrame.valuesInScope_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.valuesInScope_mono
/-- info: 'Minerva.Verification.PetriCallFrame.valuesInScope_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.valuesInScope_iff
/-- info: 'Minerva.Verification.PetriCallFrame.project_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.project_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.projectFields_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.projectFields_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.read_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.read_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.write_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.write_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.write_calls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.write_calls
/-- info: 'Minerva.Verification.PetriCallFrame.storage_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.storage_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.operand_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.operand_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.operands_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.operands_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.rvalue_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.rvalue_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.assign_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.assign_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.callsInScope_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.callsInScope_append
/-- info: 'Minerva.Verification.PetriCallFrame.appendCall_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.appendCall_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.call_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.call_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.gated_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.gated_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.finish_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.finish_scoped
/-- info: 'Minerva.Verification.PetriCallFrame.initial_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriCallFrame.initial_scoped
