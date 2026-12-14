import Petri.HelperCallMeaning

/-! Helper expansion preserves caller bindings and gives every callee a fresh result scope. -/

namespace Petri.CallFrame

open Aeneas Aeneas.Std Result
open minerva.metis.petri

mutual
  inductive CallTree : String → List Datum → Datum → Type where
    | boundary {label : String} {arguments : List Datum} {returned : Datum}
        (actual : invoke label arguments = some (ok returned))
        (outside : Helper.decode label arguments = none) : CallTree label arguments returned
    | helper {label : String} {arguments : List Datum} {returned : Datum}
        (helper : Helper) (recognized : Helper.decode label arguments = some helper)
        (actual : invoke label arguments = some (ok returned))
        (frame : HelperFrame helper returned)
        (children : ExpandedCalls helper.inputs [] frame.observation.calls frame.meaning.results) :
        CallTree label arguments returned

  inductive ExpandedCalls : Inputs → List Datum → List Call → List Datum → Type where
    | nil (inputs : Inputs) (earlier : List Datum) : ExpandedCalls inputs earlier [] []
    | cons {inputs : Inputs} {earlier values : List Datum} {call : Call} {calls : List Call} {value : Datum}
        (arguments : List Datum) (decoded : decodeValues inputs earlier call.arguments = some arguments)
        (tree : CallTree call.name arguments value)
        (tail : ExpandedCalls inputs (earlier ++ [value]) calls values) :
        ExpandedCalls inputs earlier (call :: calls) (value :: values)
end

theorem CallTree.actual {label : String} {arguments : List Datum} {returned : Datum}
    (tree : CallTree label arguments returned) : invoke label arguments = some (ok returned) := by
  cases tree with
  | boundary actual => exact actual
  | helper _ _ actual => exact actual

theorem ExpandedCalls.valid {inputs : Inputs} {earlier values : List Datum} {calls : List Call}
    (expanded : ExpandedCalls inputs earlier calls values) : Calls inputs earlier calls values := by
  induction calls generalizing inputs earlier values with
  | nil => cases expanded; trivial
  | cons call calls ih =>
    cases expanded with
    | cons arguments decoded tree tail =>
      exact ⟨by simp [callMeaning, decoded, tree.actual], ih tail⟩

/-- The strict rank of registered helper calls bounds expansion without a runtime fuel assumption. -/
theorem ExpandedCalls.supported (ceiling : Nat) {inputs : Inputs} {earlier values : List Datum}
    {calls : List Call} (valid : Calls inputs earlier calls values)
    (ranks : ∀ call ∈ calls, ∀ arguments helper,
      Helper.decode call.name arguments = some helper → helper.rank < ceiling) :
    Nonempty (ExpandedCalls inputs earlier calls values) := by
  induction ceiling using Nat.strong_induction_on generalizing inputs earlier values calls with
  | h ceiling ih =>
    induction calls generalizing earlier values with
    | nil =>
      cases values with
      | nil => exact ⟨.nil inputs earlier⟩
      | cons => cases valid
    | cons call calls tailIH =>
      cases values with
      | nil => cases valid
      | cons value values =>
        obtain ⟨tail⟩ := tailIH valid.2 (fun next member => ranks next (List.mem_cons_of_mem _ member))
        cases decoded : decodeValues inputs earlier call.arguments with
        | none =>
          have actual := valid.1
          simp [callMeaning, decoded] at actual
        | some arguments =>
          have actual : invoke call.name arguments = some (ok value) := by
            simpa [callMeaning, decoded] using valid.1
          cases recognized : Helper.decode call.name arguments with
          | none => exact ⟨.cons arguments decoded (.boundary actual recognized) tail⟩
          | some helper =>
            have fields := Helper.decode_fields _ _ _ recognized
            let frame := helper.frame value (by rw [fields.1, fields.2]; exact actual)
            obtain ⟨children⟩ := ih helper.rank (ranks call (by simp) arguments helper recognized)
              frame.meaning.calls (fun child member arguments nested decoded =>
                frame.child_rank child member arguments nested decoded)
            exact ⟨.cons arguments decoded (.helper helper recognized actual frame children) tail⟩

theorem Calls.expand {inputs : Inputs} {earlier values : List Datum} {calls : List Call}
    (valid : Calls inputs earlier calls values) : Nonempty (ExpandedCalls inputs earlier calls values) := by
  apply ExpandedCalls.supported 2 valid
  intro call member arguments helper decoded
  cases helper <;> simp [Helper.rank]

abbrev PrimitiveEntry := List Nat × (fusion.Execution × fusion.Record)

def primitiveEntry (path : List Nat) (label : String) (returned : Datum) : List PrimitiveEntry :=
  if label == execute then
    match returned with
    | .pair (.owner owner) (.record record) => [(path, owner, record)]
    | _ => []
  else []

def directEntries (path : List Nat) (ordinal : Nat) : List Call → List Datum → List PrimitiveEntry
  | call :: calls, value :: values =>
    primitiveEntry (path ++ [ordinal]) call.name value ++ directEntries path (ordinal + 1) calls values
  | _, _ => []

/- Paths namespace occurrences; symbolic result indices remain local to each frame. -/
mutual
  def CallTree.entries {label : String} {arguments : List Datum} {returned : Datum}
      (tree : CallTree label arguments returned) (path : List Nat) : List PrimitiveEntry :=
    match tree with
    | .boundary _ _ => primitiveEntry path label returned
    | .helper _ _ _ _ children => primitiveEntry path label returned ++ children.entries path 0

  def ExpandedCalls.entries {inputs : Inputs} {earlier values : List Datum} {calls : List Call}
      (expanded : ExpandedCalls inputs earlier calls values) (path : List Nat) (ordinal : Nat) : List PrimitiveEntry :=
    match expanded with
    | .nil _ _ => []
    | .cons _ _ tree tail => tree.entries (path ++ [ordinal]) ++ tail.entries path (ordinal + 1)
end

theorem directEntries_empty (path : List Nat) (ordinal : Nat) (calls : List Call) (values : List Datum)
    (pure : ∀ call ∈ calls, call.name ≠ execute) : directEntries path ordinal calls values = [] := by
  induction calls generalizing ordinal values with
  | nil => cases values <;> rfl
  | cons call calls ih =>
    cases values with
    | nil => rfl
    | cons value values =>
      simp [directEntries, primitiveEntry, pure call (by simp),
        ih (ordinal + 1) values (fun next member => pure next (List.mem_cons_of_mem _ member))]

mutual
  theorem CallTree.entries_exact {label : String} {arguments : List Datum} {returned : Datum}
      (tree : CallTree label arguments returned) (path : List Nat) :
      tree.entries path = primitiveEntry path label returned :=
    match tree with
    | .boundary _ _ => rfl
    | .helper _ _ _ frame children => by
      rw [CallTree.entries, ExpandedCalls.entries_exact]
      rw [directEntries_empty _ _ _ _ frame.no_primitive, List.append_nil]
  termination_by structural tree

  theorem ExpandedCalls.entries_exact {inputs : Inputs} {earlier values : List Datum} {calls : List Call}
      (expanded : ExpandedCalls inputs earlier calls values) (path : List Nat) (ordinal : Nat) :
      expanded.entries path ordinal = directEntries path ordinal calls values :=
    match expanded with
    | .nil _ _ => rfl
    | .cons _ _ tree tail => by
      rw [ExpandedCalls.entries, CallTree.entries_exact, ExpandedCalls.entries_exact]
      rfl
  termination_by structural expanded
end

end Petri.CallFrame

/-- info: 'Petri.CallFrame.CallTree.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.CallTree.actual

/-- info: 'Petri.CallFrame.ExpandedCalls.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.ExpandedCalls.valid

/-- info: 'Petri.CallFrame.ExpandedCalls.supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.ExpandedCalls.supported

/-- info: 'Petri.CallFrame.Calls.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.Calls.expand

/-- info: 'Petri.CallFrame.directEntries_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.directEntries_empty

/-- info: 'Petri.CallFrame.CallTree.entries_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.CallTree.entries_exact

/-- info: 'Petri.CallFrame.ExpandedCalls.entries_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.ExpandedCalls.entries_exact
