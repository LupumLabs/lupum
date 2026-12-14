import Minerva.Verification.Potentia.OwnerContact

namespace Minerva.Verification.Potentia.OwnerContact.Controls
open Aeneas Aeneas.Std _root_.Potentia.OwnerContact
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def objects : Vertices := ⟨1#usize, ⟨[0#usize], rfl⟩⟩
private def padded : Substitution :=
  ⟨1#usize, 2#usize, ⟨⟨[⟨[0#usize, 99#usize], rfl⟩], rfl⟩, ⟨[1#usize], rfl⟩⟩⟩
private def composed : Substitution :=
  ⟨1#usize, 2#usize, ⟨⟨[⟨[0#usize, 0#usize], rfl⟩], rfl⟩, ⟨[1#usize], rfl⟩⟩⟩
private def shortened : Substitution :=
  ⟨1#usize, 2#usize, ⟨⟨[⟨[0#usize, 0#usize], rfl⟩], rfl⟩, ⟨[0#usize], rfl⟩⟩⟩
private def carrier : potentia.quiver.Quiv Nat 1#usize 1#usize :=
  ⟨⟨[7], rfl⟩, ⟨[⟨0#usize, 0#usize⟩], rfl⟩, 0#u8⟩
private def decodeCarrier (_state : Unit) (_owner : Nat) := some carrier

private def first : MapRecord Nat := ⟨0, 1, objects, padded⟩
private def next : MapRecord Nat := ⟨1, 2, objects, padded⟩
private def foreignNext : MapRecord Nat := ⟨3, 2, objects, padded⟩
private def output : MapRecord Nat := ⟨0, 2, objects, composed⟩
private def rows : Oracle Nat := admittedRows (fun a b => .ok (decide (a = b))) objects composed
private def fullEvents : List (Event Nat) :=
  [ptrEvent first next, helperEvent first next true] ++ helperEvents first next objects composed

private def numericPad (value : Substitution) : List (List Nat) :=
  value.2.2.words.val.map fun word => word.val.map (fun x => x.val)
private def storedLengths (value : Substitution) : List Nat := value.2.2.lengths.val.map (fun x => x.val)
private def meaningful (value : Substitution) : List (List Nat) :=
  (numericPad value).zipWith (fun word length => word.take length) (storedLengths value)

private def pointerPair (event : Event Nat) : Option (Nat × Nat) :=
  match event.arguments with
  | [⟨.raw, a⟩, ⟨.raw, b⟩] => some (a, b)
  | _ => none
private def passedBool (event : Event Nat) : Option Bool :=
  match event.arguments with
  | [⟨.ref .map, _⟩, ⟨.ref .map, _⟩, ⟨.bool, b⟩] => some b
  | _ => none

/-- Each accepted production root has a nonvacuous normal execution. -/
theorem accepted_roots_return :
    Exec 512 production rows 7 (newArguments 0 2 objects composed)
      (.returned (.Ok output) (constructorEvents 0 2 objects composed)) ∧
    Exec 512 production rows 30 (checkedArguments first next true)
      (.returned (.Ok output) (helperEvents first next objects composed)) ∧
    Exec 512 production rows 9 (wrapperArguments first next) (.returned (.Ok output) fullEvents) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Equal complete carrier snapshots do not admit a foreign root. -/
theorem equal_payload_foreign_root_refuses :
    decodeCarrier () first.target = decodeCarrier () foreignNext.source ∧
    first.vertices = foreignNext.vertices ∧ first.substitution = foreignNext.substitution ∧
    foreignNext.source ≠ first.target ∧
    Exec 512 production rows 9 (wrapperArguments first foreignNext)
      (.returned (.Err (.Map .WrongQuiv))
        [ptrEvent first foreignNext, helperEvent first foreignNext false]) := by
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

/-- Mutating statement 1381 to compare the first target with itself loses operand contact. -/
theorem wrong_projection_executes_and_loses_contact :
    let events :=
      [⟨1385, 29, [⟨.raw, (1 : Nat)⟩, ⟨.raw, (1 : Nat)⟩]⟩, helperEvent first foreignNext true] ++
        helperEvents first foreignNext objects composed
    Exec 512 wrongProjection rows 9 (wrapperArguments first foreignNext)
      (.returned (.Ok output) events) ∧
    (events[0]?).bind pointerPair = some (1, 1) ∧
    pointerPair (ptrEvent first foreignNext) = some (1, 3) := by
  exact ⟨rfl, rfl, rfl⟩

/-- A supported constant-Bool operand changes the actual forwarded value. -/
theorem forced_bool_executes_and_loses_forwarding :
    let events := [ptrEvent first foreignNext, helperEvent first foreignNext true] ++
      helperEvents first foreignNext objects composed
    rows.ptrEq first.target foreignNext.source = .ok false ∧
    Exec 512 forcedBool rows 9 (wrapperArguments first foreignNext)
      (.returned (.Ok output) events) ∧
    (events[1]?).bind passedBool = some true ∧
    passedBool (helperEvent first foreignNext false) = some false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- In the common-role boxed instantiation, a changed constructor endpoint changes the return. -/
theorem wrong_endpoint_executes_and_changes_owner :
    let changed : MapRecord Nat := ⟨0, 1, objects, composed⟩
    let events := [ptrEvent first next, helperEvent first next true,
      ⟨2288, 5, [⟨.ref .substitution, padded⟩, ⟨.ref .substitution, padded⟩]⟩,
      ⟨2338, 153, [⟨.ref .vertices, objects⟩, ⟨.ref .vertices, objects⟩]⟩,
      ⟨2357, 7, newArguments 0 1 objects composed⟩] ++ constructorEvents 0 1 objects composed
    Exec 512 wrongEndpoint rows 9 (wrapperArguments first next)
      (.returned (.Ok changed) events) ∧ changed.target ≠ output.target := by
  exact ⟨rfl, by decide⟩

/-- A copied numeric-field mutant preserves the visible prefix but returns different padding. -/
theorem wrong_numeric_executes_and_changes_padding :
    let changed : MapRecord Nat := ⟨0, 2, objects, padded⟩
    let events := [ptrEvent first next, helperEvent first next true,
      ⟨2288, 5, [⟨.ref .substitution, padded⟩, ⟨.ref .substitution, padded⟩]⟩,
      ⟨2338, 153, [⟨.ref .vertices, objects⟩, ⟨.ref .vertices, objects⟩]⟩,
      ⟨2357, 7, newArguments 0 2 objects padded⟩] ++ constructorEvents 0 2 objects padded
    Exec 512 wrongNumeric rows 9 (wrapperArguments first next)
      (.returned (.Ok changed) events) ∧
    meaningful changed.substitution = meaningful output.substitution ∧
    numericPad changed.substitution ≠ numericPad output.substitution ∧
    storedLengths changed.substitution = storedLengths output.substitution := by
  exact ⟨rfl, rfl, by decide, rfl⟩

/-- An input length mutation is retained independently of unchanged word padding. -/
theorem changed_length_constructor_return :
    let changed : MapRecord Nat := ⟨0, 2, objects, shortened⟩
    Exec 512 production rows 7 (newArguments 0 2 objects shortened)
      (.returned (.Ok changed) (constructorEvents 0 2 objects shortened)) ∧
    numericPad changed.substitution = numericPad output.substitution ∧
    storedLengths changed.substitution ≠ storedLengths output.substitution := by
  exact ⟨rfl, rfl, by decide⟩

/-- Constructor error payloads survive without a fabricated successful record. -/
theorem constructor_complete_error_and_abnormal_controls :
    let refused : Oracle Nat := { rows with validateVertices := (fun _ =>
      .ok (.Err (.ImageTarget 7#usize 8#usize 9#usize))) }
    let failed : Oracle Nat := { rows with validateVertices := fun _ => .fail .integerOverflow }
    let divergent : Oracle Nat := { rows with validateVertices := fun _ => .div }
    (execute 512 production refused 7 (newArguments 0 2 objects composed)).eraseEvents =
      .returned (.Err (.ImageTarget 7#usize 8#usize 9#usize)) [] ∧
    execute 512 production failed 7 (newArguments 0 2 objects composed) = .failed .integerOverflow ∧
    execute 512 production divergent 7 (newArguments 0 2 objects composed) = .diverged := by
  exact ⟨rfl, rfl, rfl⟩

end Minerva.Verification.Potentia.OwnerContact.Controls

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.accepted_roots_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.accepted_roots_return

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.equal_payload_foreign_root_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.equal_payload_foreign_root_refuses

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.wrong_projection_executes_and_loses_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.wrong_projection_executes_and_loses_contact

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.forced_bool_executes_and_loses_forwarding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.forced_bool_executes_and_loses_forwarding

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.wrong_endpoint_executes_and_changes_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.wrong_endpoint_executes_and_changes_owner

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.wrong_numeric_executes_and_changes_padding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.wrong_numeric_executes_and_changes_padding

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.changed_length_constructor_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.changed_length_constructor_return

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.constructor_complete_error_and_abnormal_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.constructor_complete_error_and_abnormal_controls
