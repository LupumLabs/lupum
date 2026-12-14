import Minerva.Verification.Potentia.OwnerContactOutcomes

/-! Framed observation controls. These rows do not assert native numeric or
pointer adequacy; the universal reductions live in the owning theorem leaf. -/
namespace Minerva.Verification.Potentia.OwnerContact.Controls
open Aeneas Aeneas.Std _root_.Potentia.OwnerContact
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def objects : Vertices := ⟨2#usize, ⟨[0#usize, 1#usize], rfl⟩⟩
private def padded : Substitution :=
  ⟨1#usize, 2#usize, ⟨⟨[⟨[0#usize, 99#usize], rfl⟩], rfl⟩, ⟨[1#usize], rfl⟩⟩⟩
private def composed : Substitution :=
  ⟨1#usize, 2#usize, ⟨⟨[⟨[0#usize, 0#usize], rfl⟩], rfl⟩, ⟨[1#usize], rfl⟩⟩⟩
private def first : MapRecord Nat := ⟨10, 20, objects, padded⟩
private def next : MapRecord Nat := ⟨20, 30, objects, padded⟩
private def output : MapRecord Nat := ⟨10, 30, objects, composed⟩
private def rows : Oracle Nat := admittedRows (fun _ _ => .ok true) objects composed
private def fullEvents : List (Event Nat) :=
  [ptrEvent first next, helperEvent first next true] ++ helperEvents first next objects composed
private def imageError : potentia.word_substitution.ImageError :=
  ⟨7#usize, .Disconnected 8#usize 9#usize 10#usize⟩

/-- The actual run supplies the receipt; inversion recovers its complete numeric rows. -/
theorem all_channel_success_recovers_complete_fields :
    Exec 527 production rows 9 (wrapperArguments first next)
      (.returned (.Ok output) fullEvents) ∧
    rows.ptrEq first.target next.source = .ok true ∧ ∃ substitution vertices,
      rows.subThen first.substitution next.substitution = .ok (.Ok substitution) ∧
      rows.composeVertices first.vertices next.vertices = .ok vertices ∧
      rows.validateVertices vertices = .ok (.Ok ()) ∧
      rows.validateImages first.source next.target vertices substitution = .ok (.Ok ()) ∧
      output = ⟨first.source, next.target, vertices, substitution⟩ := by
  have actual : Exec 527 production rows 9 (wrapperArguments first next)
      (.returned (.Ok output) fullEvents) := rfl
  exact ⟨actual, wrapper_success_fields rows first next 0 output fullEvents actual⟩

/-- A false comparison skips numeric failures and retains only the two decoded wrapper calls. -/
theorem false_guard_precedes_abnormal_rows :
    let oracle : Oracle Nat := {
      ptrEq := fun _ _ => .ok false
      subThen := fun _ _ => .fail .integerOverflow
      composeVertices := fun _ _ => .div
      validateVertices := fun _ => .fail .arrayOutOfBounds
      validateImages := fun _ _ _ _ => .div }
    Exec 527 production oracle 9 (wrapperArguments first next)
      (.returned (.Err (.Map .WrongQuiv))
        [ptrEvent first next, helperEvent first next false]) := by
  rfl

/-- The complete ImagePath payload survives before an abnormal vertex row. -/
theorem substitution_refusal_retains_image_path :
    let oracle : Oracle Nat := { rows with
      subThen := fun _ _ => .ok (.Err imageError)
      composeVertices := fun _ _ => .fail .arrayOutOfBounds }
    (execute 527 production oracle 9 (wrapperArguments first next)).eraseEvents =
      .returned (.Err (.ImagePath 7#usize (.Disconnected 8#usize 9#usize 10#usize))) [] := by
  rfl

/-- Vertex validation refusal prevents image-validation failure from replacing its error. -/
theorem vertex_refusal_precedes_image_failure :
    let oracle : Oracle Nat := { rows with
      validateVertices := fun _ => .ok (.Err (.Map (.VertexImageOutOfBounds 17#usize 18#usize)))
      validateImages := fun _ _ _ _ => .fail .integerOverflow }
    (execute 527 production oracle 9 (wrapperArguments first next)).eraseEvents =
      .returned (.Err (.Map (.VertexImageOutOfBounds 17#usize 18#usize))) [] := by
  rfl

/-- The constructor's final typed refusal is forwarded with every payload field. -/
theorem image_refusal_retains_error :
    let oracle : Oracle Nat := { rows with
      validateImages := fun _ _ _ _ => .ok (.Err (.ImageTarget 21#usize 22#usize 23#usize)) }
    (execute 527 production oracle 9 (wrapperArguments first next)).eraseEvents =
      .returned (.Err (.ImageTarget 21#usize 22#usize 23#usize)) [] := by
  rfl

/-- Comparison failure and divergence return neither a map nor a trace. -/
theorem pointer_failure_and_divergence :
    let failed : Oracle Nat := { rows with ptrEq := fun _ _ => .fail .arrayOutOfBounds }
    let divergent : Oracle Nat := { rows with ptrEq := fun _ _ => .div }
    execute 527 production failed 9 (wrapperArguments first next) = .failed .arrayOutOfBounds ∧
    execute 527 production divergent 9 (wrapperArguments first next) = .diverged := by
  exact ⟨rfl, rfl⟩

/-- Substitution abnormal tags survive the wrapper without a typed error replacement. -/
theorem substitution_failure_and_divergence :
    let failed : Oracle Nat := { rows with subThen := fun _ _ => .fail .integerOverflow }
    let divergent : Oracle Nat := { rows with subThen := fun _ _ => .div }
    execute 527 production failed 9 (wrapperArguments first next) = .failed .integerOverflow ∧
    execute 527 production divergent 9 (wrapperArguments first next) = .diverged := by
  exact ⟨rfl, rfl⟩

/-- Vertex composition abnormal tags survive all surrounding normal calls. -/
theorem vertices_failure_and_divergence :
    let failed : Oracle Nat := { rows with composeVertices := fun _ _ => .fail .arrayOutOfBounds }
    let divergent : Oracle Nat := { rows with composeVertices := fun _ _ => .div }
    execute 527 production failed 9 (wrapperArguments first next) = .failed .arrayOutOfBounds ∧
    execute 527 production divergent 9 (wrapperArguments first next) = .diverged := by
  exact ⟨rfl, rfl⟩

/-- Constructor vertex validation abnormal tags survive the helper and wrapper. -/
theorem vertex_validation_failure_and_divergence :
    let failed : Oracle Nat := { rows with validateVertices := fun _ => .fail .integerOverflow }
    let divergent : Oracle Nat := { rows with validateVertices := fun _ => .div }
    execute 527 production failed 9 (wrapperArguments first next) = .failed .integerOverflow ∧
    execute 527 production divergent 9 (wrapperArguments first next) = .diverged := by
  exact ⟨rfl, rfl⟩

/-- Constructor image validation abnormal tags carry no invented normal return. -/
theorem image_validation_failure_and_divergence :
    let failed : Oracle Nat := { rows with validateImages := fun _ _ _ _ => .fail .arrayOutOfBounds }
    let divergent : Oracle Nat := { rows with validateImages := fun _ _ _ _ => .div }
    execute 527 production failed 9 (wrapperArguments first next) = .failed .arrayOutOfBounds ∧
    execute 527 production divergent 9 (wrapperArguments first next) = .diverged := by
  exact ⟨rfl, rfl⟩

end Minerva.Verification.Potentia.OwnerContact.Controls

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.all_channel_success_recovers_complete_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.all_channel_success_recovers_complete_fields

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.false_guard_precedes_abnormal_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.false_guard_precedes_abnormal_rows

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.substitution_refusal_retains_image_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.substitution_refusal_retains_image_path

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.vertex_refusal_precedes_image_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.vertex_refusal_precedes_image_failure

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.image_refusal_retains_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.image_refusal_retains_error

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.pointer_failure_and_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.pointer_failure_and_divergence

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.substitution_failure_and_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.substitution_failure_and_divergence

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.vertices_failure_and_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.vertices_failure_and_divergence

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.vertex_validation_failure_and_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.vertex_validation_failure_and_divergence

/-- info: 'Minerva.Verification.Potentia.OwnerContact.Controls.image_validation_failure_and_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.Controls.image_validation_failure_and_divergence
