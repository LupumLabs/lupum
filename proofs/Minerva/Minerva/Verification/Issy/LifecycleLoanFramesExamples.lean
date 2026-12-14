import Minerva.Verification.Issy.LifecycleLoanFrames

namespace Minerva.Verification.Issy.LifecycleLoanFramesExamples

open BorrowLoans LifecycleLoanFrames

variable {A : Type}

/-- Every compartment contains a live foreign identity, at the same scalar as the child. -/
def foreignFrame (value : A) : Context A :=
  { locals := [(7, .mutable ⟨0⟩ (.atom value))]
    callers := [[(9, .mutable ⟨1⟩ (.atom value))]]
    dummies := [.mutable ⟨2⟩ (.atom value)]
    roots := [.loan ⟨0⟩, .loan ⟨1⟩, .loan ⟨2⟩]
    next := 3 }

theorem foreign_allowed (value : A) : FrameOK 3 (foreignFrame value) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro index within candidate member
  have indices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨
      index = 4 ∨ index = 5 ∨ index = 6 := by omega
  change candidate ∈ [.mutable ⟨0⟩ (.atom value), .mutable ⟨1⟩ (.atom value),
    .mutable ⟨2⟩ (.atom value), .loan ⟨0⟩, .loan ⟨1⟩, .loan ⟨2⟩] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- One complete offset trace preserves all four real frame compartments. -/
theorem framed_trace (before target : A) :
    (((run LifecycleLoans.accessorCalls [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
        (entry 3 before before before before before (foreignFrame before))).bind
      (LifecycleLoans.writeThrough 3 (.atom target))).bind (endBorrow (loan 3 6))).bind
        (restore (parentContinuation 3)) =
      some (restored 3 before before target before before (foreignFrame before)) := by
  rw [entry_runs 3 before before before before before _ (foreign_allowed before)]
  change ((LifecycleLoans.writeThrough 3 (.atom target)
    (current 3 before before before before before (foreignFrame before))).bind
      (endBorrow (loan 3 6))).bind (restore (parentContinuation 3)) = _
  rw [write_current, Option.bind_some,
    release_current 3 before before target before before _ (foreign_allowed before), Option.bind_some]
  exact restore_parents 3 before before target before before _ (foreign_allowed before)

theorem foreign_preserved (before target : A) :
    (restored 3 before before target before before (foreignFrame before)).locals.drop 2 =
        (foreignFrame before).locals ∧
    (restored 3 before before target before before (foreignFrame before)).callers =
        (foreignFrame before).callers ∧
    (restored 3 before before target before before (foreignFrame before)).dummies.drop 13 =
        (foreignFrame before).dummies ∧
    (restored 3 before before target before before (foreignFrame before)).roots.drop 2 =
        (foreignFrame before).roots := restored_frame ..

theorem repeated_child_rejected (value : A) :
    endBorrow (loan 3 6) (childReleased 3 value value value value value (foreignFrame value)) = none ∧
    endBorrow (loan 3 6) (restored 3 value value value value value (foreignFrame value)) = none :=
  ⟨released_child_rejected 3 value value value value value _ (foreign_allowed value),
    restored_child_rejected 3 value value value value value _ (foreign_allowed value)⟩

/-- A parent holding its child's loan cannot end before that child. -/
theorem parent_before_child (value : A) :
    endBorrow (loan 3 5) (current 3 value value value value value (foreignFrame value)) = none ∧
    endBorrow (loan 3 4) (childReleased 3 value value value value value (foreignFrame value)) = none :=
  ⟨rfl, rfl⟩

/-- Ending the equal-valued foreign borrow restores only its own root. -/
theorem foreign_identity_stays_foreign (value : A) :
    (endBorrow ⟨0⟩ (current 3 value value value value value (foreignFrame value))).map Context.roots =
      some [.loan (loan 3 0), .loan (loan 3 1), .atom value, .loan ⟨1⟩, .loan ⟨2⟩] ∧
    (endBorrow ⟨0⟩ (current 3 value value value value value (foreignFrame value))).map
      (fun context => getLocal 3 context.locals) = some (some (.mutable (loan 3 6) (.atom value))) :=
  ⟨rfl, rfl⟩

/-- Storage death retains the live child in a dummy; ending it remains a separate operation. -/
theorem storage_death_is_not_release (value : A) :
    (storageDead 3 (current 3 value value value value value (foreignFrame value))).map
      (fun context => lineage context 16 (loan 3 6)) =
        some [loan 3 6, loan 3 5, loan 3 4, loan 3 3, loan 3 1] ∧
    (storageDead 3 (current 3 value value value value value (foreignFrame value))).bind
      (endBorrow (loan 3 6)) =
        some { childReleased 3 value value value value value (foreignFrame value) with
          locals := (1, .bottom) :: (foreignFrame value).locals
          dummies := .bottom :: (childReleased 3 value value value value value (foreignFrame value)).dummies } :=
  ⟨rfl, rfl⟩

/-- Occupied client slots fail the pre-entry frame contract, before any execution claim. -/
theorem occupied_receiver (value : A) :
    ¬ FrameOK 3 { foreignFrame value with locals := [(1, .atom value)] } := by
  intro allowed
  have impossible := allowed.receiver
  change (some (Value.atom value) : Option (Value A)) = none at impossible
  cases impossible

theorem occupied_destination (value : A) :
    ¬ FrameOK 3 { foreignFrame value with locals := [(3, .atom value)] } := by
  intro allowed
  have impossible := allowed.destination
  change (some (Value.atom value) : Option (Value A)) = none at impossible
  cases impossible

/-- An occupied identifier in the reserved block fails the frame contract. -/
theorem identifier_collision (value : A) :
    ¬ FrameOK 3 { foreignFrame value with dummies := [.loan (loan 3 2)] } := by
  intro allowed
  have impossible := allowed.clean 2 (by decide) (.loan (loan 3 2)) (by simp [values])
  change true = false at impossible
  cases impossible

/-- The interpreter itself refuses the first fresh allocation when that identifier is live. -/
theorem collision_stops_entry (value : A) :
    run LifecycleLoans.accessorCalls [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
      (entry 3 value value value value value
        { foreignFrame value with dummies := [.loan (loan 3 2)] }) = none := rfl

private def nested : Nat → Value A → Value A
  | 0, value => value
  | depth + 1, value => .record 99 [nested depth value]

/-- At the bounded scan limit, the interpreter conservatively reports presence. -/
theorem exhausted_scan (value : A) :
    hasId (loan 3 2) (nested 64 (.atom value)) = true := rfl

theorem exhausted_frame (value : A) :
    ¬ FrameOK 3 { foreignFrame value with dummies := [nested 64 (.atom value)] } := by
  intro allowed
  have impossible := allowed.clean 2 (by decide) (nested 64 (.atom value)) (by simp [values])
  rw [exhausted_scan] at impossible
  cases impossible

set_option maxRecDepth 2048 in
theorem exhausted_entry (value : A) :
    run LifecycleLoans.accessorCalls [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
      (entry 3 value value value value value
        { foreignFrame value with dummies := [nested 64 (.atom value)] }) = none := rfl

private def emptyFrame : Context A := ⟨[], [], [], [], 0⟩

/-- The old closed fixture is exactly the zero-offset specialization of these contexts. -/
theorem closed_fixture (i s value c b : A) :
    entry 0 i s value c b emptyFrame = LifecycleLoans.client i s value c b ∧
    current 0 i s value c b emptyFrame = LifecycleLoans.called i s value c b ∧
    loan 0 6 :: parentContinuation 0 = LifecycleLoans.continuation := ⟨rfl, rfl, rfl⟩

end Minerva.Verification.Issy.LifecycleLoanFramesExamples

/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreignFrame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreignFrame
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreign_allowed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreign_allowed
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.framed_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.framed_trace
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreign_preserved' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreign_preserved
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.repeated_child_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.repeated_child_rejected
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.parent_before_child' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.parent_before_child
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreign_identity_stays_foreign' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.foreign_identity_stays_foreign
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.storage_death_is_not_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.storage_death_is_not_release
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.occupied_receiver' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.occupied_receiver
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.occupied_destination' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.occupied_destination
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.identifier_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.identifier_collision
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.collision_stops_entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.collision_stops_entry
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.exhausted_scan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.exhausted_scan
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.exhausted_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.exhausted_frame
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.exhausted_entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.exhausted_entry
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFramesExamples.closed_fixture' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFramesExamples.closed_fixture
