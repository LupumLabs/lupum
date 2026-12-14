import Minerva.Verification.Issy.BoundsIndependentOwners

/-! Actual opposite-order executions distinguish independent owners from one shared owner. -/

namespace Minerva.Verification.Issy.BoundsIndependentOwnersExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed BoundsIndependentOwners

private def owner : Borrowed Bounds Unit := ⟨⟨⟨1#u32, 5#u32⟩⟩, ()⟩
private def owners : Owners := (owner, owner)
private def requestA : Request := (0#u32, 8#u32, true)
private def requestB : Request := (1#u32, 9#u32, true)
private def acceptedA := BoundsObservation.complete owner 0#u32 8#u32 true
private def acceptedB := BoundsObservation.complete owner 1#u32 9#u32 true
private def refused := BoundsObservation.complete owner 2#u32 4#u32 false

private theorem actualA : expand_observe owner 0#u32 8#u32 true = .ok acceptedA := by
  rw [BoundsExpansion.caller_exact]
  rfl

private theorem actualB : expand_observe owner 1#u32 9#u32 true = .ok acceptedB := by
  rw [BoundsExpansion.caller_exact]
  rfl

private theorem actualLeft : leftFirst owners requestA requestB = .ok (acceptedA, acceptedB) := by
  simp only [leftFirst, owners, requestA, requestB, actualA, actualB, bind_tc_ok]

private theorem actualRight : rightFirst owners requestA requestB = .ok (acceptedA, acceptedB) := by
  rw [← interchange]
  exact actualLeft

/-- Equal mathematical values impose no inequality premise on native disjoint owners. -/
theorem independent_complete_returns :
    leftFirst owners requestA requestB = .ok (acceptedA, acceptedB) ∧
      rightFirst owners requestA requestB = .ok (acceptedA, acceptedB) ∧
      acceptedA.1 = ⟨⟨1#u32, 5#u32⟩, .Ok 1#u32, ⟨0#u32, 8#u32⟩⟩ ∧
      acceptedB.1 = ⟨⟨1#u32, 5#u32⟩, .Ok 1#u32, ⟨1#u32, 9#u32⟩⟩ ∧
      ∀ laterA laterB, acceptedA.2.2 laterA = ⟨laterA.resource, owner.capability⟩ ∧
        acceptedB.2.2 laterB = ⟨laterB.resource, owner.capability⟩ :=
  ⟨actualLeft, actualRight, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem independent_refusals_keep_complete_returns :
    leftFirst owners requestA (2#u32, 4#u32, true) = .ok (acceptedA, refused) ∧
      rightFirst owners requestA (2#u32, 4#u32, true) = .ok (acceptedA, refused) ∧
      leftFirst owners (0#u32, 8#u32, false) requestB = .ok (refused, acceptedB) ∧
      leftFirst owners (2#u32, 4#u32, true) (0#u32, 8#u32, false) = .ok (refused, refused) ∧
      refused.1 = ⟨⟨1#u32, 5#u32⟩, .Err ⟨1#u32⟩, ⟨1#u32, 5#u32⟩⟩ ∧
      refused.2.1 = owner := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  all_goals
    simp only [leftFirst, rightFirst, owners, requestA, requestB,
      BoundsExpansion.caller_exact, bind_tc_ok]
    rfl

theorem independent_tagged_paths_and_futures :
    calls.Path [.inl (requestA, acceptedA), .inr (requestB, acceptedB)] owners
      (returnedOwners (acceptedA, acceptedB)) ∧
    calls.Path [.inr (requestB, acceptedB), .inl (requestA, acceptedA)] owners
      (returnedOwners (acceptedA, acceptedB)) ∧
    model.Forces ⟨returnedOwners (acceptedA, acceptedB)⟩ (.atom (.inl 2#u32)) ∧
    model.Forces ⟨returnedOwners (acceptedA, acceptedB)⟩ (.atom (.inr 2#u32)) ∧
    ∀ future, calls.Reach (returnedOwners (acceptedA, acceptedB)) future ↔
      BoundsExpansionIntuit.calls.Reach acceptedA.2.1 future.1 ∧
        BoundsExpansionIntuit.calls.Reach acceptedB.2.1 future.2 := by
  have paths := independent_paths owners requestA requestB acceptedA acceptedB actualA actualB
  exact ⟨paths.1, paths.2, (atom_iff _ _).mpr (by unfold Member BoundsExpansion.Member; decide),
    (atom_iff _ _).mpr (by unfold Member BoundsExpansion.Member; decide),
    reach_iff_components _⟩

private def sharedLeftFirst (source : Borrowed Bounds Unit) (left right : Request) :
    Result ReturnedPair := do
  let a ← expand_observe source left.1 left.2.1 left.2.2
  let b ← expand_observe a.2.1 right.1 right.2.1 right.2.2
  .ok (a, b)

private def sharedRightFirst (source : Borrowed Bounds Unit) (left right : Request) :
    Result ReturnedPair := do
  let b ← expand_observe source right.1 right.2.1 right.2.2
  let a ← expand_observe b.2.1 left.1 left.2.1 left.2.2
  .ok (a, b)

private def deniedB := BoundsObservation.complete acceptedA.2.1 1#u32 9#u32 false
private def deniedA := BoundsObservation.complete acceptedB.2.1 0#u32 8#u32 false

/-- Each request admits the initial interval but excludes part of the other's expansion. -/
theorem shared_crossing_complete_returns :
    sharedLeftFirst owner requestA requestB = .ok (acceptedA, deniedB) ∧
      sharedRightFirst owner requestA requestB = .ok (deniedA, acceptedB) ∧
      deniedB.1 = ⟨⟨0#u32, 8#u32⟩, .Err ⟨0#u32⟩, ⟨0#u32, 8#u32⟩⟩ ∧
      deniedA.1 = ⟨⟨1#u32, 9#u32⟩, .Err ⟨1#u32⟩, ⟨1#u32, 9#u32⟩⟩ ∧
      deniedB.2.1 = acceptedA.2.1 ∧ deniedA.2.1 = acceptedB.2.1 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  all_goals
    simp only [sharedLeftFirst, sharedRightFirst, requestA, requestB,
      BoundsExpansion.caller_exact, bind_tc_ok]
    rfl

theorem shared_crossing_futures_differ :
    ¬ BoundsExpansionIntuit.calls.Reach deniedB.2.1 deniedA.2.1 ∧
      ¬ BoundsExpansionIntuit.calls.Reach deniedA.2.1 deniedB.2.1 ∧
      BoundsExpansionIntuit.model.Forces ⟨deniedB.2.1⟩ (.atom 0#u32) ∧
      ¬ BoundsExpansionIntuit.model.Forces ⟨deniedA.2.1⟩ (.atom 0#u32) ∧
      BoundsExpansionIntuit.model.Forces ⟨deniedA.2.1⟩ (.atom 9#u32) ∧
      ¬ BoundsExpansionIntuit.model.Forces ⟨deniedB.2.1⟩ (.atom 9#u32) := by
  have zero : BoundsExpansion.Member deniedB.2.1.resource 0#u32 := by
    unfold BoundsExpansion.Member
    decide
  have noZero : ¬ BoundsExpansion.Member deniedA.2.1.resource 0#u32 := by
    unfold BoundsExpansion.Member
    decide
  have nine : BoundsExpansion.Member deniedA.2.1.resource 9#u32 := by
    unfold BoundsExpansion.Member
    decide
  have noNine : ¬ BoundsExpansion.Member deniedB.2.1.resource 9#u32 := by
    unfold BoundsExpansion.Member
    decide
  exact ⟨BoundsExpansionIntuit.not_reachable_of_lost_member _ _ _ zero noZero,
    BoundsExpansionIntuit.not_reachable_of_lost_member _ _ _ nine noNine,
    (BoundsExpansionIntuit.atom_iff _ _).mpr zero,
    fun forced => noZero ((BoundsExpansionIntuit.atom_iff _ _).mp forced),
    (BoundsExpansionIntuit.atom_iff _ _).mpr nine,
    fun forced => noNine ((BoundsExpansionIntuit.atom_iff _ _).mp forced)⟩

private def larger := BoundsObservation.complete owner 0#u32 9#u32 true
private def nestedSecond := BoundsObservation.complete acceptedA.2.1 0#u32 9#u32 true
private def nestedDenied := BoundsObservation.complete larger.2.1 0#u32 8#u32 false

/-- Current states and their futures can agree while historical operation evidence differs. -/
theorem shared_nested_same_endpoint_different_receipts :
    sharedLeftFirst owner requestA (0#u32, 9#u32, true) = .ok (acceptedA, nestedSecond) ∧
      sharedRightFirst owner requestA (0#u32, 9#u32, true) = .ok (nestedDenied, larger) ∧
      nestedSecond.2.1 = nestedDenied.2.1 ∧
      acceptedA.1.outcome = .Ok 1#u32 ∧ nestedSecond.1.outcome = .Ok 0#u32 ∧
      nestedDenied.1.outcome = .Err ⟨0#u32⟩ ∧ larger.1.outcome = .Ok 1#u32 ∧
      acceptedA.1 ≠ nestedDenied.1 ∧
      ∀ formula : MinervaOrder.Intuitionistic.Formula U32,
        BoundsExpansionIntuit.model.Forces ⟨nestedSecond.2.1⟩ formula ↔
          BoundsExpansionIntuit.model.Forces ⟨nestedDenied.2.1⟩ formula := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, fun _ => Iff.rfl⟩
  · simp only [sharedLeftFirst, requestA, BoundsExpansion.caller_exact, bind_tc_ok]
    rfl
  · simp only [sharedRightFirst, requestA, BoundsExpansion.caller_exact, bind_tc_ok]
    rfl
  · intro same
    have channels := congrArg BoundsRenewal.outcome same
    change (core.result.Result.Ok 1#u32 : core.result.Result U32 BoundsRefusal) = .Err ⟨0#u32⟩ at channels
    cases channels

end Minerva.Verification.Issy.BoundsIndependentOwnersExamples

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwnersExamples.independent_complete_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwnersExamples.independent_complete_returns

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwnersExamples.independent_refusals_keep_complete_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwnersExamples.independent_refusals_keep_complete_returns

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwnersExamples.independent_tagged_paths_and_futures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwnersExamples.independent_tagged_paths_and_futures

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwnersExamples.shared_crossing_complete_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwnersExamples.shared_crossing_complete_returns

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwnersExamples.shared_crossing_futures_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwnersExamples.shared_crossing_futures_differ

/-- info: 'Minerva.Verification.Issy.BoundsIndependentOwnersExamples.shared_nested_same_endpoint_different_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsIndependentOwnersExamples.shared_nested_same_endpoint_different_receipts
