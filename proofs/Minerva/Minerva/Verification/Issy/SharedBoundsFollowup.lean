import Minerva.Verification.Issy.SharedBoundsWeightedRealization

/-! A bounded continuation selected from the actual first canonical result. The
captured caller returns both complete invocations and the twice-returned owner.
Normal generated returns and exact selected predicates are proved here; native
identity, compiler correspondence, and issuance remain separate assumptions. -/

namespace Minerva.Verification.Issy.SharedBoundsFollowup

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open SharedBoundsGenerated SharedBoundsFutureCore SharedBoundsWeightedExecution

def opposite : Side → Side
  | .Left => .Right
  | .Right => .Left

/-- The success lower is the canonical value, and the refusal payload is retained. -/
def followupRequest (first : Invocation) : Request :=
  match first.canonical with
  | .Ok previousLower =>
      ⟨first.request.side, previousLower, first.request.upper, first.request.payload⟩
  | .Err refusal =>
      ⟨opposite first.request.side, 0#u32, 4294967295#u32, refusal.previous_lower⟩

def completeFollowup (owner : SharedBounds) (firstRequest : Request) : TwoReply :=
  let firstReturn := complete owner firstRequest
  let secondReturn := complete firstReturn.owner (followupRequest firstReturn.invocation)
  ⟨firstReturn.invocation, secondReturn.invocation, secondReturn.owner⟩

theorem success_request (first : Invocation) (previousLower : U32)
    (canonical : first.canonical = .Ok previousLower) :
    followupRequest first =
      ⟨first.request.side, previousLower, first.request.upper, first.request.payload⟩ := by
  simp only [followupRequest, canonical]

theorem refusal_request (first : Invocation) (refusal : BoundsRefusal)
    (canonical : first.canonical = .Err refusal) :
    followupRequest first =
      ⟨opposite first.request.side, 0#u32, 4294967295#u32, refusal.previous_lower⟩ := by
  simp only [followupRequest, canonical]

/-- Equality with the actual captured caller is the source-mutation rejection site. -/
theorem followup_complete (owner : SharedBounds) (firstRequest : Request) :
    SharedBounds.invoke_with_followup owner firstRequest =
      .ok (completeFollowup owner firstRequest) := by
  have maximum : core.num.U32.MAX = 4294967295#u32 := by
    apply UScalar.eq_of_val_eq
    decide
  simp only [SharedBounds.invoke_with_followup, invoke_complete]
  cases side : firstRequest.side <;>
    cases reason : refusalReason owner firstRequest <;>
    simp [completeFollowup, followupRequest, complete, reason, opposite, side, maximum]
  all_goals
    cases firstRequest
    simp_all

theorem followup_returned_exact (owner : SharedBounds) (firstRequest : Request)
    (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup owner firstRequest = .ok returned) :
    returned = completeFollowup owner firstRequest := by
  rw [followup_complete] at actual
  exact Result.ok.inj actual.symm

/-- The middle owner is precisely the first full return, including either canonical branch. -/
theorem followup_actual_threading (owner : SharedBounds) (firstRequest : Request)
    (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup owner firstRequest = .ok returned) :
    ∃ firstReturn secondReturn : Reply,
      SharedBounds.invoke owner firstRequest = .ok firstReturn ∧
      SharedBounds.invoke firstReturn.owner (followupRequest firstReturn.invocation) =
        .ok secondReturn ∧
      firstReturn.invocation.request = firstRequest ∧
      secondReturn.invocation.request = followupRequest firstReturn.invocation ∧
      returned.first = firstReturn.invocation ∧ returned.second = secondReturn.invocation ∧
      returned.owner = secondReturn.owner := by
  rw [followup_returned_exact owner firstRequest returned actual]
  let firstReturn := complete owner firstRequest
  let secondRequest := followupRequest firstReturn.invocation
  let secondReturn := complete firstReturn.owner secondRequest
  refine ⟨firstReturn, secondReturn, invoke_complete owner firstRequest,
    invoke_complete firstReturn.owner secondRequest, ?_, ?_, rfl, rfl, rfl⟩
  · exact SharedBoundsGenerated.request_retained owner firstRequest firstReturn
      (invoke_complete owner firstRequest)
  · exact SharedBoundsGenerated.request_retained firstReturn.owner secondRequest secondReturn
      (invoke_complete firstReturn.owner secondRequest)

theorem complete_followup_valid (owner : SharedBounds) (valid : Valid owner)
    (firstRequest : Request) : Valid (completeFollowup owner firstRequest).owner :=
  complete_valid _ (complete_valid owner valid firstRequest) _

theorem followup_valid_preserved (owner : SharedBounds) (valid : Valid owner)
    (firstRequest : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup owner firstRequest = .ok returned) :
    Valid returned.owner := by
  rw [followup_returned_exact owner firstRequest returned actual]
  exact complete_followup_valid owner valid firstRequest

def afterFollowup (source : State) (firstRequest : Request) : State :=
  afterCall (afterCall source firstRequest)
    (followupRequest (complete source.val firstRequest).invocation)

def followupReceipts (source : State) (firstRequest : Request) : List Receipt :=
  [actualReceipt source firstRequest,
    actualReceipt (afterCall source firstRequest)
      (followupRequest (complete source.val firstRequest).invocation)]

/-- Each of these two transitions is justified by its exact generated return. -/
theorem followup_paths (source : State) (firstRequest : Request) :
    execution.calls.Path (followupReceipts source firstRequest) source
      (afterFollowup source firstRequest) ∧
    calls.Path ((followupReceipts source firstRequest).map Subtype.val) source
      (afterFollowup source firstRequest) := by
  have path : execution.calls.Path (followupReceipts source firstRequest) source
      (afterFollowup source firstRequest) := by
    refine .cons ((step_iff _ _ _).mpr (actual_step source firstRequest))
      (.cons ((step_iff _ _ _).mpr (actual_step _ _)) (.nil _))
  exact ⟨path, path_forget path⟩

/-- Forgetting receipt validity retains requests, full invocations, and both actual owners. -/
theorem followup_actual_path (source : State) (firstRequest : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_with_followup source.val firstRequest = .ok returned) :
    (afterFollowup source firstRequest).val = returned.owner ∧
    (followupReceipts source firstRequest).map Subtype.val =
      [(firstRequest, (⟨returned.first, (afterCall source firstRequest).val⟩ : Reply)),
        (followupRequest returned.first, (⟨returned.second, returned.owner⟩ : Reply))] ∧
    execution.calls.Path (followupReceipts source firstRequest) source
      (afterFollowup source firstRequest) ∧
    calls.Path ((followupReceipts source firstRequest).map Subtype.val) source
      (afterFollowup source firstRequest) := by
  rw [followup_returned_exact source.val firstRequest returned actual]
  refine ⟨rfl, ?_, (followup_paths source firstRequest).1,
    (followup_paths source firstRequest).2⟩
  simp only [followupReceipts, actualReceipt, SharedBoundsFutureWitnesses.actualEvent,
    List.map_cons, List.map_nil, completeFollowup, afterCall]

def initial : State :=
  ⟨⟨⟨⟨1#u32, 2#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨2#u32⟩⟩,
    by constructor <;> change (1#u32) ≤ 2#u32 <;> decide⟩

def successRequest : Request := ⟨.Left, 0#u32, 4294967295#u32, 107#u32⟩
def refusalRequest : Request := ⟨.Left, 2#u32, 1#u32, 109#u32⟩

def successReturn : TwoReply :=
  ⟨⟨successRequest, .Accepted, .Ok (1#u32)⟩,
    ⟨⟨.Left, 1#u32, 4294967295#u32, 107#u32⟩,
      .Refused .NonContaining, .Err ⟨0#u32⟩⟩,
    ⟨⟨⟨0#u32, 4294967295#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨1#u32⟩⟩⟩

def refusalReturn : TwoReply :=
  ⟨⟨refusalRequest, .Refused .Unordered, .Err ⟨1#u32⟩⟩,
    ⟨⟨.Right, 0#u32, 4294967295#u32, 1#u32⟩, .Accepted, .Ok (1#u32)⟩,
    ⟨⟨⟨1#u32, 2#u32⟩⟩, ⟨⟨0#u32, 4294967295#u32⟩⟩, ⟨1#u32⟩⟩⟩

theorem success_followup_complete :
    SharedBounds.invoke_with_followup initial.val successRequest = .ok successReturn := by
  rw [followup_complete]
  rfl

theorem refusal_followup_complete :
    SharedBounds.invoke_with_followup initial.val refusalRequest = .ok refusalReturn := by
  rw [followup_complete]
  rfl

theorem followup_classes :
    Observation.historical_class ⟨successReturn.owner⟩ = .ok .L1 ∧
    Observation.historical_class ⟨refusalReturn.owner⟩ = .ok .R1 ∧
    classify (afterFollowup initial successRequest) = SharedBoundsFrame.L1 ∧
    classify (afterFollowup initial refusalRequest) = SharedBoundsFrame.R1 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · rw [historical_class_exact]; rfl
  · rw [historical_class_exact]; rfl

/-- Replaying the first request would accept an identity and consume the last credit. -/
theorem replayed_identity_complete :
    SharedBounds.invoke (afterCall initial successRequest).val successRequest = .ok
      (⟨⟨successRequest, .Accepted, .Ok (0#u32)⟩,
        ⟨⟨⟨0#u32, 4294967295#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨0#u32⟩⟩⟩ : Reply) ∧
    classify (afterCall (afterCall initial successRequest) successRequest) =
      SharedBoundsFrame.L0 := by
  constructor
  · rw [invoke_complete]; rfl
  · decide

private theorem success_not_forced :
    ¬ actualModel.Forces ⟨afterFollowup initial successRequest⟩
      SharedBoundsFrame.PImpliesNotQ := by
  intro forced
  let source := afterFollowup initial successRequest
  let target := afterCall source (SharedBoundsFutureWitnesses.fullRangeRequest .Right)
  have p : actualModel.Forces ⟨source⟩ SharedBoundsFrame.P := by
    change left source = true
    decide
  have q : actualModel.Forces ⟨target⟩ SharedBoundsFrame.Q := by
    change right target = true
    decide
  exact forced ⟨source⟩ (Relation.ReflTransGen.refl) p ⟨target⟩
    (actual_reach source _) q

private theorem replayed_identity_forced :
    actualModel.Forces ⟨afterCall (afterCall initial successRequest) successRequest⟩
      SharedBoundsFrame.PImpliesNotQ := by
  rw [SharedBoundsWeightedRealization.forces_exact]
  intro via reachable _ endWorld further q
  have future := reachable.trans further
  change (1 : Fin 2) ∈ endWorld.present at q
  have absent : (1 : Fin 2) ∉
      (unitCost.classify
        (present (afterCall (afterCall initial successRequest) successRequest))
        (credits (afterCall (afterCall initial successRequest) successRequest))).present := by
    decide
  have included : ({1} : Finset (Fin 2)) ⊆ endWorld.present \
      (unitCost.classify
        (present (afterCall (afterCall initial successRequest) successRequest))
        (credits (afterCall (afterCall initial successRequest) successRequest))).present := by
    intro atom member
    have equal : atom = 1 := Finset.mem_singleton.mp member
    subst atom
    exact Finset.mem_sdiff.mpr ⟨q, absent⟩
  have positive := unitCost.sum_mono included
  have singleton : unitCost.sum ({1} : Finset (Fin 2)) = 1 := by
    simp [Minerva.Intuit.WeightedObserver.Cost.sum, unitCost]
  rw [singleton] at positive
  have budget := future.2
  change unitCost.sum (endWorld.present \
    (unitCost.classify
      (present (afterCall (afterCall initial successRequest) successRequest))
      (credits (afterCall (afterCall initial successRequest) successRequest))).present) +
    endWorld.threshold ≤
      (unitCost.classify
        (present (afterCall (afterCall initial successRequest) successRequest))
        (credits (afterCall (afterCall initial successRequest) successRequest))).threshold at budget
  have exhausted : credits (afterCall (afterCall initial successRequest) successRequest) = 0 := by
    decide
  have zero : (unitCost.classify
      (present (afterCall (afterCall initial successRequest) successRequest))
      (credits (afterCall (afterCall initial successRequest) successRequest))).threshold = 0 := by
    simp only [Minerva.Intuit.WeightedObserver.Cost.classify_threshold, exhausted,
      Minerva.Intuit.WeightedObserver.Cost.floor_zero]
  rw [zero] at budget
  omega

/-- The retained credit changes the formula in both the actual-call and weighted models. -/
theorem success_identity_semantic_control :
    (¬ actualModel.Forces ⟨afterFollowup initial successRequest⟩
      SharedBoundsFrame.PImpliesNotQ) ∧
    actualModel.Forces ⟨afterCall (afterCall initial successRequest) successRequest⟩
      SharedBoundsFrame.PImpliesNotQ ∧
    (¬ (Minerva.Intuit.WeightedObserver.model unitCost).Forces
      (unitCost.classify (present (afterFollowup initial successRequest))
        (credits (afterFollowup initial successRequest))) SharedBoundsFrame.PImpliesNotQ) ∧
    (Minerva.Intuit.WeightedObserver.model unitCost).Forces
      (unitCost.classify
        (present (afterCall (afterCall initial successRequest) successRequest))
        (credits (afterCall (afterCall initial successRequest) successRequest)))
      SharedBoundsFrame.PImpliesNotQ := by
  refine ⟨success_not_forced, replayed_identity_forced, ?_, ?_⟩
  · intro weighted
    exact success_not_forced
      ((SharedBoundsWeightedRealization.forces_exact _ _).mpr weighted)
  · exact (SharedBoundsWeightedRealization.forces_exact _ _).mp replayed_identity_forced

end Minerva.Verification.Issy.SharedBoundsFollowup

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.success_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.success_request

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.refusal_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.refusal_request

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.followup_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.followup_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.followup_returned_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.followup_returned_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.followup_actual_threading' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.followup_actual_threading

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.complete_followup_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.complete_followup_valid

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.followup_valid_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.followup_valid_preserved

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.followup_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.followup_paths

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.followup_actual_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.followup_actual_path

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.success_followup_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.success_followup_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.refusal_followup_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.refusal_followup_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.followup_classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.followup_classes

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.replayed_identity_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.replayed_identity_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsFollowup.success_identity_semantic_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsFollowup.success_identity_semantic_control
