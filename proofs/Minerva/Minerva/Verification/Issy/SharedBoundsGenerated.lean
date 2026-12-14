import Issy.Lifecycle.SharedBounds.Funs
import Minerva.Verification.Issy.BoundsFiniteObserver

/-! Actual captured closed shared-policy returns. Native authority and issuer discipline
remain Rust/client assumptions; generated raw carriers need not be constructible. -/

namespace Minerva.Verification.Issy.SharedBoundsGenerated

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds

def Valid (owner : SharedBounds) : Prop :=
  BoundsObservation.Valid owner.left ∧ BoundsObservation.Valid owner.right

def leftMembership (owner : SharedBounds) : Bool :=
  decide (BoundsExpansion.Member owner.left (5#u32))

def rightMembership (owner : SharedBounds) : Bool :=
  decide (BoundsExpansion.Member owner.right (9#u32))

def classify (left right : Bool) (credits : U32) : HistoricalClass :=
  if left then
    if right then .B else if credits = 0#u32 then .L0 else .L1
  else if right then
    if credits = 0#u32 then .R0 else .R1
  else if credits = 0#u32 then .Z0 else if credits = 1#u32 then .Z1 else .Z2

def historicalClass (owner : SharedBounds) : HistoricalClass :=
  classify (leftMembership owner) (rightMembership owner) owner.allowance.remaining

def selected (owner : SharedBounds) (request : Request) : Bounds :=
  match request.side with | .Left => owner.left | .Right => owner.right

def refusalReason (owner : SharedBounds) (request : Request) : Option RefusalReason :=
  if request.lower > request.upper then some .Unordered
  else if request.lower > (selected owner request).pair.left then some .NonContaining
  else if (selected owner request).pair.right > request.upper then some .NonContaining
  else if owner.allowance.remaining = 0#u32 then some .Exhausted
  else none

def debit (credits : U32) : U32 :=
  ⟨BitVec.ofNat 32 (credits.val - 1)⟩

def acceptedOwner (owner : SharedBounds) (request : Request) : SharedBounds :=
  match request.side with
  | .Left => ⟨⟨⟨request.lower, request.upper⟩⟩, owner.right, ⟨debit owner.allowance.remaining⟩⟩
  | .Right => ⟨owner.left, ⟨⟨request.lower, request.upper⟩⟩, ⟨debit owner.allowance.remaining⟩⟩

def complete (owner : SharedBounds) (request : Request) : Reply :=
  match refusalReason owner request with
  | none => ⟨⟨request, .Accepted, .Ok (selected owner request).pair.left⟩,
      acceptedOwner owner request⟩
  | some reason => ⟨⟨request, .Refused reason, .Err ⟨(selected owner request).pair.left⟩⟩, owner⟩

def completeTwice (owner : SharedBounds) (first second : Request) : TwoReply :=
  let firstReturn := complete owner first
  let secondReturn := complete firstReturn.owner second
  ⟨firstReturn.invocation, secondReturn.invocation, secondReturn.owner⟩

theorem observe_exact (owner : SharedBounds) :
    SharedBounds.observe owner = .ok (⟨owner⟩ : Observation) := rfl

theorem left_membership_exact (view : Observation) :
    Observation.left_membership view = .ok (leftMembership view.owner) := by
  simpa [Observation.left_membership, LEFT_INDEX, leftMembership] using
    BoundsFiniteObserver.contains_index_exact view.owner.left (5#u32)

theorem right_membership_exact (view : Observation) :
    Observation.right_membership view = .ok (rightMembership view.owner) := by
  simpa [Observation.right_membership, RIGHT_INDEX, rightMembership] using
    BoundsFiniteObserver.contains_index_exact view.owner.right (9#u32)

theorem historical_class_exact (view : Observation) :
    Observation.historical_class view = .ok (historicalClass view.owner) := by
  simp only [Observation.historical_class, left_membership_exact, right_membership_exact]
  cases left : leftMembership view.owner <;> cases right : rightMembership view.owner <;>
    by_cases zero : view.owner.allowance.remaining = 0#u32 <;>
    by_cases one : view.owner.allowance.remaining = 1#u32 <;>
    simp [historicalClass, classify, left, right, zero, one]

theorem debit_val (credits : U32) : (debit credits).val = credits.val - 1 := by
  change (credits.val - 1) % 4294967296 = credits.val - 1
  have bounded : credits.val < 4294967296 := credits.hBounds
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) bounded)

theorem debit_exact (credits : U32) (positive : credits ≠ 0#u32) :
    (credits - 1#u32 : Result U32) = .ok (debit credits) := by
  have nonzero : credits.val ≠ 0 := by
    intro zero
    apply positive
    apply UScalar.eq_of_val_eq
    simpa using zero
  change UScalar.sub credits (1#u32) = .ok (debit credits)
  simp [UScalar.sub, debit, nonzero]

theorem reason_none_iff (owner : SharedBounds) (request : Request) :
    refusalReason owner request = none ↔
      request.lower ≤ request.upper ∧
      request.lower ≤ (selected owner request).pair.left ∧
      (selected owner request).pair.right ≤ request.upper ∧
      owner.allowance.remaining ≠ 0#u32 := by
  by_cases ordered : request.lower ≤ request.upper <;>
    by_cases lo : request.lower ≤ (selected owner request).pair.left <;>
    by_cases hi : (selected owner request).pair.right ≤ request.upper <;>
    by_cases zero : owner.allowance.remaining = 0#u32
  all_goals
    simp only [UScalar.le_equiv] at ordered lo hi
    simp [refusalReason, lt_iff_not_ge, ordered, lo, hi, zero]

/-- Full actual captured return, for raw value carriers as well as Valid owners. -/
theorem invoke_complete (owner : SharedBounds) (request : Request) :
    SharedBounds.invoke owner request = .ok (complete owner request) := by
  cases side : request.side
  all_goals
    by_cases ordered : request.lower ≤ request.upper <;>
    by_cases lo : request.lower ≤ (selected owner request).pair.left <;>
    by_cases hi : (selected owner request).pair.right ≤ request.upper <;>
    by_cases zero : owner.allowance.remaining = 0#u32
  all_goals
    simp only [selected, side] at lo hi
    simp only [UScalar.le_equiv] at ordered lo hi
    simp [SharedBounds.invoke, complete, refusalReason, selected, acceptedOwner,
      BoundsObservation.lower_exact, BoundsObservation.upper_exact,
      BoundsObservation.try_update_exact, BoundsObservation.outcome, BoundsObservation.next,
      core.option.Option.is_none, debit_exact, side, ordered, lo, hi, zero, lt_iff_not_ge,
      -not_le, -Nat.not_le]
  all_goals
    cases request
    simp_all

theorem returned_exact (owner : SharedBounds) (request : Request) (returned : Reply)
    (actual : SharedBounds.invoke owner request = .ok returned) :
    returned = complete owner request := by
  rw [invoke_complete] at actual
  exact Result.ok.inj actual.symm

theorem accepted_complete (owner : SharedBounds) (request : Request)
    (admitted : refusalReason owner request = none) :
    SharedBounds.invoke owner request = .ok
      (⟨⟨request, .Accepted, .Ok (selected owner request).pair.left⟩,
        acceptedOwner owner request⟩ : Reply) := by
  rw [invoke_complete]
  simp [complete, admitted]

theorem refused_complete (owner : SharedBounds) (request : Request) (reason : RefusalReason)
    (refused : refusalReason owner request = some reason) :
    SharedBounds.invoke owner request = .ok
      (⟨⟨request, .Refused reason, .Err ⟨(selected owner request).pair.left⟩⟩, owner⟩ : Reply) := by
  rw [invoke_complete]
  simp [complete, refused]

theorem request_retained (owner : SharedBounds) (request : Request) (returned : Reply)
    (actual : SharedBounds.invoke owner request = .ok returned) :
    returned.invocation.request = request := by
  rw [returned_exact owner request returned actual]
  cases reason : refusalReason owner request <;> simp [complete, reason]

theorem decision_canonical_correlated (owner : SharedBounds) (request : Request) (returned : Reply)
    (actual : SharedBounds.invoke owner request = .ok returned) :
    (returned.invocation.decision = .Accepted ↔
      returned.invocation.canonical = .Ok (selected owner request).pair.left) ∧
    ((∃ reason, returned.invocation.decision = .Refused reason) ↔
      returned.invocation.canonical = .Err ⟨(selected owner request).pair.left⟩) := by
  rw [returned_exact owner request returned actual]
  cases reason : refusalReason owner request <;> simp [complete, reason]

theorem canonical_refusal_unreachable (owner : SharedBounds) (request : Request) (returned : Reply)
    (actual : SharedBounds.invoke owner request = .ok returned) :
    returned.invocation.decision ≠ .Refused .CanonicalRefusal := by
  rw [returned_exact owner request returned actual]
  by_cases unordered : request.lower > request.upper <;>
    by_cases lo : request.lower > (selected owner request).pair.left <;>
    by_cases hi : (selected owner request).pair.right > request.upper <;>
    by_cases zero : owner.allowance.remaining = 0#u32 <;>
    simp [complete, refusalReason, unordered, lo, hi, zero]

theorem other_component_unchanged (owner : SharedBounds) (request : Request) (returned : Reply)
    (actual : SharedBounds.invoke owner request = .ok returned) :
    match request.side with
    | .Left => returned.owner.right = owner.right
    | .Right => returned.owner.left = owner.left := by
  rw [returned_exact owner request returned actual]
  cases side : request.side <;> cases reason : refusalReason owner request <;>
    simp [complete, reason, acceptedOwner, side]

theorem credit_exact (owner : SharedBounds) (request : Request) (returned : Reply)
    (actual : SharedBounds.invoke owner request = .ok returned) :
    returned.owner.allowance.remaining.val =
      if refusalReason owner request = none then owner.allowance.remaining.val - 1
      else owner.allowance.remaining.val := by
  rw [returned_exact owner request returned actual]
  cases reason : refusalReason owner request <;> cases side : request.side <;>
    simp [complete, reason, acceptedOwner, side, debit_val]

theorem complete_valid (owner : SharedBounds) (valid : Valid owner) (request : Request) :
    Valid (complete owner request).owner := by
  cases reason : refusalReason owner request with
  | none =>
    have ordered := (reason_none_iff owner request).mp reason |>.1
    cases side : request.side
    · simpa [complete, reason, acceptedOwner, side, Valid, BoundsObservation.Valid] using
        And.intro ordered valid.2
    · simpa [complete, reason, acceptedOwner, side, Valid, BoundsObservation.Valid] using
        And.intro valid.1 ordered
  | some refusal => simpa [complete, reason] using valid

theorem valid_preserved (owner : SharedBounds) (valid : Valid owner) (request : Request)
    (returned : Reply) (actual : SharedBounds.invoke owner request = .ok returned) :
    Valid returned.owner := by
  rw [returned_exact owner request returned actual]
  exact complete_valid owner valid request

theorem invoke_twice_complete (owner : SharedBounds) (first second : Request) :
    SharedBounds.invoke_twice owner first second = .ok (completeTwice owner first second) := by
  simp only [SharedBounds.invoke_twice, invoke_complete]
  rfl

theorem twice_returned_exact (owner : SharedBounds) (first second : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_twice owner first second = .ok returned) :
    returned = completeTwice owner first second := by
  rw [invoke_twice_complete] at actual
  exact Result.ok.inj actual.symm

theorem twice_actual_threading (owner : SharedBounds) (first second : Request) (returned : TwoReply)
    (actual : SharedBounds.invoke_twice owner first second = .ok returned) :
    ∃ firstReturn secondReturn : Reply,
      SharedBounds.invoke owner first = .ok firstReturn ∧
      SharedBounds.invoke firstReturn.owner second = .ok secondReturn ∧
      returned.first = firstReturn.invocation ∧ returned.second = secondReturn.invocation ∧
      returned.owner = secondReturn.owner := by
  rw [twice_returned_exact owner first second returned actual]
  exact ⟨complete owner first, complete (complete owner first).owner second,
    invoke_complete owner first, invoke_complete (complete owner first).owner second, rfl, rfl, rfl⟩

theorem twice_valid_preserved (owner : SharedBounds) (valid : Valid owner) (first second : Request)
    (returned : TwoReply) (actual : SharedBounds.invoke_twice owner first second = .ok returned) :
    Valid returned.owner := by
  rw [twice_returned_exact owner first second returned actual]
  exact complete_valid _ (complete_valid owner valid first) second

theorem normal_total (owner : SharedBounds) (request : Request) :
    ∃ returned, SharedBounds.invoke owner request = .ok returned :=
  ⟨complete owner request, invoke_complete owner request⟩

theorem no_backend_failure (owner : SharedBounds) (request : Request) (error : Error) :
    SharedBounds.invoke owner request ≠ .fail error := by
  rw [invoke_complete]
  intro impossible
  cases impossible

theorem no_divergence (owner : SharedBounds) (request : Request) :
    SharedBounds.invoke owner request ≠ .div := by
  rw [invoke_complete]
  intro impossible
  cases impossible

/-- Closed initial issuer; this function is excluded from post-issuance futures. -/
theorem issue_complete (leftLower leftUpper rightLower rightUpper credits : U32) :
    shared_bounds_client.issue leftLower leftUpper rightLower rightUpper credits = .ok
      (if leftLower ≤ leftUpper then
        if rightLower ≤ rightUpper then
          .Ok (⟨⟨⟨leftLower, leftUpper⟩⟩, ⟨⟨rightLower, rightUpper⟩⟩, ⟨credits⟩⟩ : SharedBounds)
        else .Err (⟨rightLower, rightUpper⟩ : UnorderedBounds)
      else .Err (⟨leftLower, leftUpper⟩ : UnorderedBounds)) := by
  by_cases leftOrdered : leftLower ≤ leftUpper <;>
    by_cases rightOrdered : rightLower ≤ rightUpper <;>
    simp [shared_bounds_client.issue, BoundsObservation.constructor_exact,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      SharedBounds.from_issued, Allowance.issue, leftOrdered, rightOrdered]

theorem issued_valid (leftLower leftUpper rightLower rightUpper credits : U32)
    (owner : SharedBounds)
    (actual : shared_bounds_client.issue leftLower leftUpper rightLower rightUpper credits =
      .ok (.Ok owner)) : Valid owner := by
  rw [issue_complete] at actual
  by_cases leftOrdered : leftLower ≤ leftUpper <;>
    by_cases rightOrdered : rightLower ≤ rightUpper
  all_goals simp [leftOrdered, rightOrdered] at actual
  subst owner
  exact ⟨leftOrdered, rightOrdered⟩

end Minerva.Verification.Issy.SharedBoundsGenerated

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.observe_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.observe_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.left_membership_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.left_membership_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.right_membership_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.right_membership_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.historical_class_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.historical_class_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.debit_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.debit_val

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.debit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.debit_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.reason_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.reason_none_iff

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.invoke_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.invoke_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.returned_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.returned_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.accepted_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.accepted_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.refused_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.refused_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.request_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.request_retained

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.decision_canonical_correlated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.decision_canonical_correlated

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.canonical_refusal_unreachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.canonical_refusal_unreachable

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.other_component_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.other_component_unchanged

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.credit_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.credit_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.complete_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.complete_valid

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.valid_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.valid_preserved

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.invoke_twice_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.invoke_twice_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.twice_returned_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.twice_returned_exact

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.twice_actual_threading' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.twice_actual_threading

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.twice_valid_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.twice_valid_preserved

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.normal_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.normal_total

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.no_backend_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.no_backend_failure

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.no_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.no_divergence

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.issue_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.issue_complete

/-- info: 'Minerva.Verification.Issy.SharedBoundsGenerated.issued_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGenerated.issued_valid
