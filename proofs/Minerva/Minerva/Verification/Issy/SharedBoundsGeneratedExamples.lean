import Minerva.Verification.Issy.SharedBoundsGenerated

/-! Bounded controls of actual generated returns; no native authority claim. -/

namespace Minerva.Verification.Issy.SharedBoundsGeneratedExamples

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open Minerva.Verification.Issy.SharedBoundsGenerated

def initial (credits : U32) : SharedBounds :=
  ⟨⟨⟨1#u32, 2#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨credits⟩⟩

def identityRequest : Request := ⟨.Left, 1#u32, 2#u32, 17#u32⟩
def expansionRequest : Request := ⟨.Left, 0#u32, 8#u32, 23#u32⟩
def shrinkAfterExpansion : Request := ⟨.Left, 1#u32, 8#u32, 29#u32⟩

theorem identity_debit :
    SharedBounds.invoke (initial (1#u32)) identityRequest = .ok
      (⟨⟨identityRequest, .Accepted, .Ok (1#u32)⟩, initial (0#u32)⟩ : Reply) := by
  rw [invoke_complete]
  rfl

theorem zero_credit_refusal :
    SharedBounds.invoke (initial (0#u32)) expansionRequest = .ok
      (⟨⟨expansionRequest, .Refused .Exhausted, .Err ⟨1#u32⟩⟩, initial (0#u32)⟩ : Reply) := by
  rw [invoke_complete]
  rfl

theorem unordered_precedence :
    SharedBounds.invoke (initial (0#u32)) ⟨.Left, 3#u32, 0#u32, 31#u32⟩ = .ok
      (⟨⟨⟨.Left, 3#u32, 0#u32, 31#u32⟩, .Refused .Unordered, .Err ⟨1#u32⟩⟩,
        initial (0#u32)⟩ : Reply) := by
  rw [invoke_complete]
  rfl

theorem ordered_noncontaining_precedence :
    SharedBounds.invoke (initial (0#u32)) ⟨.Right, 2#u32, 2#u32, 37#u32⟩ = .ok
      (⟨⟨⟨.Right, 2#u32, 2#u32, 37#u32⟩, .Refused .NonContaining, .Err ⟨1#u32⟩⟩,
        initial (0#u32)⟩ : Reply) := by
  rw [invoke_complete]
  rfl

theorem accepted_refused_mixed_sequence :
    SharedBounds.invoke_twice (initial (2#u32)) expansionRequest shrinkAfterExpansion = .ok
      (⟨⟨expansionRequest, .Accepted, .Ok (1#u32)⟩,
        ⟨shrinkAfterExpansion, .Refused .NonContaining, .Err ⟨0#u32⟩⟩,
        ⟨⟨⟨0#u32, 8#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨1#u32⟩⟩⟩ : TwoReply) := by
  rw [invoke_twice_complete]
  rfl

theorem historical_and_fresh_class :
    Observation.historical_class ⟨initial (2#u32)⟩ = .ok .Z2 ∧
    Observation.historical_class ⟨(complete (initial (2#u32)) expansionRequest).owner⟩ = .ok .L1 := by
  constructor <;> rw [historical_class_exact] <;> rfl

theorem retained_payload (returned : Reply)
    (actual : SharedBounds.invoke (initial (2#u32)) expansionRequest = .ok returned) :
    returned.invocation.request.payload = 23#u32 := by
  rw [request_retained _ _ _ actual]
  rfl

theorem issuer_retains_right_refusal :
    shared_bounds_client.issue (1#u32) (2#u32) (9#u32) (4#u32) (1#u32) =
      .ok (.Err (⟨9#u32, 4#u32⟩ : UnorderedBounds)) := by
  rw [issue_complete]
  rfl

end Minerva.Verification.Issy.SharedBoundsGeneratedExamples

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.identity_debit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.identity_debit

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.zero_credit_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.zero_credit_refusal

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.unordered_precedence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.unordered_precedence

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.ordered_noncontaining_precedence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.ordered_noncontaining_precedence

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.accepted_refused_mixed_sequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.accepted_refused_mixed_sequence

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.historical_and_fresh_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.historical_and_fresh_class

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.retained_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.retained_payload

/-- info: 'Minerva.Verification.Issy.SharedBoundsGeneratedExamples.issuer_retains_right_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SharedBoundsGeneratedExamples.issuer_retains_right_refusal
