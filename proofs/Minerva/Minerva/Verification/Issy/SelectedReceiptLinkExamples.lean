import Minerva.Verification.Issy.SharedBoundsFollowup
import Minerva.Verification.SelectedReceiptLink

/-! Two presentations of the generated caller that continues after an unordered
refusal. The caller labels are declared logical positions for the same raw run.
Physical registration and live capability supply are external premises. -/

namespace Minerva.Verification.Issy.SelectedReceiptLinkExamples

open Aeneas Aeneas.Std issy_lifecycle bounds shared_bounds
open FiniteReceiptAlignment SelectedReceiptLink SharedBoundsFollowup
open SharedBoundsFutureCore (afterCall calls)
open SharedBoundsGenerated (complete returned_exact)

private def decEqBy {α β : Type} [DecidableEq β] (view : α → β)
    (injective : Function.Injective view) : DecidableEq α :=
  fun x y => decidable_of_iff (view x = view y) ⟨fun h => injective h, congrArg view⟩

local instance : DecidableEq Side := fun x y => by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq RefusalReason := fun x y => by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Decision :=
  decEqBy (fun | .Accepted => none | .Refused reason => some reason)
    (by intro x y; cases x <;> cases y <;> simp)

local instance : DecidableEq Request :=
  decEqBy (fun r => (r.side, r.lower, r.upper, r.payload))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩; simp)

local instance : DecidableEq Bounds :=
  decEqBy (fun b => (b.pair.left, b.pair.right))
    (by rintro ⟨⟨_, _⟩⟩ ⟨⟨_, _⟩⟩; simp)

local instance : DecidableEq SharedBounds :=
  decEqBy (fun o => (o.left, o.right, o.allowance.remaining))
    (by rintro ⟨_, _, ⟨_⟩⟩ ⟨_, _, ⟨_⟩⟩; simp)

local instance : DecidableEq (core.result.Result U32 BoundsRefusal) :=
  decEqBy
    (fun
      | .Ok lower => (Sum.inl lower : U32 ⊕ U32)
      | .Err refusal => .inr refusal.previous_lower)
    (by
      intro x y
      cases x <;> cases y <;> simp
      case Err.Err x y =>
        cases x
        cases y
        simp)

local instance : DecidableEq Invocation :=
  decEqBy (fun i => (i.request, i.decision, i.canonical))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp)

local instance : DecidableEq Reply :=
  decEqBy (fun r => (r.invocation, r.owner))
    (by rintro ⟨_, _⟩ ⟨_, _⟩; simp)

private inductive Caller where
  | captured
  | alternate
  deriving DecidableEq

private structure CompositeMiddle where
  first : Invocation
  owner : SharedBounds
  previousLower : U32
  decision : first.decision = .Refused .Unordered
  canonical : first.canonical = .Err ⟨previousLower⟩
  deriving DecidableEq

private structure SplitMiddle where
  request : Request
  owner : SharedBounds
  previousLower : U32
  deriving DecidableEq

private def SplitMiddle.invocation (m : SplitMiddle) : Invocation :=
  ⟨m.request, .Refused .Unordered, .Err ⟨m.previousLower⟩⟩

private def SplitMiddle.nextRequest (m : SplitMiddle) : Request :=
  ⟨opposite m.request.side, 0#u32, 4294967295#u32, m.previousLower⟩

/-- Projections of the composite return, joined at the first invocation and middle owner. -/
private def Composite : Fibres Caller where
  middle _ := CompositeMiddle
  left _ m := { first : Invocation // first = m.first }
  right _ m := { second : Invocation × SharedBounds //
    second.1.request = followupRequest m.first }

/-- Full replies, indexed by the shaped refusal and its required continuation. -/
private def Split : Fibres Caller where
  middle _ := SplitMiddle
  left _ m := { first : Reply // first.invocation = m.invocation ∧ first.owner = m.owner }
  right _ m := { second : Reply // second.invocation.request = m.nextRequest }

private instance : DecidableEq Composite.Middle :=
  inferInstanceAs (DecidableEq (Σ _ : Caller, CompositeMiddle))

private instance : DecidableEq Split.Middle :=
  inferInstanceAs (DecidableEq (Σ _ : Caller, SplitMiddle))

private instance (m : Composite.Middle) : DecidableEq (Composite.Left m × Composite.Right m) :=
  inferInstanceAs (DecidableEq
    ({ first : Invocation // first = m.2.first } ×
     { second : Invocation × SharedBounds // second.1.request = followupRequest m.2.first }))

private instance (m : Split.Middle) : DecidableEq (Split.Left m × Split.Right m) :=
  inferInstanceAs (DecidableEq
    ({ first : Reply // first.invocation = m.2.invocation ∧ first.owner = m.2.owner } ×
     { second : Reply // second.invocation.request = m.2.nextRequest }))

private instance : DecidableEq Composite.Triple :=
  inferInstanceAs (DecidableEq (Σ m : Composite.Middle, Composite.Left m × Composite.Right m))

private instance : DecidableEq Split.Triple :=
  inferInstanceAs (DecidableEq (Σ m : Split.Middle, Split.Left m × Split.Right m))

private def splitMiddle (m : CompositeMiddle) : SplitMiddle :=
  ⟨m.first.request, m.owner, m.previousLower⟩

private theorem split_invocation (m : CompositeMiddle) : (splitMiddle m).invocation = m.first := by
  rcases m with ⟨⟨request, decision, canonical⟩, owner, lower, hd, hc⟩
  cases hd
  cases hc
  rfl

private theorem split_request (m : CompositeMiddle) :
    followupRequest m.first = (splitMiddle m).nextRequest :=
  refusal_request m.first ⟨m.previousLower⟩ m.canonical

private def transport : Transport Composite Split where
  middle _ := splitMiddle
  left _ m first :=
    ⟨⟨first.val, m.owner⟩, first.property.trans (split_invocation m).symm, rfl⟩
  right _ m second :=
    ⟨⟨second.val.1, second.val.2⟩, second.property.trans (split_request m)⟩

private def compositeRow (caller : Caller) : Composite.Triple :=
  let middle : CompositeMiddle :=
    ⟨refusalReturn.first, (afterCall initial refusalRequest).val, 1#u32, rfl, rfl⟩
  ⟨⟨caller, middle⟩, ⟨refusalReturn.first, rfl⟩,
    ⟨(refusalReturn.second, refusalReturn.owner), rfl⟩⟩

private def firstReply : Reply := complete initial.val refusalRequest

private def secondReply : Reply :=
  complete firstReply.owner (followupRequest firstReply.invocation)

private def splitRow (caller : Caller) : Split.Triple :=
  let middle : SplitMiddle := ⟨firstReply.invocation.request, firstReply.owner, 1#u32⟩
  ⟨⟨caller, middle⟩, ⟨firstReply, rfl, rfl⟩, ⟨secondReply, rfl⟩⟩

private def table {F : Fibres Caller} (row : Caller → F.Triple) : Table F where
  left := [Caller.captured, Caller.alternate].map fun c => ⟨(row c).1, (row c).2.1⟩
  right := [Caller.captured, Caller.alternate].map fun c => ⟨(row c).1, (row c).2.2⟩
  qualifies _ := true

private def experiment {F : Fibres Caller} (source : Table F) : Experiment F F where
  source := source
  transport := ⟨fun _ m => m, fun _ _ first => first, fun _ _ second => second⟩
  targetQualifies _ := true

private def first := experiment (table compositeRow)
private def last := experiment (table splitRow)

private def bridge : Bridge Composite Split where
  transport := transport
  lift row := some (compositeRow row.1.1)

private def wrongBridge : Bridge Composite Split :=
  { bridge with lift := fun _ => some (compositeRow .alternate) }

private def declaredTrace : Trace Composite Composite Split Split :=
  ⟨splitRow .captured, splitRow .captured, compositeRow .captured, compositeRow .captured⟩

private def GeneratedTrace (trace : Trace Composite Composite Split Split) : Prop :=
  let captured : TwoReply := ⟨trace.left.2.1.val, trace.left.2.2.val.1, trace.left.2.2.val.2⟩
  let first := trace.right.2.1.val
  let second := trace.right.2.2.val
  let next := followupRequest first.invocation
  SharedBounds.invoke_with_followup initial.val refusalRequest = .ok captured ∧
  SharedBounds.invoke initial.val refusalRequest = .ok first ∧
  SharedBounds.invoke first.owner next = .ok second ∧
  first.invocation.request = refusalRequest ∧
  first.invocation.decision = .Refused .Unordered ∧
  first.invocation.canonical = .Err ⟨1#u32⟩ ∧
  first.owner = trace.left.1.2.owner ∧
  second.invocation.request = next ∧
  second.invocation.decision = .Accepted ∧
  captured.first = first.invocation ∧
  captured.second = second.invocation ∧
  captured.owner = second.owner ∧
  (afterFollowup initial refusalRequest).val = second.owner ∧
  calls.Path [(refusalRequest, first), (next, second)] initial
    (afterFollowup initial refusalRequest)

private theorem declared_trace_actual : GeneratedTrace declaredTrace := by
  obtain ⟨actualFirst, actualSecond, firstCall, secondCall, firstRequest, secondRequest,
    firstInvocation, secondInvocation, finalOwner⟩ :=
    followup_actual_threading initial.val refusalRequest refusalReturn refusal_followup_complete
  have exactFirst : actualFirst = firstReply := returned_exact _ _ _ firstCall
  subst actualFirst
  have exactSecond : actualSecond = secondReply := returned_exact _ _ _ secondCall
  subst actualSecond
  obtain ⟨endpoint, events, _, path⟩ :=
    followup_actual_path initial refusalRequest refusalReturn refusal_followup_complete
  rw [events, firstInvocation, secondInvocation, finalOwner] at path
  exact ⟨refusal_followup_complete, firstCall, secondCall, firstRequest, rfl, rfl, rfl,
    secondRequest, rfl, firstInvocation, secondInvocation, finalOwner,
    endpoint.trans finalOwner, path⟩

/-- The chosen replay recovers the generated two-call path in both presentations. -/
theorem generated_refusal_selected_replay :
    bridge.check first.target last.source last.target some = true ∧
    ∃ trace, bridge.replay some some (splitRow .captured) = some trace ∧
      LegalPath first bridge last trace ∧ trace.source.1.1 = .captured ∧ GeneratedTrace trace := by
  have checked : bridge.check first.target last.source last.target some = true := by decide
  have valid := (bridge.check_iff first.target last.source last.target some).mp checked
  have firstAligned := (first.check_iff some).mp (by decide)
  have lastAligned := (last.check_iff some).mp (by decide)
  have eligible := (last.target.mem_join_iff (splitRow .captured)).mp (by decide)
  obtain ⟨trace, selected, legal⟩ := valid.replay firstAligned lastAligned _ eligible
  have selectedExact : bridge.replay some some (splitRow .captured) = some declaredTrace := rfl
  have exactTrace : trace = declaredTrace := Option.some.inj (selected.symm.trans selectedExact)
  subst trace
  exact ⟨checked, declaredTrace, selected, legal, rfl, declared_trace_actual⟩

/-- The alternate position has the same generated values and an eligible source row. -/
theorem crosses_logical_caller_rejected :
    (splitRow .captured).1.2 = (splitRow .alternate).1.2 ∧
    (splitRow .captured).2 = (splitRow .alternate).2 ∧
    (splitRow .captured).1.1 ≠ (splitRow .alternate).1.1 ∧
    last.target.Eligible (splitRow .captured) ∧
    first.target.Eligible (compositeRow .alternate) ∧
    wrongBridge.lift (splitRow .captured) = some (compositeRow .alternate) ∧
    wrongBridge.transport.mapTriple (compositeRow .alternate) = splitRow .alternate ∧
    wrongBridge.check first.target last.source last.target some = false :=
  ⟨rfl, rfl, by decide,
    (last.target.mem_join_iff (splitRow .captured)).mp (by decide),
    (first.target.mem_join_iff (compositeRow .alternate)).mp (by decide), rfl, rfl, by decide⟩

end Minerva.Verification.Issy.SelectedReceiptLinkExamples

/-- info: 'Minerva.Verification.Issy.SelectedReceiptLinkExamples.generated_refusal_selected_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SelectedReceiptLinkExamples.generated_refusal_selected_replay

/-- info: 'Minerva.Verification.Issy.SelectedReceiptLinkExamples.crosses_logical_caller_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.SelectedReceiptLinkExamples.crosses_logical_caller_rejected
