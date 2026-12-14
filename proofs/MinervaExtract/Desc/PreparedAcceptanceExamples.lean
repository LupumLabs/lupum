import Desc.PreparedAcceptance

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.AcceptanceExamples

private def take {T : Type} (request : Schedule.Request) (remaining : List Schedule.Request) :
    Result (core.result.Result (alloc.vec.Vec T) Unit × List Schedule.Request) :=
  match remaining with
  | expected :: rest =>
    if request = expected then ok (.Ok (alloc.vec.Vec.new T), rest)
    else ok (.Err (), remaining)
  | [] => ok (.Err (), [])

/-- Logical fixture only; requests are consumed by ordinal and carry no native backing. -/
private def planned : desc.prepared.Reservation (List Schedule.Request) Unit := {
  booleans := fun remaining length => take (.booleans length) remaining
  events := fun remaining length => take (.events length) remaining
  packets := fun remaining length => take (.packets length) remaining }

private theorem take_contents {T : Type} (request : Schedule.Request) (remaining next : List Schedule.Request)
    (values : alloc.vec.Vec T) (call : take request remaining = ok (.Ok values, next)) : values.val = [] := by
  cases remaining with
  | nil => simp [take] at call
  | cons expected rest =>
    by_cases fits : request = expected
    · simp [take, fits] at call
      exact congrArg Subtype.val call.1.symm
    · simp [take, fits] at call

theorem planned_contents : ReservationContents planned := by
  constructor <;> intro remaining length values next call
  · exact take_contents (.booleans length) remaining next values call
  · exact take_contents (.events length) remaining next values call
  · exact take_contents (.packets length) remaining next values call

/-- The provider equations are established before invoking the constructor theorem. -/
theorem planned_calls (requests : List Schedule.Request) :
    Schedule.Calls planned requests (Schedule.accepted requests) [] := by
  induction requests with
  | nil => exact .nil []
  | cons request rest tail =>
    cases request with
    | booleans length =>
      have call : planned.booleans (.booleans length :: rest) length =
          ok (.Ok (alloc.vec.Vec.new Bool), rest) := by simp [planned, take]
      exact .cons (.booleans call) tail
    | events length =>
      have call : planned.events (.events length :: rest) length =
          ok (.Ok (alloc.vec.Vec.new desc.Event), rest) := by simp [planned, take]
      exact .cons (.events call) tail
    | packets length =>
      have call : planned.packets (.packets length :: rest) length =
          ok (.Ok (alloc.vec.Vec.new desc.Packet), rest) := by simp [planned, take]
      exact .cons (.packets call) tail

theorem planned_factory (store : desc.Store) (wf : Wf store) (request : Request)
    (handle : desc.Handle) (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (admitted : desc.prepared.admit Unit store request.program handle request.env limits = ok (.Ok admission)) :
    ∃ before prepared,
      desc.prepared.prepared_factory_extraction_root planned store request.program handle request.env limits
        (Lengths.requests admission) = ok (.Ok prepared, factoryWriteback store, []) ∧
      prepared.store = store ∧ Ready prepared ⟨handle, before⟩ request :=
  Acceptance.factory planned planned_contents store wf request handle limits admission
    (Lengths.requests admission) [] admitted (planned_calls _)

theorem wrong_species_preserves_plan (length : Usize) (rest : List Schedule.Request) :
    planned.booleans (.events length :: rest) length = ok (.Err (), .events length :: rest) := by
  simp [planned, take]

theorem wrong_length_preserves_plan (wanted supplied : Usize) (rest : List Schedule.Request)
    (different : wanted ≠ supplied) :
    planned.booleans (.booleans supplied :: rest) wanted = ok (.Err (), .booleans supplied :: rest) := by
  simp [planned, take, different]

theorem zero_length_consumes_request (rest : List Schedule.Request) :
    planned.booleans (.booleans 0#usize :: rest) 0#usize = ok (.Ok (alloc.vec.Vec.new Bool), rest) := by
  simp [planned, take]

/-- Empty contents alone cannot manufacture an accepting execution. -/
theorem empty_plan_fails (store : desc.Store) (wf : Wf store) (request : Request)
    (handle : desc.Handle) (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (admitted : desc.prepared.admit Unit store request.program handle request.env limits = ok (.Ok admission)) :
    desc.prepared.prepared_factory_extraction_root planned store request.program handle request.env limits [] =
      ok (.Err (.Storage ()), (fun _ => store), []) := by
  obtain ⟨before, checked⟩ := admit_success Unit store request.program handle request.env limits admission admitted
  obtain ⟨current, original, _⟩ := view_ok wf checked.view
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.State)
      store.resources handle.key = ok before := by
    rw [vec_index _ _ (current.slot_lt wf), original]
    rfl
  simp [desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare, desc.prepared.materialize,
    admitted, index, planned, take, desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Desc.Prepared.AcceptanceExamples

/-- info: 'Desc.Prepared.AcceptanceExamples.planned_contents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.AcceptanceExamples.planned_contents

/-- info: 'Desc.Prepared.AcceptanceExamples.planned_calls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.AcceptanceExamples.planned_calls

/-- info: 'Desc.Prepared.AcceptanceExamples.planned_factory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.AcceptanceExamples.planned_factory

/-- info: 'Desc.Prepared.AcceptanceExamples.wrong_species_preserves_plan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.AcceptanceExamples.wrong_species_preserves_plan

/-- info: 'Desc.Prepared.AcceptanceExamples.wrong_length_preserves_plan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.AcceptanceExamples.wrong_length_preserves_plan

/-- info: 'Desc.Prepared.AcceptanceExamples.zero_length_consumes_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.AcceptanceExamples.zero_length_consumes_request

/-- info: 'Desc.Prepared.AcceptanceExamples.empty_plan_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.AcceptanceExamples.empty_plan_fails
