import Desc.PreparedFactory

/-! Returning primitive-call chains and transcript projections. Evaluator failure and divergence,
physical capacity, implicit vector growth, and release costs are outside this contract. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Schedule

/-- A requested number of elements, not a byte count or allocated capacity. -/
inductive Request where
  | booleans (length : Usize)
  | events (length : Usize)
  | packets (length : Usize)
  deriving DecidableEq

/-- Returning denials remain in the transcript. -/
structure Attempt where
  request : Request
  accepted : Bool
  deriving DecidableEq

def attempt {T E : Type} (request : Request) (result : core.result.Result T E) : Attempt :=
  ⟨request, match result with | .Ok _ => true | .Err _ => false⟩

/-- Ghost instrumentation; the provider's returned state and result pass through unchanged. -/
def audited {R E : Type} (reserve : desc.prepared.Reservation R E) :
    desc.prepared.Reservation (R × List Attempt) E := {
  booleans := fun (storage, log) length => do
    let (result, next) ← reserve.booleans storage length
    ok (result, (next, log ++ [attempt (.booleans length) result]))
  events := fun (storage, log) length => do
    let (result, next) ← reserve.events storage length
    ok (result, (next, log ++ [attempt (.events length) result]))
  packets := fun (storage, log) length => do
    let (result, next) ← reserve.packets storage length
    ok (result, (next, log ++ [attempt (.packets length) result])) }

structure Tracks {R E : Type} (reserve : desc.prepared.Reservation R E)
    (log : R → List Attempt) : Prop where
  booleans : ∀ storage length result next,
    reserve.booleans storage length = ok (result, next) →
    log next = log storage ++ [attempt (.booleans length) result]
  events : ∀ storage length result next,
    reserve.events storage length = ok (result, next) →
    log next = log storage ++ [attempt (.events length) result]
  packets : ∀ storage length result next,
    reserve.packets storage length = ok (result, next) →
    log next = log storage ++ [attempt (.packets length) result]

/-- An actual returning primitive call, including its returned vector and provider state. -/
inductive Call {R E : Type} (reserve : desc.prepared.Reservation R E) :
    R → Attempt → R → Prop where
  | booleans {storage length result next}
      (call : reserve.booleans storage length = ok (result, next)) :
      Call reserve storage (attempt (.booleans length) result) next
  | events {storage length result next}
      (call : reserve.events storage length = ok (result, next)) :
      Call reserve storage (attempt (.events length) result) next
  | packets {storage length result next}
      (call : reserve.packets storage length = ok (result, next)) :
      Call reserve storage (attempt (.packets length) result) next

inductive Calls {R E : Type} (reserve : desc.prepared.Reservation R E) :
    R → List Attempt → R → Prop where
  | nil (storage) : Calls reserve storage [] storage
  | cons {storage step middle rest next}
      (first : Call reserve storage step middle) (tail : Calls reserve middle rest next) :
      Calls reserve storage (step :: rest) next

theorem Call.valid {R E : Type} {reserve : desc.prepared.Reservation R E}
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid)
    {storage step next} (call : Call reserve storage step next)
    (valid : Valid storage) (accepted : step.accepted = true) : Valid next := by
  cases call with
  | booleans call =>
      rename_i result
      cases result with
      | Ok values => exact (law.booleans _ _ _ _ valid call).2
      | Err _ => cases accepted
  | events call =>
      rename_i result
      cases result with
      | Ok values => exact (law.events _ _ _ _ valid call).2
      | Err _ => cases accepted
  | packets call =>
      rename_i result
      cases result with
      | Ok values => exact (law.packets _ _ _ _ valid call).2
      | Err _ => cases accepted

/-- Only successful transfers preserve this invariant; denials need their own postcondition. -/
theorem Calls.valid {R E : Type} {reserve : desc.prepared.Reservation R E}
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid)
    {storage steps next} (calls : Calls reserve storage steps next)
    (valid : Valid storage) (accepted : ∀ step ∈ steps, step.accepted = true) : Valid next := by
  induction calls with
  | nil => exact valid
  | cons first tail ih =>
      exact ih (first.valid law valid (accepted _ (by simp)))
        (fun step member => accepted step (by simp [member]))

theorem Call.trace {R E : Type} {reserve : desc.prepared.Reservation R E}
    (log : R → List Attempt) (tracks : Tracks reserve log)
    {storage step next} (call : Call reserve storage step next) :
    log next = log storage ++ [step] := by
  cases call with
  | booleans call => exact tracks.booleans _ _ _ _ call
  | events call => exact tracks.events _ _ _ _ call
  | packets call => exact tracks.packets _ _ _ _ call

theorem Calls.trace {R E : Type} {reserve : desc.prepared.Reservation R E}
    (log : R → List Attempt) (tracks : Tracks reserve log)
    {storage steps next} (calls : Calls reserve storage steps next) :
    log next = log storage ++ steps := by
  induction calls with
  | nil => simp
  | cons first tail ih => simp [ih, first.trace log tracks, List.append_assoc]

theorem Calls.append {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage first middle second next}
    (prior : Calls reserve storage first middle) (suffix : Calls reserve middle second next) :
    Calls reserve storage (first ++ second) next := by
  induction prior with
  | nil => exact suffix
  | cons first tail ih => exact .cons first (ih suffix)

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

theorem audited_tracks {R E : Type} (reserve : desc.prepared.Reservation R E) :
    Tracks (audited reserve) Prod.snd := by
  constructor <;> intro storage length result next call <;>
    simp only [audited] at call <;>
    obtain ⟨⟨value, provider⟩, _, returned⟩ := (bind_ok _ _ _).mp call <;>
    cases returned <;> rfl

theorem audited_contents {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) : ReservationContents (audited reserve) := by
  constructor
  all_goals
    intro storage length values next call
    simp only [audited] at call
    obtain ⟨⟨value, provider⟩, reserved, returned⟩ := (bind_ok _ _ _).mp call
    cases returned
  · exact law.booleans _ _ _ _ reserved
  · exact law.events _ _ _ _ reserved
  · exact law.packets _ _ _ _ reserved

/-- The copied prefix length comes from the actual constructed state. -/
def requests (admission : desc.prepared.Admission) (copyLength : Usize) (fault : Bool) : List Request :=
  [.booleans admission.prefix_length, .events admission.event_count] ++
    (if fault then [] else [.packets 1#usize, .booleans copyLength, .booleans copyLength]) ++
    [.events admission.trace_length]

def accepted (requests : List Request) : List Attempt :=
  requests.map (fun request => ⟨request, true⟩)

def faulted : desc.Tag → Bool
  | .Fault => true
  | .Ok | .Refusal => false

/-- A returning attempt either admits nothing, completes its path, or denies a request prefix. -/
inductive Path {E : Type}
    (admission : Result (core.result.Result desc.prepared.Admission (desc.prepared.PrepareError E))) :
    core.result.Result desc.prepared.Materialized (desc.prepared.PrepareError E) → List Attempt → Prop
  | rejected (error) (call : admission = ok (.Err error)) : Path admission (.Err error) []
  | complete (a ready) (call : admission = ok (.Ok a)) :
      Path admission (.Ok ready)
        (accepted (requests a (alloc.vec.Vec.len ready.state.prefix) (faulted ready.outcome.tag)))
  | denied (a copyLength fault prior request suffix error)
      (call : admission = ok (.Ok a))
      (split : requests a copyLength fault = prior ++ request :: suffix) :
      Path admission (.Err (.Storage error)) (accepted prior ++ [⟨request, false⟩])

theorem requests_length (a : desc.prepared.Admission) (copyLength : Usize) (fault : Bool) :
    (requests a copyLength fault).length = if fault then 3 else 6 := by
  cases fault <;> simp [requests]

theorem Path.length_le {E : Type}
    {admission : Result (core.result.Result desc.prepared.Admission (desc.prepared.PrepareError E))}
    {result log} (path : Path admission result log) : log.length ≤ 6 := by
  cases path with
  | rejected => simp
  | complete a ready =>
    simp only [accepted, List.length_map, requests_length]
    split <;> omega
  | denied a copyLength fault prior request suffix error call split =>
    have length := congrArg List.length split
    simp only [requests_length, List.length_append, List.length_cons] at length
    simp only [accepted, List.length_append, List.length_map, List.length_singleton]
    split at length <;> omega

/-- Separate element species prevent silently treating packet entries as Boolean entries. -/
structure Demand where
  booleans : Nat
  events : Nat
  packets : Nat
  deriving DecidableEq

def demand : List Request → Demand
  | [] => ⟨0, 0, 0⟩
  | .booleans n :: rest => let d := demand rest; { d with booleans := n.val + d.booleans }
  | .events n :: rest => let d := demand rest; { d with events := n.val + d.events }
  | .packets n :: rest => let d := demand rest; { d with packets := n.val + d.packets }

theorem requests_demand (a : desc.prepared.Admission) (copyLength : Usize) (fault : Bool) :
    demand (requests a copyLength fault) =
      ⟨a.prefix_length.val + (if fault then 0 else 2 * copyLength.val),
       a.event_count.val + a.trace_length.val, if fault then 0 else 1⟩ := by
  cases fault <;> simp [requests, demand, Nat.succ_mul]

/-- Historically successful requests; no liveness or release claim. -/
def successfulRequests (log : List Attempt) : List Request :=
  log.filterMap (fun step => if step.accepted then some step.request else none)

theorem successfulRequests_complete (work : List Request) : successfulRequests (accepted work) = work := by
  induction work with
  | nil => rfl
  | cons first rest ih => simp [successfulRequests, accepted] at ih ⊢

theorem successfulRequests_denial (work : List Request) (request : Request) :
    successfulRequests (accepted work ++ [⟨request, false⟩]) = work := by
  simp only [successfulRequests, List.filterMap_append]
  simpa [successfulRequests] using successfulRequests_complete work

theorem successfulRequests_append (first second : List Attempt) :
    successfulRequests (first ++ second) = successfulRequests first ++ successfulRequests second := by
  simp [successfulRequests]

theorem Path.error_requests {E : Type}
    {admission : Result (core.result.Result desc.prepared.Admission (desc.prepared.PrepareError E))}
    {error log} (path : Path admission (.Err error) log) :
    log = [] ∨ ∃ work request reason, error = .Storage reason ∧
      log = accepted work ++ [⟨request, false⟩] ∧ successfulRequests log = work := by
  cases path with
  | rejected => exact Or.inl rfl
  | denied a copyLength fault prior request suffix reason call split =>
    exact Or.inr ⟨prior, request, reason, rfl, rfl, successfulRequests_denial prior request⟩

theorem copy_state_call {R E : Type} (reserve : desc.prepared.Reservation R E)
    (state : desc.State)
    (storage next : R) (result : core.result.Result desc.State (desc.prepared.PrepareError E))
    (call : desc.prepared.copy_state reserve state storage = ok (result, next)) :
    Call reserve storage ⟨.booleans (alloc.vec.Vec.len state.prefix),
      match result with | .Ok _ => true | .Err _ => false⟩ next ∧
    (∀ error, result = .Err error → ∃ reason, error = .Storage reason) := by
  unfold desc.prepared.copy_state at call
  obtain ⟨⟨reserved, provider⟩, reservation, call⟩ := (bind_ok _ _ _).mp call
  have recorded := Call.booleans reservation
  cases reserved with
  | Err error =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at call
    cases call
    exact ⟨recorded, by intro _ same; cases same; exact ⟨error, rfl⟩⟩
  | Ok values =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at call
    obtain ⟨copied, _, call⟩ := (bind_ok _ _ _).mp call
    cases call
    exact ⟨recorded, by simp⟩

theorem cumulative_call {R E : Type} (reserve : desc.prepared.Reservation R E)
    (length : Usize) (before extra : Slice desc.Event)
    (storage next : R) (result : core.result.Result (alloc.vec.Vec desc.Event) (desc.prepared.PrepareError E))
    (call : desc.prepared.fill_cumulative reserve storage length before extra = ok (result, next)) :
    Call reserve storage ⟨.events length,
      match result with | .Ok _ => true | .Err _ => false⟩ next ∧
    (∀ error, result = .Err error → ∃ reason, error = .Storage reason) := by
  unfold desc.prepared.fill_cumulative at call
  obtain ⟨⟨reserved, provider⟩, reservation, call⟩ := (bind_ok _ _ _).mp call
  have recorded := Call.events reservation
  cases reserved with
  | Err error =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at call
    cases call
    exact ⟨recorded, by intro _ same; cases same; exact ⟨error, rfl⟩⟩
  | Ok values =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at call
    obtain ⟨copied, _, call⟩ := (bind_ok _ _ _).mp call
    obtain ⟨appended, _, call⟩ := (bind_ok _ _ _).mp call
    cases call
    exact ⟨recorded, by simp⟩

theorem materialize_path {R E : Type} (reserve : desc.prepared.Reservation R E)
    (store : desc.Store) (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R)
    (result : core.result.Result desc.prepared.Materialized (desc.prepared.PrepareError E))
    (call : desc.prepared.materialize reserve store program handle env limits storage = ok (result, next)) :
    ∃ added, Calls reserve storage added next ∧
      Path (desc.prepared.admit E store program handle env limits) result added := by
  unfold desc.prepared.materialize at call
  obtain ⟨admissionResult, hadmission, call⟩ := (bind_ok _ _ _).mp call
  cases admissionResult with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at call
    cases call
    exact ⟨[], .nil _, .rejected error hadmission⟩
  | Ok a =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
    obtain ⟨before, _, call⟩ := (bind_ok _ _ _).mp call
    obtain ⟨⟨prefixResult, storage1⟩, hpReserve, call⟩ := (bind_ok _ _ _).mp call
    have hpCall := Call.booleans hpReserve
    cases prefixResult with
    | Err error =>
      simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok] at call
      cases call
      exact ⟨_, .cons hpCall (.nil _), .denied a 0#usize false [] _ _ error hadmission rfl⟩
    | Ok emptyPrefix =>
      simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok, lift] at call
      obtain ⟨bits, _, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨epoch, _, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨allowance, _, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨⟨traceResult, storage2⟩, htReserve, call⟩ := (bind_ok _ _ _).mp call
      have htCall := Call.events htReserve
      cases traceResult with
      | Err error =>
        simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok] at call
        cases call
        refine ⟨_, ?_, .denied a 0#usize false [.booleans a.prefix_length] _ _ error hadmission rfl⟩
        simpa [accepted, attempt] using
          Calls.cons hpCall (.cons htCall (.nil _))
      | Ok emptyTrace =>
        simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
          bind_tc_ok] at call
        obtain ⟨⟨tag, trace⟩, _, call⟩ := (bind_ok _ _ _).mp call
        obtain ⟨fault, hflag, call⟩ := (bind_ok _ _ _).mp call
        have htag : faulted tag = fault := by
          cases tag <;> simpa [desc.Tag.Insts.CoreCmpPartialEqTag.eq,
            desc.Tag.read_discriminant, faulted] using hflag
        cases fault with
        | true =>
          simp! only [↓reduceIte] at call
          obtain ⟨⟨cumulativeResult, storage3⟩, hcReserve, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨hcCall, hcError⟩ := cumulative_call reserve _ _ _ _ _ _ hcReserve
          cases cumulativeResult with
          | Err error =>
            obtain ⟨reason, rfl⟩ := hcError error rfl
            simp! only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok] at call
            cases call
            refine ⟨_, ?_, .denied a (alloc.vec.Vec.len bits) true
              [.booleans a.prefix_length, .events a.event_count] _ [] reason hadmission rfl⟩
            simpa [accepted, attempt] using
              Calls.cons hpCall (.cons htCall (.cons hcCall (.nil _)))
          | Ok cumulative =>
            simp! only [core.result.Result.Insts.CoreOpsTry.branch,
              bind_tc_ok] at call
            cases call
            refine ⟨_, ?_, .complete a _ hadmission⟩
            simpa [requests, accepted, attempt, htag] using
              Calls.cons hpCall (.cons htCall (.cons hcCall (.nil _)))
        | false =>
          simp! only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨⟨historyResult, storage3⟩, hhReserve, call⟩ := (bind_ok _ _ _).mp call
          have hhCall := Call.packets hhReserve
          cases historyResult with
          | Err error =>
            simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok] at call
            cases call
            refine ⟨_, ?_, .denied a (alloc.vec.Vec.len bits) false
              [.booleans a.prefix_length, .events a.event_count] _ _ error hadmission rfl⟩
            simpa [accepted, attempt] using
              Calls.cons hpCall (.cons htCall (.cons hhCall (.nil _)))
          | Ok emptyHistory =>
            simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
              bind_tc_ok] at call
            obtain ⟨⟨viewResult, storage4⟩, hview, call⟩ := (bind_ok _ _ _).mp call
            obtain ⟨hvCall, hvError⟩ := copy_state_call reserve _ _ _ _ hview
            cases viewResult with
            | Err error =>
              obtain ⟨reason, rfl⟩ := hvError error rfl
              simp! only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                bind_tc_ok] at call
              cases call
              refine ⟨_, ?_, .denied a (alloc.vec.Vec.len bits) false
                [.booleans a.prefix_length, .events a.event_count, .packets 1#usize] _ _ reason hadmission rfl⟩
              simpa [accepted, attempt] using
                Calls.cons hpCall (.cons htCall (.cons hhCall (.cons hvCall (.nil _))))
            | Ok packetView =>
              simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
              obtain ⟨history, _, call⟩ := (bind_ok _ _ _).mp call
              obtain ⟨⟨resourceResult, storage5⟩, hresource, call⟩ := (bind_ok _ _ _).mp call
              obtain ⟨hrCall, hrError⟩ := copy_state_call reserve _ _ _ _ hresource
              cases resourceResult with
              | Err error =>
                obtain ⟨reason, rfl⟩ := hrError error rfl
                simp! only [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  bind_tc_ok] at call
                cases call
                refine ⟨_, ?_, .denied a (alloc.vec.Vec.len bits) false
                  [.booleans a.prefix_length, .events a.event_count, .packets 1#usize,
                    .booleans (alloc.vec.Vec.len bits)] _ _ reason hadmission rfl⟩
                simpa [accepted, attempt] using
                  Calls.cons hpCall (.cons htCall (.cons hhCall (.cons hvCall (.cons hrCall (.nil _)))))
              | Ok resource =>
                simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
                obtain ⟨⟨cumulativeResult, storage6⟩, hcReserve, call⟩ := (bind_ok _ _ _).mp call
                obtain ⟨hcCall, hcError⟩ := cumulative_call reserve _ _ _ _ _ _ hcReserve
                cases cumulativeResult with
                | Err error =>
                  obtain ⟨reason, rfl⟩ := hcError error rfl
                  simp! only [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    bind_tc_ok] at call
                  cases call
                  refine ⟨_, ?_, .denied a (alloc.vec.Vec.len bits) false
                    [.booleans a.prefix_length, .events a.event_count, .packets 1#usize,
                      .booleans (alloc.vec.Vec.len bits), .booleans (alloc.vec.Vec.len bits)]
                    _ [] reason hadmission rfl⟩
                  simpa [accepted, attempt] using
                    Calls.cons hpCall (.cons htCall (.cons hhCall (.cons hvCall (.cons hrCall (.cons hcCall (.nil _))))))
                | Ok cumulative =>
                  simp! only [core.result.Result.Insts.CoreOpsTry.branch,
                    bind_tc_ok] at call
                  cases call
                  refine ⟨_, ?_, .complete a _ hadmission⟩
                  simpa [requests, accepted, attempt, htag] using
                    Calls.cons hpCall (.cons htCall (.cons hhCall (.cons hvCall (.cons hrCall (.cons hcCall (.nil _))))))

end Desc.Prepared.Schedule

/-- info: 'Desc.Prepared.Schedule.Request' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Request

/-- info: 'Desc.Prepared.Schedule.Attempt' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Attempt

/-- info: 'Desc.Prepared.Schedule.attempt' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.attempt

/-- info: 'Desc.Prepared.Schedule.audited' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.audited

/-- info: 'Desc.Prepared.Schedule.Tracks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Tracks

/-- info: 'Desc.Prepared.Schedule.audited_tracks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.audited_tracks

/-- info: 'Desc.Prepared.Schedule.audited_contents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.audited_contents

/-- info: 'Desc.Prepared.Schedule.requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.requests

/-- info: 'Desc.Prepared.Schedule.accepted' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.accepted

/-- info: 'Desc.Prepared.Schedule.faulted' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.faulted

/-- info: 'Desc.Prepared.Schedule.Path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Path

/-- info: 'Desc.Prepared.Schedule.requests_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.requests_length

/-- info: 'Desc.Prepared.Schedule.Path.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Path.length_le

/-- info: 'Desc.Prepared.Schedule.Demand' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Demand

/-- info: 'Desc.Prepared.Schedule.demand' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.demand

/-- info: 'Desc.Prepared.Schedule.requests_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.requests_demand

/-- info: 'Desc.Prepared.Schedule.successfulRequests' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.successfulRequests

/-- info: 'Desc.Prepared.Schedule.successfulRequests_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.successfulRequests_complete

/-- info: 'Desc.Prepared.Schedule.successfulRequests_denial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.successfulRequests_denial

/-- info: 'Desc.Prepared.Schedule.successfulRequests_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.successfulRequests_append

/-- info: 'Desc.Prepared.Schedule.Path.error_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Path.error_requests

/-- info: 'Desc.Prepared.Schedule.copy_state_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.copy_state_call

/-- info: 'Desc.Prepared.Schedule.materialize_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.materialize_path

/-- info: 'Desc.Prepared.Schedule.Call' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Call
/-- info: 'Desc.Prepared.Schedule.Calls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Calls
/-- info: 'Desc.Prepared.Schedule.Call.trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Call.trace
/-- info: 'Desc.Prepared.Schedule.Calls.trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Calls.trace
/-- info: 'Desc.Prepared.Schedule.Calls.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Calls.append

/-- info: 'Desc.Prepared.Schedule.cumulative_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.cumulative_call

/-- info: 'Desc.Prepared.Schedule.Call.valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Call.valid

/-- info: 'Desc.Prepared.Schedule.Calls.valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Schedule.Calls.valid
