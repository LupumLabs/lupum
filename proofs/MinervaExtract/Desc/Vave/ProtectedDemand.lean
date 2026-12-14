import Desc.PreparedAcceptance
import Desc.Vave.ProtectedFactory
import ResultModel.FiniteDemand

/-!
# Selected protected calls at their actual provider worlds

The observation is the complete protocol store. Provider postconditions remain
explicit; erased buffer contents do not establish native capacity or exit costs.
-/

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.Protected.Demand

open vave.continuation.protected
open MinervaExtract.ResultModel.State.FiniteDemand (Interface Client Compatible Supports)

abbrev World (R : Type) := desc.Store × R

structure Action where
  program : desc.Program
  owner : desc.Handle
  limits : desc.prepared.Limits

def step {R E : Type} (reserve : desc.prepared.Reservation R E)
    (action : Action) (world : World R) :
    MinervaExtract.ResultModel.State.Computation desc.prepared.Receipt (desc.prepared.PrepareError E) (World R) := do
  let (result, provider, store) ←
    (factory reserve).invoke world.2 world.1 action.program action.owner action.limits
  ok (result, (store, provider))

def Valid {R : Type} (provider : R → Prop) (world : World R) : Prop :=
  Wf world.1 ∧ provider world.2

def interface (E : Type) (action : Action) :
    Interface Action desc.prepared.Receipt (desc.prepared.PrepareError E) 1 :=
  .request action (fun _ => .done) (fun _ => .done)

def client {E : Type} (source : owned.continuation.Captured) (first : desc.prepared.Receipt)
    (action : Action) : Client (Execution E) (interface E action) :=
  .request (fun last => .done ⟨source, finish first (.Ok last)⟩)
    (fun error => .done ⟨source, finish first (.Err error)⟩)

theorem client_compatible {E : Type} (source : owned.continuation.Captured)
    (first : desc.prepared.Receipt) (action : Action) :
    Compatible Eq (client (E := E) source first action) (client source first action) :=
  .request (fun _ => .done rfl) (fun _ => .done rfl)

/-- The retained state is tied to the original live view, not a second allocation witness. -/
structure CommitPost (action : Action) (before after : desc.Store)
    (receipt : desc.prepared.Receipt) : Prop where
  raw : desc.Store.run before action.program action.owner (Slice.new Bool) =
    ok (.Ok (receipt.outcome, receipt.owner), after)
  prior : desc.Store.view before action.owner = ok (.Ok receipt.retired_state)
  retired : receipt.retired_trace = before.trace
  wf : Wf after
  stale : desc.Store.view after action.owner = ok (.Err .Stale)

theorem CommitPost.unique {action : Action} {before left right : desc.Store}
    {first second : desc.prepared.Receipt}
    (a : CommitPost action before left first) (b : CommitPost action before right second) :
    first = second ∧ left = right := by
  have raw := a.raw.symm.trans b.raw
  have prior := a.prior.symm.trans b.prior
  have retired := a.retired.trans b.retired.symm
  cases first
  cases second
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at raw prior
  obtain ⟨⟨outcome, owner⟩, store⟩ := raw
  cases outcome
  cases owner
  cases prior
  cases retired
  exact ⟨rfl, store⟩

/-- Source execution exports the renewed authority, or only the frame after a fault. -/
theorem CommitPost.run_post {program : desc.Program} {limits : desc.prepared.Limits}
    {origin : Claim} {frame : List Claim} {before after : desc.Store}
    {receipt : desc.prepared.Receipt}
    (post : CommitPost ⟨program, origin.handle, limits⟩ before after receipt)
    (owns : Owns before (origin :: frame)) (scope : Scoped program)
    (room : StoreRunRoom before program origin.state) :
    RunPost program (Slice.new Bool) origin frame before after receipt.outcome receipt.owner := by
  have judgment := owns.run_judgment program (Slice.new Bool) scope room
  rw [post.raw] at judgment
  exact judgment

/-- Local accepted reservations construct the actual invocation and provider successor. -/
theorem accepted {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Provider : R → Prop} (law : Desc.Prepared.ReservationInvariant reserve Provider)
    (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (before : desc.Store) (wf : Wf before) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission) (initial final : R) (valid : Provider initial)
    (admitted : desc.prepared.admit E before request.program owner request.env limits = ok (.Ok admission))
    (calls : Desc.Prepared.Schedule.Calls reserve initial
      (Desc.Prepared.Schedule.accepted (Desc.Prepared.Lengths.requests admission)) final) :
    ∃ receipt after,
      (factory reserve).invoke initial before request.program owner limits = ok (.Ok receipt, final, after) ∧
      CommitPost ⟨request.program, owner, limits⟩ before after receipt ∧ Provider final := by
  obtain ⟨original, prepared, built, same, ready⟩ := Desc.Prepared.Acceptance.factory_invariant
    reserve law before wf request owner limits admission initial final valid admitted calls
  let receipt := Desc.Prepared.retained prepared ready.bounds
  let after := Desc.Prepared.committed prepared
  have invoke : (factory reserve).invoke initial before request.program owner limits =
      ok (.Ok receipt, final, after) := by
    simp only [factory, ← empty, built, bind_tc_ok, uncurry, Desc.Prepared.commit_eq prepared ready.bounds,
      Desc.Prepared.factoryWriteback]
    rfl
  have raw : desc.Store.run before request.program owner (Slice.new Bool) =
      ok (.Ok (receipt.outcome, receipt.owner), after) := by
    rw [← same, ← empty, ← ready.correspondence, Desc.Prepared.commit_eq prepared ready.bounds]
    rfl
  refine ⟨receipt, after, invoke, ⟨raw, ?_, ?_, ?_, ready.stale⟩, ?_⟩
  · rw [show receipt.retired_state = original from ready.retired_state]
    simpa only [same] using ready.view
  · exact congrArg desc.Store.trace same
  · simpa [Wf, after, Desc.Prepared.committed, vec_set_val, List.length_set, same] using ready.wf
  · exact calls.valid law valid (by
      intro attempt member
      simp only [Desc.Prepared.Schedule.accepted, List.mem_map] at member
      obtain ⟨_, _, rfl⟩ := member
      rfl)

theorem accepted_supports {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Provider : R → Prop} (law : Desc.Prepared.ReservationInvariant reserve Provider)
    (Q : R → R → Prop) (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (before : desc.Store) (wf : Wf before) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission) (initial₁ initial₂ final₁ final₂ : R)
    (valid₁ : Provider initial₁) (valid₂ : Provider initial₂)
    (admitted : desc.prepared.admit E before request.program owner request.env limits = ok (.Ok admission))
    (calls₁ : Desc.Prepared.Schedule.Calls reserve initial₁
      (Desc.Prepared.Schedule.accepted (Desc.Prepared.Lengths.requests admission)) final₁)
    (calls₂ : Desc.Prepared.Schedule.Calls reserve initial₂
      (Desc.Prepared.Schedule.accepted (Desc.Prepared.Lengths.requests admission)) final₂)
    (post : Q final₁ final₂) :
    Supports (step reserve) (Valid Provider) Prod.fst (fun w₁ w₂ => Q w₁.2 w₂.2)
      (interface E ⟨request.program, owner, limits⟩) (before, initial₁) (before, initial₂) := by
  obtain ⟨receipt₁, after₁, first, firstPost, next₁⟩ :=
    accepted reserve law request empty before wf owner limits admission initial₁ final₁ valid₁ admitted calls₁
  obtain ⟨receipt₂, after₂, second, secondPost, next₂⟩ :=
    accepted reserve law request empty before wf owner limits admission initial₂ final₂ valid₂ admitted calls₂
  obtain ⟨rfl, rfl⟩ := firstPost.unique secondPost
  refine ⟨⟨wf, valid₁⟩, ⟨wf, valid₂⟩, rfl, ?_⟩
  simp only [step, first, second, bind_tc_ok, uncurry]
  exact .success ⟨rfl, ⟨⟨firstPost.wf, next₁⟩, ⟨firstPost.wf, next₂⟩, rfl, post⟩⟩

theorem step_return_iff {R E : Type} (reserve : desc.prepared.Reservation R E)
    (action : Action) (before after : desc.Store) (initial final : R)
    (result : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError E)) :
    step reserve action (before, initial) = ok (result, (after, final)) ↔
      (factory reserve).invoke initial before action.program action.owner action.limits =
        ok (result, final, after) := by
  cases call : (factory reserve).invoke initial before action.program action.owner action.limits with
  | ok returned =>
    rcases returned with ⟨value, next, store⟩
    simp [step, call, uncurry, and_comm]
  | fail _ => simp [step, call]
  | div => simp [step, call]

theorem client_run {R E : Type} (reserve : desc.prepared.Reservation R E)
    (source : owned.continuation.Captured) (first : desc.prepared.Receipt)
    (action : Action) (world : World R) :
    MinervaExtract.ResultModel.State.FiniteDemand.run (step reserve) (client source first action) world =
      (do let (result, provider, store) ←
            (factory reserve).invoke world.2 world.1 action.program action.owner action.limits
          ok (.Ok ⟨source, finish first result⟩, (store, provider))) := by
  cases call : (factory reserve).invoke world.2 world.1 action.program action.owner action.limits with
  | ok returned =>
    rcases returned with ⟨value, next, store⟩
    cases value <;> simp [MinervaExtract.ResultModel.State.FiniteDemand.run, client, step, call,
      MinervaExtract.ResultModel.State.handle]
  | fail _ => simp [MinervaExtract.ResultModel.State.FiniteDemand.run, client, step, call,
      MinervaExtract.ResultModel.State.handle]
  | div => simp [MinervaExtract.ResultModel.State.FiniteDemand.run, client, step, call,
      MinervaExtract.ResultModel.State.handle]

/-- A failed first take returns the provider's actual successor without publishing. -/
theorem prefix_denied {R E : Type} (reserve : desc.prepared.Reservation R E)
    (before : desc.Store) (wf : Wf before) (program : desc.Program) (owner : desc.Handle)
    (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (initial final : R) (error : E)
    (admitted : desc.prepared.admit E before program owner (Slice.new Bool) limits = ok (.Ok admission))
    (denied : reserve.booleans initial admission.prefix_length = ok (.Err error, final)) :
    (factory reserve).invoke initial before program owner limits = ok (.Err (.Storage error), final, before) := by
  obtain ⟨original, checked⟩ := Desc.Prepared.admit_success E before program owner (Slice.new Bool)
    limits admission admitted
  obtain ⟨current, value, _⟩ := Desc.view_ok wf checked.view
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.State)
      before.resources owner.key = ok original := by
    rw [vec_index _ _ (current.slot_lt wf), value]
    rfl
  have indexed : before.resources.index_usize owner.key = ok original := by simpa using index
  simp [factory, desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare,
    desc.prepared.materialize, admitted, indexed, denied, desc.prepared.reservation_result,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- Denial preserves the store, but its provider successor needs an explicit validity law. -/
theorem denied_supports {R E : Type} (reserve : desc.prepared.Reservation R E)
    (Provider : R → Prop) (Q : R → R → Prop) (action : Action)
    (before : desc.Store) (wf : Wf before) (initial₁ initial₂ final₁ final₂ : R)
    (valid₁ : Provider initial₁) (valid₂ : Provider initial₂)
    (next₁ : Provider final₁) (next₂ : Provider final₂)
    (error : desc.prepared.PrepareError E) (after₁ after₂ : desc.Store)
    (first : (factory reserve).invoke initial₁ before action.program action.owner action.limits =
      ok (.Err error, final₁, after₁))
    (second : (factory reserve).invoke initial₂ before action.program action.owner action.limits =
      ok (.Err error, final₂, after₂)) (post : Q final₁ final₂) :
    Supports (step reserve) (Valid Provider) Prod.fst (fun w₁ w₂ => Q w₁.2 w₂.2)
      (interface E action) (before, initial₁) (before, initial₂) := by
  have same₁ := factory_denial reserve before action.program action.owner action.limits
    initial₁ final₁ error after₁ first
  have same₂ := factory_denial reserve before action.program action.owner action.limits
    initial₂ final₂ error after₂ second
  subst after₁ after₂
  refine ⟨⟨wf, valid₁⟩, ⟨wf, valid₂⟩, rfl, ?_⟩
  simp only [step, first, second, bind_tc_ok, uncurry]
  exact .refusal ⟨rfl, ⟨⟨wf, next₁⟩, ⟨wf, next₂⟩, rfl, post⟩⟩

/-- The local relation yields calls at the same observed store and actual provider endpoints. -/
theorem supported_calls {R E : Type} (reserve : desc.prepared.Reservation R E)
    (Provider : R → Prop) (Q : R → R → Prop) (action : Action)
    (before : desc.Store) (initial₁ initial₂ : R)
    (worlds : Supports (step reserve) (Valid Provider) Prod.fst (fun w₁ w₂ => Q w₁.2 w₂.2)
      (interface E action) (before, initial₁) (before, initial₂)) :
    ∃ result after final₁ final₂,
      (factory reserve).invoke initial₁ before action.program action.owner action.limits =
        ok (result, final₁, after) ∧
      (factory reserve).invoke initial₂ before action.program action.owner action.limits =
        ok (result, final₂, after) ∧
      Wf after ∧ Provider final₁ ∧ Provider final₂ ∧ Q final₁ final₂ := by
  have related := worlds.2.2.2
  obtain ⟨⟨result₁, ⟨after₁, final₁⟩, first⟩, ⟨result₂, ⟨after₂, final₂⟩, second⟩⟩ := related.returns
  rw [first, second] at related
  have call₁ := (step_return_iff reserve action before after₁ initial₁ final₁ result₁).mp first
  have call₂ := (step_return_iff reserve action before after₂ initial₂ final₂ result₂).mp second
  cases related with
  | success post =>
    rcases post with ⟨rfl, ⟨wf, next₁⟩, ⟨_, next₂⟩, same, post⟩
    cases same
    exact ⟨_, _, _, _, call₁, call₂, wf, next₁, next₂, post⟩
  | refusal post =>
    rcases post with ⟨rfl, ⟨wf, next₁⟩, ⟨_, next₂⟩, same, post⟩
    cases same
    exact ⟨_, _, _, _, call₁, call₂, wf, next₁, next₂, post⟩

def selectedAction (source : owned.continuation.Captured) (checked : Continuation.Checked source)
    (endpoint : vave.Endpoint) (limits : desc.prepared.Limits) : Action :=
  ⟨Source.primitive source.program.«then» (checked.binding endpoint).bit, endpoint.owner, limits⟩

/-- Both dispatches retain the actual producer receipt and use its selected tail. -/
theorem run_supported {R E : Type} (reserve : desc.prepared.Reservation R E)
    (Provider : R → Prop) (Q : R → R → Prop)
    (source : owned.continuation.Captured) (checked : Continuation.Checked source) (bit : Bool)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint))
    (before middle : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial₁ initial₂ second₁ second₂ : R)
    (first₁ : (factory reserve).invoke initial₁ before
      (Source.primitive source.program.first bit) owner limits = ok (.Ok receipt, second₁, middle))
    (first₂ : (factory reserve).invoke initial₂ before
      (Source.primitive source.program.first bit) owner limits = ok (.Ok receipt, second₂, middle))
    (worlds : Supports (step reserve) (Valid Provider) Prod.fst (fun w₁ w₂ => Q w₁.2 w₂.2)
      (interface E (selectedAction source checked endpoint limits)) (middle, second₁) (middle, second₂)) :
    ∃ execution after final₁ final₂,
      run (factory reserve) (Continuation.prepare source bit) before owner limits initial₁ =
        ok (execution, after, final₁) ∧
      run (factory reserve) (Continuation.prepare source bit) before owner limits initial₂ =
        ok (execution, after, final₂) ∧
      Execution.retained execution = ok (some ⟨source, ⟨receipt⟩⟩) ∧
      Wf after ∧ Provider final₁ ∧ Provider final₂ ∧ Q final₁ final₂ := by
  obtain ⟨tail, after, final₁, final₂, tail₁, tail₂, wf, next₁, next₂, post⟩ :=
    supported_calls reserve Provider Q _ middle second₁ second₂ worlds
  refine ⟨⟨source, finish receipt tail⟩, after, final₁, final₂, ?_, ?_, ?_, wf, next₁, next₂, post⟩
  · exact run_continued (factory reserve) source bit checked.count receipt endpoint rep
      (checked.binding endpoint) before middle after owner limits initial₁ second₁ final₁ tail first₁ tail₁
  · exact run_continued (factory reserve) source bit checked.count receipt endpoint rep
      (checked.binding endpoint) before middle after owner limits initial₂ second₂ final₂ tail first₂ tail₂
  · exact (finish_retained source receipt tail).1

/-- Tail admission is established from the actual endpoint and local reservation calls. -/
theorem run_selected_accepted {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Provider : R → Prop} (law : Desc.Prepared.ReservationInvariant reserve Provider)
    (Q : R → R → Prop) (source : owned.continuation.Captured)
    (checked : Continuation.Checked source) (bit : Bool)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint))
    (before middle : desc.Store) (wf : Wf middle) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial₁ initial₂ second₁ second₂ final₁ final₂ : R)
    (valid₁ : Provider second₁) (valid₂ : Provider second₂)
    (first₁ : (factory reserve).invoke initial₁ before
      (Source.primitive source.program.first bit) owner limits = ok (.Ok receipt, second₁, middle))
    (first₂ : (factory reserve).invoke initial₂ before
      (Source.primitive source.program.first bit) owner limits = ok (.Ok receipt, second₂, middle))
    (admission : desc.prepared.Admission)
    (admitted : desc.prepared.admit E middle
      (Source.primitive source.program.«then» (checked.binding endpoint).bit) endpoint.owner
      (Slice.new Bool) limits = ok (.Ok admission))
    (calls₁ : Desc.Prepared.Schedule.Calls reserve second₁
      (Desc.Prepared.Schedule.accepted (Desc.Prepared.Lengths.requests admission)) final₁)
    (calls₂ : Desc.Prepared.Schedule.Calls reserve second₂
      (Desc.Prepared.Schedule.accepted (Desc.Prepared.Lengths.requests admission)) final₂)
    (post : Q final₁ final₂) :
    ∃ execution after,
      run (factory reserve) (Continuation.prepare source bit) before owner limits initial₁ =
        ok (execution, after, final₁) ∧
      run (factory reserve) (Continuation.prepare source bit) before owner limits initial₂ =
        ok (execution, after, final₂) ∧
      Execution.retained execution = ok (some ⟨source, ⟨receipt⟩⟩) ∧
      Wf after ∧ Provider final₁ ∧ Provider final₂ ∧ Q final₁ final₂ := by
  have worlds := accepted_supports reserve law
    (fun left right => left = final₁ ∧ right = final₂ ∧ Q left right)
    (Source.request source.program.«then» (checked.binding endpoint).bit) rfl middle wf endpoint.owner limits
    admission second₁ second₂ final₁ final₂ valid₁ valid₂ admitted calls₁ calls₂ ⟨rfl, rfl, post⟩
  obtain ⟨execution, after, next₁, next₂, run₁, run₂, retained, wf, valid₁, valid₂, rfl, rfl, post⟩ :=
    run_supported reserve Provider (fun left right => left = final₁ ∧ right = final₂ ∧ Q left right)
      source checked bit receipt endpoint rep before middle owner limits
      initial₁ initial₂ second₁ second₂ first₁ first₂ worlds
  exact ⟨execution, after, run₁, run₂, retained, wf, valid₁, valid₂, post⟩

end Desc.Vave.Protected.Demand

/-- info: 'Desc.Vave.Protected.Demand.World' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.World

/-- info: 'Desc.Vave.Protected.Demand.Action' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.Action

/-- info: 'Desc.Vave.Protected.Demand.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.step

/-- info: 'Desc.Vave.Protected.Demand.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.Valid

/-- info: 'Desc.Vave.Protected.Demand.interface' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.interface

/-- info: 'Desc.Vave.Protected.Demand.client' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.client

/-- info: 'Desc.Vave.Protected.Demand.client_compatible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.client_compatible

/-- info: 'Desc.Vave.Protected.Demand.CommitPost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.CommitPost

/-- info: 'Desc.Vave.Protected.Demand.CommitPost.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.CommitPost.unique

/-- info: 'Desc.Vave.Protected.Demand.CommitPost.run_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.CommitPost.run_post

/-- info: 'Desc.Vave.Protected.Demand.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.accepted

/-- info: 'Desc.Vave.Protected.Demand.accepted_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.accepted_supports

/-- info: 'Desc.Vave.Protected.Demand.step_return_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.step_return_iff

/-- info: 'Desc.Vave.Protected.Demand.client_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.client_run

/-- info: 'Desc.Vave.Protected.Demand.prefix_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.prefix_denied

/-- info: 'Desc.Vave.Protected.Demand.denied_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.denied_supports

/-- info: 'Desc.Vave.Protected.Demand.supported_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.supported_calls

/-- info: 'Desc.Vave.Protected.Demand.selectedAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.selectedAction

/-- info: 'Desc.Vave.Protected.Demand.run_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.run_supported

/-- info: 'Desc.Vave.Protected.Demand.run_selected_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.Demand.run_selected_accepted
