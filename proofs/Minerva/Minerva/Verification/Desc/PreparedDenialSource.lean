import Minerva.Verification.Desc.PreparedCustody
import Desc.PreparedPool

/-! Initialized local owners at every returning preparation refusal. The witnesses
retain the actual generated calls and helper results; they are not an operational
Rust drop trace. Native attachment and realization of the named cleanup order are
separate obligations. In particular final provider state cannot recover these
transient locals. -/

namespace Minerva.Verification.Desc.PreparedDenial

open Aeneas Aeneas.Std Result affectio
open _root_.Desc.Prepared

private theorem bind_ok {A B : Type} (input : Result A) (next : A → Result B) (value : B) :
    (input >>= next) = ok value ↔ ∃ middle, input = ok middle ∧ next middle = ok value := by
  cases input <;> simp

structure Input (R : Type) where
  store : desc.Store
  program : desc.Program
  owner : desc.Handle
  env : Slice Bool
  limits : desc.prepared.Limits
  storage : R

inductive Phase where
  | admission | prefix | trace | packets | view | resource | faultCumulative | cumulative
  deriving DecidableEq

/-- Paths distinguish the inner history local, the moved first tuple operand,
and the outer history binding. Packet views are nested owners of initialized
packets, not independent source locals. Outcome is not initialized at these cuts. -/
inductive Location where
  | statePrefix | trace | innerHistory | innerPacketView
  | tupleHistory | tuplePacketView | history | packetView | resourcePrefix
  deriving DecidableEq

def Phase.locations : Phase → List Location
  | .admission | .prefix => []
  | .trace => [.statePrefix]
  | .packets | .faultCumulative => [.statePrefix, .trace]
  | .view => [.statePrefix, .trace, .innerHistory]
  | .resource => [.statePrefix, .trace, .tupleHistory, .tuplePacketView]
  | .cumulative => [.statePrefix, .trace, .history, .packetView, .resourcePrefix]

/-- Selected finite, non-failing cleanup policy. The nested view precedes its
packet Vec backing; the resource precedes the outer history. Native source/drop
adequacy is explicit, including the moved tuple operand at resource denial. -/
def Phase.cleanup : Phase → List Location
  | .admission | .prefix => []
  | .trace => [.statePrefix]
  | .packets | .faultCumulative => [.trace, .statePrefix]
  | .view => [.innerHistory, .trace, .statePrefix]
  | .resource => [.tuplePacketView, .tupleHistory, .trace, .statePrefix]
  | .cumulative => [.resourcePrefix, .packetView, .history, .trace, .statePrefix]

theorem Phase.cleanup_eq_reverse (phase : Phase) : phase.cleanup = phase.locations.reverse := by
  cases phase <;> rfl

structure Entered {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R) where
  admission : desc.prepared.Admission
  before : desc.State
  admitted : desc.prepared.admit E input.store input.program input.owner input.env input.limits =
    ok (.Ok admission)
  indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.State)
    input.store.resources input.owner.key = ok before

structure Prefixed {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R)
    extends Entered reserve input where
  storage : R
  reserved : alloc.vec.Vec Bool
  bits : alloc.vec.Vec Bool
  epoch : U64
  allowance : U64
  reservedCall : reserve.booleans input.storage admission.prefix_length = ok (.Ok reserved, storage)
  filled : desc.prepared.fill_prefix reserved before.prefix.deref admission.refusal.isNone
    admission.bit = ok bits
  epochCall : before.epoch + core.convert.num.FromU64Bool.from admission.refusal.isNone = ok epoch
  allowanceCall : before.allowance - core.convert.num.FromU64Bool.from admission.refusal.isNone =
    ok allowance

def Prefixed.state {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    (prefixed : Prefixed reserve input) : desc.State :=
  { prefixed.before with epoch := prefixed.epoch, «prefix» := prefixed.bits, allowance := prefixed.allowance }

structure Traced {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R)
    extends Prefixed reserve input where
  next : R
  reservedTrace : alloc.vec.Vec desc.Event
  tag : desc.Tag
  trace : alloc.vec.Vec desc.Event
  traceCall : reserve.events storage admission.event_count = ok (.Ok reservedTrace, next)
  traceFilled : desc.prepared.fill_trace reservedTrace admission.refusal before.key
    admission.step.kind admission.bit = ok (tag, trace)

structure Historied {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R)
    extends Traced reserve input where
  historyStorage : R
  emptyHistory : alloc.vec.Vec desc.Packet
  nonfault : Schedule.faulted tag = false
  historyCall : reserve.packets next 1#usize = ok (.Ok emptyHistory, historyStorage)

structure Viewed {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R)
    extends Historied reserve input where
  viewStorage : R
  packetView : desc.State
  viewCall : desc.prepared.copy_state reserve toPrefixed.state historyStorage =
    ok (.Ok packetView, viewStorage)
  history : alloc.vec.Vec desc.Packet
  pushed : alloc.vec.Vec.push emptyHistory
    ⟨admission.bit, packetView, ⟨before.epoch, epoch, admission.bit, admission.step.tag⟩⟩ = ok history

structure Resourced {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R)
    extends Viewed reserve input where
  resourceStorage : R
  resource : desc.State
  resourceCall : desc.prepared.copy_state reserve toPrefixed.state viewStorage =
    ok (.Ok resource, resourceStorage)

/-- Each constructor is a particular reached source branch, with its preceding
actual calls and exact initialized values. It assumes no whole error contract. -/
inductive Cut {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R) :
    desc.prepared.PrepareError E → R → Type where
  | admission (error) (call : desc.prepared.admit E input.store input.program input.owner
      input.env input.limits = ok (.Err error)) : Cut reserve input error input.storage
  | prefix (frame : Entered reserve input) (error : E) (next : R)
      (call : reserve.booleans input.storage frame.admission.prefix_length = ok (.Err error, next)) :
      Cut reserve input (.Storage error) next
  | trace (frame : Prefixed reserve input) (error : E) (next : R)
      (call : reserve.events frame.storage frame.admission.event_count = ok (.Err error, next)) :
      Cut reserve input (.Storage error) next
  | packets (frame : Traced reserve input) (nonfault : Schedule.faulted frame.tag = false)
      (error : E) (next : R) (call : reserve.packets frame.next 1#usize = ok (.Err error, next)) :
      Cut reserve input (.Storage error) next
  | view (frame : Historied reserve input) (error : E) (next : R)
      (call : desc.prepared.copy_state reserve frame.toPrefixed.state frame.historyStorage =
        ok (.Err (.Storage error), next)) : Cut reserve input (.Storage error) next
  | resource (frame : Viewed reserve input) (error : E) (next : R)
      (call : desc.prepared.copy_state reserve frame.toPrefixed.state frame.viewStorage =
        ok (.Err (.Storage error), next)) : Cut reserve input (.Storage error) next
  | faultCumulative (frame : Traced reserve input) (fault : Schedule.faulted frame.tag = true)
      (error : E) (next : R)
      (call : desc.prepared.fill_cumulative reserve frame.next frame.admission.trace_length
        input.store.trace.deref frame.trace.deref = ok (.Err (.Storage error), next)) :
      Cut reserve input (.Storage error) next
  | cumulative (frame : Resourced reserve input) (error : E) (next : R)
      (call : desc.prepared.fill_cumulative reserve frame.resourceStorage frame.admission.trace_length
        input.store.trace.deref frame.trace.deref = ok (.Err (.Storage error), next)) :
      Cut reserve input (.Storage error) next

def Cut.phase {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} : Cut reserve input error next → Phase
  | .admission .. => .admission
  | .prefix .. => .prefix
  | .trace .. => .trace
  | .packets .. => .packets
  | .view .. => .view
  | .resource .. => .resource
  | .faultCumulative .. => .faultCumulative
  | .cumulative .. => .cumulative

/-- Acquisition order of the exact reservation-supplied initialized vector
fields at callback denial. Nested packet-view allocations are separate from the
outer packet Vec. Internally created Vec::new() has no birth in this census. -/
def Cut.payloads {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} : Cut reserve input error next → List PreparedCustody.Payload
  | .admission .. | .prefix .. => []
  | .trace frame .. => [.booleans frame.bits]
  | .packets frame .. | .faultCumulative frame .. => [.booleans frame.bits, .events frame.trace]
  | .view frame .. => [.booleans frame.bits, .events frame.trace, .packets frame.emptyHistory]
  | .resource frame .. => [.booleans frame.bits, .events frame.trace,
      .packets frame.history, .booleans frame.packetView.prefix]
  | .cumulative frame .. => [.booleans frame.bits, .events frame.trace,
      .packets frame.history, .booleans frame.packetView.prefix, .booleans frame.resource.prefix]

theorem Cut.locations_length {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} (cut : Cut reserve input error next) :
    cut.payloads.length = cut.phase.locations.length := by
  cases cut <;> rfl

/-- All returning generated errors yield a reached, fully initialized source cut.
Outer failure and divergence have no such return witness. -/
theorem materialize_cut {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R)
    (error : desc.prepared.PrepareError E) (next : R)
    (call : desc.prepared.materialize reserve input.store input.program input.owner input.env
      input.limits input.storage = ok (.Err error, next)) : Nonempty (Cut reserve input error next) := by
  unfold desc.prepared.materialize at call
  obtain ⟨admissionResult, hadmission, call⟩ := (bind_ok _ _ _).mp call
  cases admissionResult with
  | Err error =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at call
    cases call
    exact ⟨.admission error hadmission⟩
  | Ok a =>
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
    obtain ⟨before, indexed, call⟩ := (bind_ok _ _ _).mp call
    let entered : Entered reserve input := ⟨a, before, hadmission, indexed⟩
    obtain ⟨⟨prefixResult, storage1⟩, hpReserve, call⟩ := (bind_ok _ _ _).mp call
    cases prefixResult with
    | Err reason =>
      simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        bind_tc_ok] at call
      cases call
      exact ⟨.prefix entered reason _ hpReserve⟩
    | Ok emptyPrefix =>
      simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok, lift] at call
      obtain ⟨bits, filled, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨epoch, epochCall, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨allowance, allowanceCall, call⟩ := (bind_ok _ _ _).mp call
      let prefixed : Prefixed reserve input :=
        ⟨entered, storage1, emptyPrefix, bits, epoch, allowance, hpReserve, filled, epochCall, allowanceCall⟩
      obtain ⟨⟨traceResult, storage2⟩, htReserve, call⟩ := (bind_ok _ _ _).mp call
      cases traceResult with
      | Err reason =>
        simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          bind_tc_ok] at call
        cases call
        exact ⟨.trace prefixed reason _ htReserve⟩
      | Ok emptyTrace =>
        simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
          bind_tc_ok] at call
        obtain ⟨⟨tag, trace⟩, traceFilled, call⟩ := (bind_ok _ _ _).mp call
        let traced : Traced reserve input := ⟨prefixed, storage2, emptyTrace, tag, trace, htReserve, traceFilled⟩
        obtain ⟨fault, hflag, call⟩ := (bind_ok _ _ _).mp call
        have htag : Schedule.faulted tag = fault := by
          cases tag <;> simpa [desc.Tag.Insts.CoreCmpPartialEqTag.eq,
            desc.Tag.read_discriminant, Schedule.faulted] using hflag
        cases fault with
        | true =>
          simp! only [↓reduceIte] at call
          obtain ⟨⟨cumulativeResult, storage3⟩, hcReserve, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨_, hcError⟩ := Schedule.cumulative_call reserve _ _ _ _ _ _ hcReserve
          cases cumulativeResult with
          | Err reason =>
            obtain ⟨reason, rfl⟩ := hcError reason rfl
            simp! only [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok] at call
            cases call
            exact ⟨.faultCumulative traced htag reason _ hcReserve⟩
          | Ok _ => simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call; cases call
        | false =>
          simp! only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨⟨historyResult, storage3⟩, hhReserve, call⟩ := (bind_ok _ _ _).mp call
          cases historyResult with
          | Err reason =>
            simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              bind_tc_ok] at call
            cases call
            exact ⟨.packets traced htag reason _ hhReserve⟩
          | Ok emptyHistory =>
            let history : Historied reserve input := ⟨traced, storage3, emptyHistory, htag, hhReserve⟩
            simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
              bind_tc_ok] at call
            obtain ⟨⟨viewResult, storage4⟩, hview, call⟩ := (bind_ok _ _ _).mp call
            obtain ⟨_, hvError⟩ := Schedule.copy_state_call reserve _ _ _ _ hview
            cases viewResult with
            | Err reason =>
              obtain ⟨reason, rfl⟩ := hvError reason rfl
              simp! only [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                bind_tc_ok] at call
              cases call
              exact ⟨.view history reason _ hview⟩
            | Ok packetView =>
              simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
              obtain ⟨packets, pushed, call⟩ := (bind_ok _ _ _).mp call
              let viewed : Viewed reserve input := ⟨history, storage4, packetView, hview, packets, pushed⟩
              obtain ⟨⟨resourceResult, storage5⟩, hresource, call⟩ := (bind_ok _ _ _).mp call
              obtain ⟨_, hrError⟩ := Schedule.copy_state_call reserve _ _ _ _ hresource
              cases resourceResult with
              | Err reason =>
                obtain ⟨reason, rfl⟩ := hrError reason rfl
                simp! only [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                  bind_tc_ok] at call
                cases call
                exact ⟨.resource viewed reason _ hresource⟩
              | Ok resource =>
                let resourced : Resourced reserve input := ⟨viewed, storage5, resource, hresource⟩
                simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
                obtain ⟨⟨cumulativeResult, storage6⟩, hcReserve, call⟩ := (bind_ok _ _ _).mp call
                obtain ⟨_, hcError⟩ := Schedule.cumulative_call reserve _ _ _ _ _ _ hcReserve
                cases cumulativeResult with
                | Err reason =>
                  obtain ⟨reason, rfl⟩ := hcError reason rfl
                  simp! only [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    bind_tc_ok] at call
                  cases call
                  exact ⟨.cumulative resourced reason _ hcReserve⟩
                | Ok _ =>
                  simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
                  cases call

theorem factory_cut {R E : Type} (reserve : desc.prepared.Reservation R E) (input : Input R)
    (error : desc.prepared.PrepareError E) (next : R)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve input.store input.program
      input.owner input.env input.limits input.storage = ok (.Err error, back, next)) :
    Nonempty (Cut reserve input error next) ∧ ∀ result, back result = input.store := by
  obtain ⟨materialized, writeback⟩ := factory_error reserve input.store input.program input.owner
    input.env input.limits input.storage next error back call
  exact ⟨materialize_cut reserve input error next materialized, writeback⟩

private theorem tag_flag (tag : desc.Tag) :
    desc.Tag.Insts.CoreCmpPartialEqTag.eq tag .Fault = ok (Schedule.faulted tag) := by
  cases tag <;> simp [desc.Tag.Insts.CoreCmpPartialEqTag.eq,
    desc.Tag.read_discriminant, Schedule.faulted]

/-- The local cut witnesses also reconstruct the actual generated refusal.
They do not add an unavailable error selector to the source. -/
theorem Cut.returns {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} (cut : Cut reserve input error next) :
    desc.prepared.materialize reserve input.store input.program input.owner input.env
      input.limits input.storage = ok (.Err error, next) := by
  cases cut with
  | admission error call =>
    simp [desc.prepared.materialize, call,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | «prefix» frame error next call =>
    simp [desc.prepared.materialize, frame.admitted, frame.indexed, call,
      desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | trace frame error next call =>
    simp [desc.prepared.materialize, frame.admitted, frame.indexed, frame.reservedCall,
      frame.filled, frame.epochCall, frame.allowanceCall, call,
      desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, lift]
  | packets frame nonfault error next call =>
    simp [desc.prepared.materialize, frame.admitted, frame.indexed, frame.reservedCall,
      frame.filled, frame.epochCall, frame.allowanceCall, frame.traceCall,
      frame.traceFilled, tag_flag, nonfault, call, desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, lift]
  | view frame error next call =>
    dsimp only [Prefixed.state] at call
    simp [desc.prepared.materialize, frame.admitted, frame.indexed, frame.reservedCall,
      frame.filled, frame.epochCall, frame.allowanceCall, frame.traceCall,
      frame.traceFilled, tag_flag, frame.nonfault, frame.historyCall,
      call, desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, lift]
  | resource frame error next call =>
    have view := frame.viewCall
    dsimp only [Prefixed.state] at call view
    simp [desc.prepared.materialize, frame.admitted, frame.indexed, frame.reservedCall,
      frame.filled, frame.epochCall, frame.allowanceCall, frame.traceCall,
      frame.traceFilled, tag_flag, frame.nonfault, frame.historyCall,
      view, frame.pushed, call, desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, lift]
  | faultCumulative frame fault error next call =>
    simp [desc.prepared.materialize, frame.admitted, frame.indexed, frame.reservedCall,
      frame.filled, frame.epochCall, frame.allowanceCall, frame.traceCall,
      frame.traceFilled, tag_flag, fault, call, desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, lift]
  | cumulative frame error next call =>
    have view := frame.viewCall
    have resource := frame.resourceCall
    dsimp only [Prefixed.state] at view resource
    simp [desc.prepared.materialize, frame.admitted, frame.indexed, frame.reservedCall,
      frame.filled, frame.epochCall, frame.allowanceCall, frame.traceCall,
      frame.traceFilled, tag_flag, frame.nonfault, frame.historyCall,
      view, frame.pushed, resource, call,
      desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, lift]

theorem Cut.factory_returns {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} (cut : Cut reserve input error next) :
    desc.prepared.prepared_factory_extraction_root reserve input.store input.program input.owner
      input.env input.limits input.storage = ok (.Err error, (fun _ => input.store), next) := by
  simp [desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare, cut.returns]

end Minerva.Verification.Desc.PreparedDenial

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Input' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Input

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Phase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Phase

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Location' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Location

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Phase.locations' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Phase.locations

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Phase.cleanup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Phase.cleanup

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Phase.cleanup_eq_reverse' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Phase.cleanup_eq_reverse

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Entered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Entered

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Prefixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Prefixed

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Prefixed.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Prefixed.state

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Traced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Traced

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Historied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Historied

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Viewed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Viewed

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Resourced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Resourced

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.phase

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.payloads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.payloads

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.locations_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.locations_length

/-- info: 'Minerva.Verification.Desc.PreparedDenial.materialize_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.materialize_cut

/-- info: 'Minerva.Verification.Desc.PreparedDenial.factory_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.factory_cut

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.returns

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.factory_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.factory_returns
