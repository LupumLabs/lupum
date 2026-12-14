import Desc.Prepared
import Desc.PreparedFill
import Desc.SingleStep

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc.Prepared

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

structure Admitted (store : desc.Store) (program : desc.Program) (handle : desc.Handle)
    (env : Slice Bool) (before : desc.State) (admission : desc.prepared.Admission) : Prop where
  view : desc.Store.view store handle = ok (.Ok before)
  environment : env.val.length = program.arity.val
  renewed : admission.renewed = { handle with lease := admission.renewed.lease }
  generation : admission.renewed.lease.val = handle.lease.val + 1
  single : program.steps.val = [admission.step]
  argument : desc.prepared.closed_argument admission.step.term env = ok admission.bit
  refusal : desc.prepared.initial_refusal before.allowance before.epoch = ok admission.refusal

theorem admit_success (E : Type) (store : desc.Store) (program : desc.Program)
    (handle : desc.Handle) (env : Slice Bool) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission)
    (call : desc.prepared.admit E store program handle env limits = ok (.Ok admission)) :
    ∃ before, Admitted store program handle env before admission := by
  unfold desc.prepared.admit at call
  obtain ⟨view, hv, call⟩ := (bind_ok _ _ _).mp call
  cases view with
  | Err error => simp at call
  | Ok before =>
    dsimp only at call
    split at call
    · simp at call
    · rename_i environment
      have henvironment : env.val.length = program.arity.val := by simpa using environment
      cases hl : U64.checked_add handle.lease 1#u64 with
      | none => simp [lift, hl] at call
      | some lease =>
        simp only [lift, hl, bind_tc_ok] at call
        have hlease := U64.checked_add_bv_spec handle.lease 1#u64
        rw [hl] at hlease
        split at call
        · simp at call
        · rename_i count
          have hcount : program.steps.val.length = 1 := by simpa using count
          obtain ⟨step, single⟩ : ∃ step, program.steps.val = [step] := by
            cases hs : program.steps.val <;> simp_all
          have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.Step)
              program.steps 0#usize = ok step := by
            simpa [single] using vec_index program.steps 0#usize (by simp [single])
          simp only [index, bind_tc_ok] at call
          obtain ⟨bit, hb, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨refusal, hr, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨events, he, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨length, hp, call⟩ := (bind_ok _ _ _).mp call
          cases length with
          | none => simp at call
          | some length =>
            obtain ⟨traceLength, ht, call⟩ := (bind_ok _ _ _).mp call
            cases traceLength with
            | none => simp at call
            | some traceLength =>
              cases call
              exact ⟨before, hv, henvironment, rfl, by simpa using hlease.2.1,
                single, hb, hr⟩

theorem closed_argument_read (term : desc.Term) (env : Slice Bool) (bit : Bool)
    (call : desc.prepared.closed_argument term env = ok bit)
    (prior : desc.Packet) (state : desc.State) : desc.read term env prior state = ok bit := by
  cases term <;> simp_all [desc.prepared.closed_argument, desc.read]

/-- Logical contents only. Physical capacity and allocator acceptance are separate premises. -/
structure ReservationContents {R E : Type} (reserve : desc.prepared.Reservation R E) : Prop where
  booleans : ∀ storage length values next,
    reserve.booleans storage length = ok (.Ok values, next) → values.val = []
  events : ∀ storage length values next,
    reserve.events storage length = ok (.Ok values, next) → values.val = []
  packets : ∀ storage length values next,
    reserve.packets storage length = ok (.Ok values, next) → values.val = []

/-- A successful transfer returns empty contents and preserves the admitted provider invariant. -/
structure ReservationInvariant {R E : Type} (reserve : desc.prepared.Reservation R E)
    (Valid : R → Prop) : Prop where
  booleans : ∀ storage length values next, Valid storage →
    reserve.booleans storage length = ok (.Ok values, next) → values.val = [] ∧ Valid next
  events : ∀ storage length values next, Valid storage →
    reserve.events storage length = ok (.Ok values, next) → values.val = [] ∧ Valid next
  packets : ∀ storage length values next, Valid storage →
    reserve.packets storage length = ok (.Ok values, next) → values.val = [] ∧ Valid next

theorem ReservationContents.invariant {R E : Type} {reserve : desc.prepared.Reservation R E}
    (law : ReservationContents reserve) : ReservationInvariant reserve (fun _ => True) := by
  constructor
  · intro storage length values next _ call
    exact ⟨law.booleans _ _ _ _ call, trivial⟩
  · intro storage length values next _ call
    exact ⟨law.events _ _ _ _ call, trivial⟩
  · intro storage length values next _ call
    exact ⟨law.packets _ _ _ _ call, trivial⟩

theorem fill_cumulative_success {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid) (storage next : R)
    (length : Usize) (before extra : Slice desc.Event) (after : alloc.vec.Vec desc.Event)
    (valid : Valid storage)
    (call : desc.prepared.fill_cumulative reserve storage length before extra = ok (.Ok after, next)) :
    after.val = before.val ++ extra.val ∧ Valid next := by
  unfold desc.prepared.fill_cumulative at call
  obtain ⟨⟨result, middle⟩, reserved, call⟩ := (bind_ok _ _ _).mp call
  cases result with
  | Err error =>
    simp [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
  | Ok empty =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at call
    obtain ⟨first, copied, call⟩ := (bind_ok _ _ _).mp call
    obtain ⟨last, appended, call⟩ := (bind_ok _ _ _).mp call
    obtain ⟨emptyContents, validNext⟩ := law.events _ _ _ _ valid reserved
    have firstContents := append_copy_success desc.Event.Insts.CoreMarkerCopy _ _ _ copied
    have lastContents := append_copy_success desc.Event.Insts.CoreMarkerCopy _ _ _ appended
    cases call
    exact ⟨by simpa [firstContents, emptyContents] using lastContents, validNext⟩

theorem fill_prefix_success (empty before after : alloc.vec.Vec Bool) (writes bit : Bool)
    (contents : empty.val = [])
    (call : desc.prepared.fill_prefix empty before.deref writes bit = ok after) :
    (if writes then alloc.vec.Vec.push before bit else ok before) = ok after := by
  obtain ⟨copied, hc, hv⟩ := append_copy_contents core.core.marker.CopyBool
    empty before.deref (by simpa [contents, deref_val] using before.property)
  have same : copied = before := Subtype.ext (by simpa [contents, deref_val] using hv)
  subst copied
  simpa only [desc.prepared.fill_prefix, hc, bind_tc_ok] using call

def TraceShape (refusal : Option desc.Event) (key : Usize) (kind : desc.Kind)
    (bit : Bool) (tag : desc.Tag) (trace : alloc.vec.Vec desc.Event) : Prop :=
  match refusal with
  | some event => tag = .Refusal ∧ trace.val = [event]
  | none => match kind with
    | .Append => tag = .Ok ∧ trace.val = [.Write key bit]
    | .RefuseAfterAppend => tag = .Refusal ∧ trace.val = [.Write key bit, .RefuseDomain]
    | .FaultAfterAppend => tag = .Fault ∧ trace.val = [.Write key bit, .Fault]

theorem fill_trace_success (empty trace : alloc.vec.Vec desc.Event) (refusal : Option desc.Event)
    (key : Usize) (kind : desc.Kind) (bit : Bool) (tag : desc.Tag)
    (contents : empty.val = [])
    (call : desc.prepared.fill_trace empty refusal key kind bit = ok (tag, trace)) :
    TraceShape refusal key kind bit tag trace := by
  unfold desc.prepared.fill_trace at call
  cases refusal with
  | some event =>
    obtain ⟨after, ha, call⟩ := (bind_ok _ _ _).mp call
    cases call
    exact ⟨rfl, by simpa [contents] using push_success empty _ event ha⟩
  | none =>
    obtain ⟨first, hf, call⟩ := (bind_ok _ _ _).mp call
    have firstContents := push_success empty first (.Write key bit) hf
    cases kind with
    | Append =>
      cases call
      exact ⟨rfl, by simpa [contents] using firstContents⟩
    | RefuseAfterAppend =>
      obtain ⟨after, ha, call⟩ := (bind_ok _ _ _).mp call
      cases call
      exact ⟨rfl, by simpa [firstContents, contents] using push_success first _ .RefuseDomain ha⟩
    | FaultAfterAppend =>
      obtain ⟨after, ha, call⟩ := (bind_ok _ _ _).mp call
      cases call
      exact ⟨rfl, by simpa [firstContents, contents] using push_success first _ .Fault ha⟩

structure StepImage (before : desc.State) (admission : desc.prepared.Admission)
    (after : desc.State) (outcome : desc.Outcome) : Prop where
  key : after.key = before.key
  live : after.live = before.live
  prefix_call : (if admission.refusal.isNone then alloc.vec.Vec.push before.prefix admission.bit
    else ok before.prefix) = ok after.prefix
  epoch : before.epoch + core.convert.num.FromU64Bool.from admission.refusal.isNone = ok after.epoch
  allowance : before.allowance - core.convert.num.FromU64Bool.from admission.refusal.isNone =
    ok after.allowance
  trace : TraceShape admission.refusal before.key admission.step.kind admission.bit outcome.tag outcome.trace
  history : outcome.history.val = match outcome.tag with
    | .Fault => []
    | .Ok | .Refusal => [receipt admission.step admission.bit before after]
  resource : outcome.resource = match outcome.tag with
    | .Fault => none
    | .Ok | .Refusal => some after

theorem StepImage.state {before after : desc.State} {admission : desc.prepared.Admission}
    {outcome : desc.Outcome} (image : StepImage before admission after outcome) :
    if admission.refusal.isNone then AppendTransition before admission.bit after else after = before := by
  have he := UScalar.add_equiv before.epoch
    (core.convert.num.FromU64Bool.from admission.refusal.isNone)
  have ha := UScalar.sub_equiv before.allowance
    (core.convert.num.FromU64Bool.from admission.refusal.isNone)
  rw [image.epoch] at he
  rw [image.allowance] at ha
  cases hr : admission.refusal with
  | none =>
    have hp : alloc.vec.Vec.push before.prefix admission.bit = ok after.prefix := by
      simpa [hr] using image.prefix_call
    exact ⟨image.key, image.live, push_success _ _ _ hp,
      by simpa [hr, core.convert.num.FromU64Bool.from] using he.2.1,
      by simpa [hr, core.convert.num.FromU64Bool.from] using ha.2.1.symm⟩
  | some event =>
    have hp : before.prefix = after.prefix := by simpa [hr] using image.prefix_call
    have heq : after.epoch = before.epoch := UScalar.eq_of_val_eq
      (by simpa [hr, core.convert.num.FromU64Bool.from] using he.2.1)
    have haq : after.allowance = before.allowance := UScalar.eq_of_val_eq
      (by simpa [hr, core.convert.num.FromU64Bool.from] using ha.2.1.symm)
    have hk := image.key
    have hl := image.live
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    cases before
    cases after
    simp_all

private theorem single_eq {T : Type} (value : T) (values : alloc.vec.Vec T)
    (contents : values.val = [value]) : desc.single value = ok values := by
  obtain ⟨actual, call, same⟩ := single_spec value
  have equal : actual = values := Subtype.ext (same.trans contents.symm)
  simpa [equal] using call

private theorem pair_eq {T : Type} (first second : T) (values : alloc.vec.Vec T)
    (contents : values.val = [first, second]) : desc.pair first second = ok values := by
  obtain ⟨actual, call, same⟩ := pair_spec first second
  have equal : actual = values := Subtype.ext (same.trans contents.symm)
  simpa [equal] using call

theorem StepImage.evaluation {store : desc.Store} {program : desc.Program} {handle : desc.Handle}
    {env : Slice Bool} {before after : desc.State} {admission : desc.prepared.Admission}
    {outcome : desc.Outcome} (admitted : Admitted store program handle env before admission)
    (image : StepImage before admission after outcome) :
    desc.run_admitted program env before = ok outcome ∧ StoredOutcome before outcome after := by
  have read := closed_argument_read _ _ _ admitted.argument (initialPacket before) before
  have refusal := admitted.refusal
  unfold desc.prepared.initial_refusal at refusal
  have state := image.state
  have history := image.history
  have resource := image.resource
  cases hr : admission.refusal with
  | some event =>
    have same : after = before := by simpa [hr] using state
    subst after
    obtain ⟨tag, trace⟩ : outcome.tag = .Refusal ∧ outcome.trace.val = [event] := by
      simpa [TraceShape, hr] using image.trace
    simp only [tag] at history resource
    have hh := single_eq _ _ history
    simp only [receipt] at hh
    have ht := single_eq _ _ trace
    have sameOutcome : ({ outcome with tag := .Refusal, resource := some before } : desc.Outcome) = outcome := by
      cases outcome
      simp_all
    have primitive : desc.primitive admission.step env (initialPacket before) before =
        ok (.Stopped outcome) := by
      simp only [desc.primitive, read, bind_tc_ok]
      rw [refusal]
      simp only [hr, bind_tc_ok, state_clone, hh, ht, sameOutcome]
    exact ⟨run_single_stopped _ _ _ _ _ admitted.single primitive,
      by simp [StoredOutcome, resource]⟩
  | none =>
    have transition : AppendTransition before admission.bit after := by simpa [hr] using state
    have hp : alloc.vec.Vec.push before.prefix admission.bit = ok after.prefix := by
      simpa [hr] using image.prefix_call
    have he : before.epoch + 1#u64 = ok after.epoch := by
      simpa [hr, core.convert.num.FromU64Bool.from] using image.epoch
    have ha : before.allowance - 1#u64 = ok after.allowance := by
      simpa [hr, core.convert.num.FromU64Bool.from] using image.allowance
    have sameState :
        ({ before with epoch := after.epoch, «prefix» := after.prefix, allowance := after.allowance } :
          desc.State) = after := by
      have hk := image.key
      have hl := image.live
      cases before
      cases after
      simp_all
    have primitive : desc.primitive admission.step env (initialPacket before) before =
        (match admission.step.kind with
        | .Append => ok (.Returned (receipt admission.step admission.bit before after) after)
        | .RefuseAfterAppend | .FaultAfterAppend => ok (.Stopped outcome)) := by
      simp only [desc.primitive, read, bind_tc_ok]
      rw [refusal]
      simp only [hr, bind_tc_ok, he, hp, ha, sameState, state_clone]
      cases hk : admission.step.kind with
      | Append => rfl
      | RefuseAfterAppend =>
        obtain ⟨tag, trace⟩ : outcome.tag = .Refusal ∧
            outcome.trace.val = [.Write before.key admission.bit, .RefuseDomain] := by
          simpa [TraceShape, hr, hk] using image.trace
        simp only [tag] at history resource
        have hh := single_eq _ _ history
        simp only [receipt] at hh
        have ht := pair_eq _ _ _ trace
        simp only [hh, ht, bind_tc_ok]
        congr 2
        cases outcome
        simp_all
      | FaultAfterAppend =>
        obtain ⟨tag, trace⟩ : outcome.tag = .Fault ∧
            outcome.trace.val = [.Write before.key admission.bit, .Fault] := by
          simpa [TraceShape, hr, hk] using image.trace
        simp only [tag] at history resource
        have ht := pair_eq _ _ _ trace
        have hh : outcome.history = alloc.vec.Vec.new desc.Packet := Subtype.ext history
        simp only [ht, bind_tc_ok]
        congr 2
        cases outcome
        simp_all
    cases hk : admission.step.kind with
    | Append =>
      simp only [hk] at primitive
      obtain ⟨actual, call, tag, history', resource', trace⟩ :=
        run_single_returned _ _ _ _ _ _ admitted.single primitive
      obtain ⟨expectedTag, expectedTrace⟩ : outcome.tag = .Ok ∧
          outcome.trace.val = [.Write before.key admission.bit] := by
        simpa [TraceShape, hr, hk] using image.trace
      simp only [expectedTag] at history resource
      have hh : actual.history = outcome.history := Subtype.ext (history'.trans history.symm)
      have ht : actual.trace = outcome.trace := Subtype.ext (by
        simpa [receipt, image.key, expectedTrace] using trace)
      have same : actual = outcome := by
        cases actual
        cases outcome
        simp_all
      exact ⟨same ▸ call, by simp [StoredOutcome, resource]⟩
    | RefuseAfterAppend =>
      simp only [hk] at primitive
      have tag : outcome.tag = .Refusal := (show TraceShape none before.key
        .RefuseAfterAppend admission.bit outcome.tag outcome.trace from
          by simpa [hr, hk] using image.trace).1
      simp only [tag] at resource
      exact ⟨run_single_stopped _ _ _ _ _ admitted.single primitive,
        by simp [StoredOutcome, resource]⟩
    | FaultAfterAppend =>
      simp only [hk] at primitive
      obtain ⟨tag, trace⟩ : outcome.tag = .Fault ∧
          outcome.trace.val = [.Write before.key admission.bit, .Fault] := by
        simpa [TraceShape, hr, hk] using image.trace
      simp only [tag] at resource
      exact ⟨run_single_stopped _ _ _ _ _ admitted.single primitive,
        by simpa [StoredOutcome, resource] using transition.replay (by simp [trace, writeBits])⟩

theorem copy_state_success_invariant {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid) (before after : desc.State) (storage next : R)
    (valid : Valid storage)
    (call : desc.prepared.copy_state reserve before storage = ok (.Ok after, next)) :
    after = before ∧ Valid next := by
  unfold desc.prepared.copy_state at call
  cases hr : reserve.booleans storage (alloc.vec.Vec.len before.prefix) with
  | fail error => simp [hr] at call
  | div => simp [hr] at call
  | ok pair =>
    rcases pair with ⟨result, returned⟩
    cases result with
    | Err error =>
      simp [hr, desc.prepared.reservation_result,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
    | Ok values =>
      obtain ⟨empty, retained⟩ := law.booleans _ _ _ _ valid hr
      obtain ⟨copied, hc, hv⟩ := append_copy_contents core.core.marker.CopyBool
        values before.prefix.deref (by simpa [empty, deref_val] using before.prefix.property)
      have same : copied = before.prefix := Subtype.ext (by simpa [empty, deref_val] using hv)
      subst copied
      have result : after = before ∧ next = returned := by
        simpa [hr, desc.prepared.reservation_result,
          core.result.Result.Insts.CoreOpsTry.branch, hc] using call.symm
      exact ⟨result.1, result.2 ▸ retained⟩

theorem copy_state_success {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (before after : desc.State) (storage next : R)
    (call : desc.prepared.copy_state reserve before storage = ok (.Ok after, next)) :
    after = before := by
  exact (copy_state_success_invariant reserve law.invariant before after storage next trivial call).1

private theorem fault_flag (tag : desc.Tag) :
    desc.Tag.Insts.CoreCmpPartialEqTag.eq tag .Fault =
      ok (match tag with | .Fault => true | .Ok | .Refusal => false) := by
  cases tag <;> simp [desc.Tag.Insts.CoreCmpPartialEqTag.eq,
    desc.Tag.read_discriminant]

theorem materialize_success_invariant {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (ready : desc.prepared.Materialized)
    (valid : Valid storage)
    (call : desc.prepared.materialize reserve store program handle env limits storage =
      ok (.Ok ready, next)) :
    ∃ before admission, desc.prepared.admit E store program handle env limits = ok (.Ok admission) ∧
      Admitted store program handle env before admission ∧
      ready.renewed = admission.renewed ∧ StepImage before admission ready.state ready.outcome ∧
      ready.trace.val = store.trace.val ++ ready.outcome.trace.val := by
  unfold desc.prepared.materialize at call
  obtain ⟨admissionResult, hadmission, call⟩ := (bind_ok _ _ _).mp call
  cases admissionResult with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
  | Ok admission =>
    obtain ⟨before, admitted⟩ := admit_success E store program handle env limits admission hadmission
    obtain ⟨current, original, _⟩ := view_ok wf admitted.view
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.State)
        store.resources handle.key = ok before := by
      rw [vec_index _ _ (current.slot_lt wf), original]
      rfl
    simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, index, lift] at call
    obtain ⟨⟨prefixResult, storage1⟩, hpReserve, call⟩ := (bind_ok _ _ _).mp call
    cases prefixResult with
    | Err error =>
      simp [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
    | Ok emptyPrefix =>
      simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_ok] at call
      obtain ⟨bits, hp, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨emptyPrefixContents, valid1⟩ := law.booleans _ _ _ _ valid hpReserve
      have hp' := fill_prefix_success emptyPrefix before.prefix bits _ admission.bit
        emptyPrefixContents hp
      obtain ⟨epoch, he, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨allowance, ha, call⟩ := (bind_ok _ _ _).mp call
      obtain ⟨⟨traceResult, storage2⟩, htReserve, call⟩ := (bind_ok _ _ _).mp call
      cases traceResult with
      | Err error =>
        simp [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
      | Ok emptyTrace =>
        simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
          bind_tc_ok] at call
        obtain ⟨⟨tag, trace⟩, ht, call⟩ := (bind_ok _ _ _).mp call
        obtain ⟨emptyTraceContents, valid2⟩ := law.events _ _ _ _ valid1 htReserve
        have shape := fill_trace_success emptyTrace trace admission.refusal before.key
          admission.step.kind admission.bit tag emptyTraceContents ht
        obtain ⟨fault, hflag, call⟩ := (bind_ok _ _ _).mp call
        cases fault with
        | true =>
          have isFault : tag = .Fault := by cases tag <;> simp [fault_flag] at hflag ⊢
          simp! only [↓reduceIte] at call
          obtain ⟨⟨cumulativeResult, storage3⟩, hcReserve, call⟩ := (bind_ok _ _ _).mp call
          cases cumulativeResult with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
          | Ok cumulative =>
            simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
            have combined := (fill_cumulative_success reserve law _ _ _ _ _ _ valid2 hcReserve).1
            cases call
            refine ⟨before, admission, hadmission, admitted, rfl, ?_, ?_⟩
            · exact ⟨rfl, rfl, hp', he, ha, shape, by simp [isFault], by simp [isFault]⟩
            · simpa [deref_val] using combined
        | false =>
          have notFault : tag ≠ .Fault := by intro same; simp [same, fault_flag] at hflag
          simp! only [Bool.false_eq_true, ↓reduceIte] at call
          obtain ⟨⟨historyResult, storage3⟩, hhReserve, call⟩ := (bind_ok _ _ _).mp call
          cases historyResult with
          | Err error =>
            simp [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
          | Ok emptyHistory =>
            simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
              bind_tc_ok] at call
            obtain ⟨historyEmpty, valid3⟩ := law.packets _ _ _ _ valid2 hhReserve
            obtain ⟨⟨viewResult, storage4⟩, hview, call⟩ := (bind_ok _ _ _).mp call
            cases viewResult with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry.branch,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
            | Ok packetView =>
              obtain ⟨sameView, valid4⟩ := copy_state_success_invariant reserve law _ packetView _ _ valid3 hview
              subst packetView
              simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
              obtain ⟨history, hh, call⟩ := (bind_ok _ _ _).mp call
              have historyContents := push_success _ _ _ hh
              obtain ⟨⟨resourceResult, storage5⟩, hresource, call⟩ := (bind_ok _ _ _).mp call
              cases resourceResult with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
              | Ok resource =>
                obtain ⟨sameResource, valid5⟩ := copy_state_success_invariant reserve law _ resource _ _ valid4 hresource
                subst resource
                simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
                obtain ⟨⟨cumulativeResult, storage6⟩, hcReserve, call⟩ := (bind_ok _ _ _).mp call
                cases cumulativeResult with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTry.branch,
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
                | Ok cumulative =>
                  simp! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at call
                  have combined := (fill_cumulative_success reserve law _ _ _ _ _ _ valid5 hcReserve).1
                  cases call
                  refine ⟨before, admission, hadmission, admitted, rfl, ?_, ?_⟩
                  · refine ⟨rfl, rfl, hp', he, ha, shape, ?_, ?_⟩
                    · cases tag with
                      | Fault => exact False.elim (notFault rfl)
                      | Ok | Refusal => simpa [receipt, historyEmpty] using historyContents
                    · cases tag with
                      | Fault => exact False.elim (notFault rfl)
                      | Ok | Refusal => rfl
                  · simpa [deref_val] using combined

theorem materialize_success {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (ready : desc.prepared.Materialized)
    (call : desc.prepared.materialize reserve store program handle env limits storage =
      ok (.Ok ready, next)) :
    ∃ before admission, desc.prepared.admit E store program handle env limits = ok (.Ok admission) ∧
      Admitted store program handle env before admission ∧
      ready.renewed = admission.renewed ∧ StepImage before admission ready.state ready.outcome ∧
      ready.trace.val = store.trace.val ++ ready.outcome.trace.val := by
  exact materialize_success_invariant reserve law.invariant store wf program handle env limits
    storage next ready trivial call

def attach (store : desc.Store) (ready : desc.prepared.Materialized) : desc.prepared.Prepared :=
  { store, renewed := ready.renewed, state := ready.state, trace := ready.trace,
    outcome := ready.outcome }

/-- The backward value represents the exclusive store borrow. -/
def factoryWriteback {E : Type} (store : desc.Store) :
    core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store
  | .Ok prepared => prepared.store
  | .Err _ => store

theorem factory_success {R E : Type} (reserve : desc.prepared.Reservation R E)
    (store : desc.Store) (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store program handle env
      limits storage = ok (.Ok prepared, back, next)) :
    ∃ ready, desc.prepared.materialize reserve store program handle env limits storage =
      ok (.Ok ready, next) ∧ prepared = attach store ready ∧ back = factoryWriteback store := by
  unfold desc.prepared.prepared_factory_extraction_root desc.prepared.prepare at call
  cases hm : desc.prepared.materialize reserve store program handle env limits storage with
  | fail error => simp [hm] at call
  | div => simp [hm] at call
  | ok pair =>
    rcases pair with ⟨result, returned⟩
    cases result with
    | Err error => simp [hm] at call
    | Ok ready =>
      simp only [hm, bind_tc_ok] at call
      cases call
      refine ⟨ready, rfl, rfl, ?_⟩
      funext result
      cases result with
      | Ok prepared => cases prepared; rfl
      | Err error => rfl

/-- Error recovery writes back the original store for every backward argument. -/
theorem factory_error {R E : Type} (reserve : desc.prepared.Reservation R E)
    (store : desc.Store) (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (error : desc.prepared.PrepareError E)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store program handle env
      limits storage = ok (.Err error, back, next)) :
    desc.prepared.materialize reserve store program handle env limits storage =
      ok (.Err error, next) ∧ ∀ result, back result = store := by
  unfold desc.prepared.prepared_factory_extraction_root desc.prepared.prepare at call
  cases hm : desc.prepared.materialize reserve store program handle env limits storage with
  | fail failure => simp [hm] at call
  | div => simp [hm] at call
  | ok pair =>
    rcases pair with ⟨result, returned⟩
    cases result with
    | Ok ready => simp [hm] at call
    | Err failure =>
      simp only [hm, bind_tc_ok] at call
      cases call
      exact ⟨rfl, fun _ => rfl⟩

/-- Every semantic preparation obligation follows from the actual successful factory call. -/
theorem factory_ready_invariant {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (valid : Valid storage)
    (call : desc.prepared.prepared_factory_extraction_root reserve store request.program handle
      request.env limits storage = ok (.Ok prepared, back, next)) :
    ∃ before, prepared.store = store ∧ Ready prepared ⟨handle, before⟩ request ∧
      back = factoryWriteback store := by
  obtain ⟨ready, materialized, same, writeback⟩ :=
    factory_success reserve store request.program handle request.env limits storage next prepared back call
  subst prepared
  obtain ⟨before, admission, _, admitted, renewed, image, trace⟩ :=
    materialize_success_invariant reserve law store wf request.program handle request.env limits storage next ready valid materialized
  obtain ⟨evaluation, stored⟩ := StepImage.evaluation admitted image
  obtain ⟨current, _, _⟩ := view_ok wf admitted.view
  refine ⟨before, rfl, ⟨wf, admitted.view, ?_, ?_, ?_, evaluation, stored, trace⟩, writeback⟩
  · change ready.renewed.store = store.identity
    rw [renewed, admitted.renewed]
    exact current.identity
  · change ready.renewed.key = handle.key
    rw [renewed, admitted.renewed]
  · simpa [attach, renewed] using admitted.generation

theorem factory_ready {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store request.program handle
      request.env limits storage = ok (.Ok prepared, back, next)) :
    ∃ before, prepared.store = store ∧ Ready prepared ⟨handle, before⟩ request ∧
      back = factoryWriteback store := by
  exact factory_ready_invariant reserve law.invariant store wf request handle limits storage next
    prepared back trivial call

/-- The generated factory and commit implement the same complete result as `Store.run`. -/
theorem factory_correspondence {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store request.program handle
      request.env limits storage = ok (.Ok prepared, back, next)) :
    observe (desc.prepared.Prepared.commit prepared) =
      desc.Store.run store request.program handle request.env := by
  obtain ⟨before, same, ready, _⟩ :=
    factory_ready reserve law store wf request handle limits storage next prepared back call
  simpa [same] using ready.correspondence

/-- The factory's exclusive-borrow writeback installs the actual committed store. -/
theorem factory_handoff {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store request.program handle
      request.env limits storage = ok (.Ok prepared, back, next)) :
    ∃ receipt written,
      desc.prepared.prepared_commit_extraction_root prepared = ok (receipt, written) ∧
      back (.Ok written) = written.store ∧
      desc.Store.run store request.program handle request.env =
        ok (.Ok (receipt.outcome, receipt.owner), written.store) := by
  obtain ⟨before, same, ready, writeback⟩ :=
    factory_ready reserve law store wf request handle limits storage next prepared back call
  obtain ⟨receipt, after, commit, run, _⟩ := ready.handoff
  exact ⟨receipt, { prepared with store := after }, commit,
    by simp [writeback, factoryWriteback], by simpa [same] using run⟩

end Desc.Prepared

/-- info: 'Desc.Prepared.Admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Admitted

/-- info: 'Desc.Prepared.admit_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.admit_success

/-- info: 'Desc.Prepared.closed_argument_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.closed_argument_read

/-- info: 'Desc.Prepared.ReservationContents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ReservationContents

/-- info: 'Desc.Prepared.fill_prefix_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.fill_prefix_success

/-- info: 'Desc.Prepared.TraceShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.TraceShape

/-- info: 'Desc.Prepared.fill_trace_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.fill_trace_success

/-- info: 'Desc.Prepared.StepImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.StepImage

/-- info: 'Desc.Prepared.StepImage.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.StepImage.state

/-- info: 'Desc.Prepared.StepImage.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.StepImage.evaluation

/-- info: 'Desc.Prepared.copy_state_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.copy_state_success

/-- info: 'Desc.Prepared.materialize_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.materialize_success

/-- info: 'Desc.Prepared.attach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.attach

/-- info: 'Desc.Prepared.factoryWriteback' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.factoryWriteback

/-- info: 'Desc.Prepared.factory_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.factory_success

/-- info: 'Desc.Prepared.factory_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.factory_error

/-- info: 'Desc.Prepared.factory_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.factory_ready

/-- info: 'Desc.Prepared.factory_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.factory_correspondence

/-- info: 'affectio.desc.prepared.Reservation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.Reservation

/-- info: 'affectio.desc.prepared.PrepareError' does not depend on any axioms -/
#guard_msgs in
#print axioms affectio.desc.prepared.PrepareError

/-- info: 'affectio.desc.prepared.Admission' does not depend on any axioms -/
#guard_msgs in
#print axioms affectio.desc.prepared.Admission

/-- info: 'affectio.desc.prepared.Materialized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.Materialized

/-- info: 'affectio.desc.prepared.reservation_result' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.reservation_result

/-- info: 'affectio.desc.prepared.copy_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.copy_state

/-- info: 'affectio.desc.prepared.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.admit

/-- info: 'affectio.desc.prepared.closed_argument' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.closed_argument

/-- info: 'affectio.desc.prepared.initial_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.initial_refusal

/-- info: 'affectio.desc.prepared.bounded_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms affectio.desc.prepared.bounded_length

/-- info: 'affectio.desc.prepared.event_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.event_count

/-- info: 'affectio.desc.prepared.fill_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.fill_prefix

/-- info: 'affectio.desc.prepared.fill_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.fill_trace

/-- info: 'affectio.desc.prepared.materialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.materialize

/-- info: 'affectio.desc.prepared.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.prepare

/-- info: 'affectio.desc.prepared.prepared_factory_extraction_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms affectio.desc.prepared.prepared_factory_extraction_root

/-- info: 'Desc.Prepared.factory_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.factory_handoff

/-- info: 'Desc.Prepared.ReservationInvariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ReservationInvariant

/-- info: 'Desc.Prepared.ReservationContents.invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.ReservationContents.invariant

/-- info: 'Desc.Prepared.copy_state_success_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.copy_state_success_invariant

/-- info: 'Desc.Prepared.materialize_success_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.materialize_success_invariant

/-- info: 'Desc.Prepared.factory_ready_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.factory_ready_invariant

/-- info: 'Desc.Prepared.fill_cumulative_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.fill_cumulative_success
