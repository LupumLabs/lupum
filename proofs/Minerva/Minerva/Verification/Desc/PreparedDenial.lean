import Minerva.Verification.Desc.PreparedDenialSource
import Minerva.Verification.Desc.PreparedCustodyNative

/-! Failure custody for the counted, preacquired pool policy. Source-local
payloads come from `Cut`, allocation births from actual response observations.
The fixed ownership universe includes the actual error footprint already owned
by the enclosing frame; it excludes unrepresented allocations newly created in
a denying callback. Native helper continuity is supplied by `InitializedAt`.
There is no native ownership-transition/locality theorem across reservations,
and disjointness cannot manufacture any hypothetical allocator response. -/

namespace Minerva.Verification.Desc.PreparedDenial

open Aeneas Aeneas.Std Result affectio
open _root_.Desc.Prepared PreparedCustody

private theorem bind_ok {A B : Type} (input : Result A) (next : A → Result B) (value : B) :
    (input >>= next) = ok value ↔ ∃ middle, input = ok middle ∧ next middle = ok value := by
  cases input <;> simp

/-- The actual reservation response and the initialized source-local payload
at denial. Their allocation attachment is separate from payload equality. -/
structure Supply where
  request : Schedule.Request
  returned : Payload
  initialized : Payload

def Supply.Sized (supply : Supply) : Prop :=
  Backing.element supply.initialized.shape = Backing.element (Buffers.request_shape supply.request) ∧
    Backing.length supply.initialized.shape ≤ Backing.length (Buffers.request_shape supply.request)

inductive SupplyCall {R E : Type} (reserve : desc.prepared.Reservation R E) :
    R → Supply → R → Prop where
  | booleans {storage length values next} (initialized : alloc.vec.Vec Bool)
      (call : reserve.booleans storage length = ok (.Ok values, next)) :
      SupplyCall reserve storage ⟨.booleans length, .booleans values, .booleans initialized⟩ next
  | events {storage length values next} (initialized : alloc.vec.Vec desc.Event)
      (call : reserve.events storage length = ok (.Ok values, next)) :
      SupplyCall reserve storage ⟨.events length, .events values, .events initialized⟩ next
  | packets {storage length values next} (initialized : alloc.vec.Vec desc.Packet)
      (call : reserve.packets storage length = ok (.Ok values, next)) :
      SupplyCall reserve storage ⟨.packets length, .packets values, .packets initialized⟩ next

inductive Supplies {R E : Type} (reserve : desc.prepared.Reservation R E) :
    R → List Supply → R → Prop where
  | nil (storage) : Supplies reserve storage [] storage
  | cons {storage supply middle rest next} (head : SupplyCall reserve storage supply middle)
      (tail : Supplies reserve middle rest next) : Supplies reserve storage (supply :: rest) next

theorem Supplies.append {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage first middle second next} (prior : Supplies reserve storage first middle)
    (suffix : Supplies reserve middle second next) : Supplies reserve storage (first ++ second) next := by
  induction prior with
  | nil => exact suffix
  | cons head tail ih => exact .cons head (ih suffix)

inductive Denied {R E : Type} (reserve : desc.prepared.Reservation R E) :
    R → Schedule.Request → E → R → Prop where
  | booleans {storage length error next}
      (call : reserve.booleans storage length = ok (.Err error, next)) :
      Denied reserve storage (.booleans length) error next
  | events {storage length error next}
      (call : reserve.events storage length = ok (.Err error, next)) :
      Denied reserve storage (.events length) error next
  | packets {storage length error next}
      (call : reserve.packets storage length = ok (.Err error, next)) :
      Denied reserve storage (.packets length) error next

inductive Failure {R E : Type} (reserve : desc.prepared.Reservation R E) :
    R → List Supply → desc.prepared.PrepareError E → R → Prop where
  | admission (storage error) : Failure reserve storage [] error storage
  | denied {storage supplies middle request error next}
      (prior : Supplies reserve storage supplies middle) (last : Denied reserve middle request error next) :
      Failure reserve storage supplies (.Storage error) next

private theorem copy_supply {R E : Type} {reserve : desc.prepared.Reservation R E}
    {before after : desc.State} {storage next : R}
    (call : desc.prepared.copy_state reserve before storage = ok (.Ok after, next)) :
    ∃ empty, reserve.booleans storage (alloc.vec.Vec.len before.prefix) = ok (.Ok empty, next) := by
  unfold desc.prepared.copy_state at call
  obtain ⟨⟨result, provider⟩, reserved, call⟩ := (bind_ok _ _ _).mp call
  cases result with
  | Err _ => simp [desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at call
  | Ok empty =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at call
    obtain ⟨_, _, call⟩ := (bind_ok _ _ _).mp call
    cases call
    exact ⟨empty, reserved⟩

private theorem copy_denied {R E : Type} {reserve : desc.prepared.Reservation R E}
    {before : desc.State} {storage next : R} {error : E}
    (call : desc.prepared.copy_state reserve before storage = ok (.Err (.Storage error), next)) :
    Denied reserve storage (.booleans (alloc.vec.Vec.len before.prefix)) error next := by
  unfold desc.prepared.copy_state at call
  obtain ⟨⟨result, provider⟩, reserved, call⟩ := (bind_ok _ _ _).mp call
  cases result with
  | Err reason =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at call
    cases call
    exact .booleans reserved
  | Ok _ =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at call
    obtain ⟨_, _, call⟩ := (bind_ok _ _ _).mp call
    cases call

private theorem cumulative_denied {R E : Type} {reserve : desc.prepared.Reservation R E}
    {length : Usize} {before extra : Slice desc.Event} {storage next : R} {error : E}
    (call : desc.prepared.fill_cumulative reserve storage length before extra =
      ok (.Err (.Storage error), next)) : Denied reserve storage (.events length) error next := by
  unfold desc.prepared.fill_cumulative at call
  obtain ⟨⟨result, provider⟩, reserved, call⟩ := (bind_ok _ _ _).mp call
  cases result with
  | Err reason =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at call
    cases call
    exact .events reserved
  | Ok _ =>
    simp! only [desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok] at call
    obtain ⟨_, _, call⟩ := (bind_ok _ _ _).mp call
    obtain ⟨_, _, call⟩ := (bind_ok _ _ _).mp call
    cases call

private def Prefixed.supply {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    (frame : Prefixed reserve input) : Supply :=
  ⟨.booleans frame.admission.prefix_length, .booleans frame.reserved, .booleans frame.bits⟩

private def Traced.supply {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    (frame : Traced reserve input) : Supply :=
  ⟨.events frame.admission.event_count, .events frame.reservedTrace, .events frame.trace⟩

private theorem Prefixed.supplies {R E : Type} {reserve : desc.prepared.Reservation R E}
    {input : Input R} (frame : Prefixed reserve input) :
    Supplies reserve input.storage [frame.supply] frame.storage :=
  .cons (.booleans frame.bits frame.reservedCall) (.nil _)

private theorem Traced.supplies {R E : Type} {reserve : desc.prepared.Reservation R E}
    {input : Input R} (frame : Traced reserve input) :
    Supplies reserve input.storage [frame.toPrefixed.supply, frame.supply] frame.next :=
  .cons (.booleans frame.bits frame.reservedCall)
    (.cons (.events frame.trace frame.traceCall) (.nil _))

def Cut.plan {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} : Cut reserve input error next → List (Schedule.Request × Payload)
  | .admission .. | .prefix .. => []
  | .trace frame .. => [(.booleans frame.admission.prefix_length, .booleans frame.bits)]
  | .packets frame .. | .faultCumulative frame .. =>
      [(.booleans frame.admission.prefix_length, .booleans frame.bits),
       (.events frame.admission.event_count, .events frame.trace)]
  | .view frame .. =>
      [(.booleans frame.admission.prefix_length, .booleans frame.bits),
       (.events frame.admission.event_count, .events frame.trace), (.packets 1#usize, .packets frame.emptyHistory)]
  | .resource frame .. =>
      [(.booleans frame.admission.prefix_length, .booleans frame.bits),
       (.events frame.admission.event_count, .events frame.trace), (.packets 1#usize, .packets frame.history),
       (.booleans (alloc.vec.Vec.len frame.bits), .booleans frame.packetView.prefix)]
  | .cumulative frame .. =>
      [(.booleans frame.admission.prefix_length, .booleans frame.bits),
       (.events frame.admission.event_count, .events frame.trace), (.packets 1#usize, .packets frame.history),
       (.booleans (alloc.vec.Vec.len frame.bits), .booleans frame.packetView.prefix),
       (.booleans (alloc.vec.Vec.len frame.bits), .booleans frame.resource.prefix)]

theorem Cut.plan_payloads {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} (cut : Cut reserve input error next) : cut.plan.map Prod.snd = cut.payloads := by
  cases cut <;> rfl

private theorem Entered.sizes {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    (frame : Entered reserve input) (wf : _root_.Desc.Wf input.store) :
    Lengths.Admitted input.store frame.before input.limits frame.admission := by
  obtain ⟨before, view, sizes⟩ := Lengths.admit E input.store input.program input.owner input.env
    input.limits frame.admission frame.admitted
  obtain ⟨current, located, _⟩ := _root_.Desc.view_ok wf view
  have index := _root_.Desc.vec_index input.store.resources input.owner.key (current.slot_lt wf)
  have same : frame.before = before := by
    rw [frame.indexed] at index
    exact (Result.ok.inj index).trans located.symm
  exact same ▸ sizes

private theorem Prefixed.length {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    (law : ReservationContents reserve) (frame : Prefixed reserve input) (wf : _root_.Desc.Wf input.store) :
    frame.bits.val.length = frame.admission.prefix_length.val := by
  have sizes := frame.toEntered.sizes wf
  have call := fill_prefix_success frame.reserved frame.before.prefix frame.bits
    frame.admission.refusal.isNone frame.admission.bit
    (law.booleans _ _ _ _ frame.reservedCall) frame.filled
  rw [sizes.prefix_length]
  cases refusal : frame.admission.refusal with
  | none =>
    have pushed : alloc.vec.Vec.push frame.before.prefix frame.admission.bit = ok frame.bits := by
      simpa [refusal] using call
    simp [push_success _ _ _ pushed]
  | some event =>
    have same : frame.before.prefix = frame.bits := by simpa [refusal] using call
    simp [← same]

private theorem Traced.length {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    (law : ReservationContents reserve) (frame : Traced reserve input) (wf : _root_.Desc.Wf input.store) :
    frame.trace.val.length = frame.admission.event_count.val :=
  Lengths.trace_shape _ _ _ _ _ _ _
    (fill_trace_success _ _ _ _ _ _ _ (law.events _ _ _ _ frame.traceCall) frame.traceFilled)
    (frame.toEntered.sizes wf).events

private theorem Viewed.history_length {R E : Type} {reserve : desc.prepared.Reservation R E}
    {input : Input R} (law : ReservationContents reserve) (frame : Viewed reserve input) :
    frame.history.val.length = 1 := by
  simp [push_success _ _ _ frame.pushed, law.packets _ _ _ _ frame.historyCall]

/-- Admission and successful helpers establish room for every *initialized*
payload, including the empty history before its first Packet is initialized. -/
theorem Cut.plan_sized {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    (law : ReservationContents reserve) (wf : _root_.Desc.Wf input.store)
    {error next} (cut : Cut reserve input error next) :
    ∀ pair ∈ cut.plan, Supply.Sized ⟨pair.1, pair.2, pair.2⟩ := by
  cases cut with
  | admission | «prefix» => simp [Cut.plan]
  | trace frame =>
    simp [Cut.plan, Supply.Sized, Payload.shape, Buffers.request_shape, Backing.element,
      Backing.length, frame.length law wf]
  | packets frame | faultCumulative frame =>
    simp [Cut.plan, Supply.Sized, Payload.shape, Buffers.request_shape, Backing.element,
      Backing.length, frame.toPrefixed.length law wf, frame.length law wf]
  | view frame =>
    simp [Cut.plan, Supply.Sized, Payload.shape, Buffers.request_shape, Backing.element,
      Backing.length, frame.toPrefixed.length law wf, frame.toTraced.length law wf,
      law.packets _ _ _ _ frame.historyCall]
  | resource frame =>
    have view := copy_state_success reserve law _ _ _ _ frame.viewCall
    simp [Cut.plan, Supply.Sized, Payload.shape, Buffers.request_shape, Backing.element,
      Backing.length, frame.toPrefixed.length law wf, frame.toTraced.length law wf,
      frame.history_length law, view, Prefixed.state]
  | cumulative frame =>
    have view := copy_state_success reserve law _ _ _ _ frame.viewCall
    have resource := copy_state_success reserve law _ _ _ _ frame.resourceCall
    simp [Cut.plan, Supply.Sized, Payload.shape, Buffers.request_shape, Backing.element,
      Backing.length, frame.toPrefixed.length law wf, frame.toTraced.length law wf,
      frame.toViewed.history_length law, view, resource, Prefixed.state]

/-- Every cut supplies the exact initialized payloads alongside actual successful
reservation responses and the actual denied response. In particular this does
not reconstruct history from the final provider value. -/
theorem Cut.failure {R E : Type} {reserve : desc.prepared.Reservation R E} {input : Input R}
    {error next} (cut : Cut reserve input error next) :
    ∃ supplies, Failure reserve input.storage supplies error next ∧
      supplies.map Supply.initialized = cut.payloads ∧
      supplies.map (fun supply => (supply.request, supply.initialized)) = cut.plan := by
  cases cut with
  | admission error call => exact ⟨[], .admission _ _, rfl, rfl⟩
  | «prefix» frame error next call => exact ⟨[], .denied (.nil _) (.booleans call), rfl, rfl⟩
  | trace frame error next call => exact ⟨_, .denied frame.supplies (.events call), rfl, rfl⟩
  | packets frame nonfault error next call => exact ⟨_, .denied frame.supplies (.packets call), rfl, rfl⟩
  | view frame error next call =>
    refine ⟨_, .denied (frame.toTraced.supplies.append
      (.cons (.packets frame.emptyHistory frame.historyCall) (.nil _))) (copy_denied call), rfl, rfl⟩
  | resource frame error next call =>
    obtain ⟨empty, returned⟩ := copy_supply frame.viewCall
    refine ⟨_, .denied (frame.toTraced.supplies.append
      (.cons (.packets frame.history frame.historyCall)
        (.cons (.booleans frame.packetView.prefix returned) (.nil _)))) (copy_denied call), rfl, rfl⟩
  | faultCumulative frame fault error next call =>
    exact ⟨_, .denied frame.supplies (cumulative_denied call), rfl, rfl⟩
  | cumulative frame error next call =>
    obtain ⟨emptyView, viewReturned⟩ := copy_supply frame.viewCall
    obtain ⟨emptyResource, resourceReturned⟩ := copy_supply frame.resourceCall
    refine ⟨_, .denied (frame.toTraced.supplies.append
      (.cons (.packets frame.history frame.historyCall)
        (.cons (.booleans frame.packetView.prefix viewReturned)
          (.cons (.booleans frame.resource.prefix resourceReturned) (.nil _)))))
      (cumulative_denied call), rfl, rfl⟩

theorem SupplyCall.schedule {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage supply next} (call : SupplyCall reserve storage supply next) :
    Schedule.Call reserve storage ⟨supply.request, true⟩ next := by
  cases call with
  | booleans _ call => exact .booleans call
  | events _ call => exact .events call
  | packets _ call => exact .packets call

theorem Supplies.schedule {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage supplies next} (calls : Supplies reserve storage supplies next) :
    Schedule.Calls reserve storage (Schedule.accepted (supplies.map Supply.request)) next := by
  induction calls with
  | nil => exact .nil _
  | cons head tail ih => exact .cons head.schedule ih

theorem Denied.schedule {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage request error next} (call : Denied reserve storage request error next) :
    Schedule.Call reserve storage ⟨request, false⟩ next := by
  cases call with
  | booleans call => exact .booleans call
  | events call => exact .events call
  | packets call => exact .packets call

/-- Additional occurrence fidelity for this pool's actual responses. The counted
pool outcome law remains canonical. These local laws identify births and preserve
the remaining occurrence tape; they assert no hypothetical framed response. -/
structure Occurrences {R E : Type} (reserve : desc.prepared.Reservation R E)
    (snapshot : R → Pool.Snapshot) (cells : R → List Cell)
    (observe : R → Payload → R → Native.Observation) : Prop where
  buffers : ∀ storage, (cells storage).map Cell.buffer = (snapshot storage).buffers
  booleans : ∀ storage length values next,
    reserve.booleans storage length = ok (.Ok values, next) →
    ∃ head, cells storage = head :: cells next ∧
      (observe storage (.booleans values) next).Matches (head.write (.booleans values))
  events : ∀ storage length values next,
    reserve.events storage length = ok (.Ok values, next) →
    ∃ head, cells storage = head :: cells next ∧
      (observe storage (.events values) next).Matches (head.write (.events values))
  packets : ∀ storage length values next,
    reserve.packets storage length = ok (.Ok values, next) →
    ∃ head, cells storage = head :: cells next ∧
      (observe storage (.packets values) next).Matches (head.write (.packets values))
  denial : ∀ storage request error next, Denied reserve storage request error next →
    cells next = cells storage

/-- Capacity admission for the initialized payload. It is distinct from its
returned empty vector, and is checked against the actual supplied slot. -/
def Supply.Fits (supply : Supply) (buffer : Backing.Buffer) : Prop :=
  Backing.Supports supply.initialized.shape buffer

inductive Attached {R : Type} (observe : R → Payload → R → Native.Observation) :
    R → List Supply → List Cell → R → Prop where
  | nil (storage) : Attached observe storage [] [] storage
  | cons {storage supply middle rest next head tail}
      (payload : head.payload = supply.initialized)
      (response : (observe storage supply.returned middle).Matches (head.write supply.returned))
      (following : Attached observe middle rest tail next) :
      Attached observe storage (supply :: rest) (head :: tail) next

/-- Pure capacity compatibility of each updated source-local payload. This says
nothing about native helper allocation continuity; `InitializedAt` supplies
that separate native attachment at the actual cleanup-entry cut. -/
structure Fills {R E : Type} (reserve : desc.prepared.Reservation R E)
    (cells : R → List Cell) : Prop where
  fits : ∀ storage supply next head,
    SupplyCall reserve storage supply next → Supply.Sized supply → cells storage = head :: cells next →
    Supply.Fits supply head.buffer

/-- The actual counted-pool slot supplies room; no separate universal resizing
assumption is needed for well-sized generated local payloads. -/
theorem Fills.of_pool {R E : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {native : Pool.NativeBacking R} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation} (pool : Pool.Law reserve snapshot native)
    (occurrences : Occurrences reserve snapshot cells observe) : Fills reserve cells := by
  constructor
  intro storage supply next head call sized split
  have requested : Backing.Supports (Buffers.request_shape supply.request) head.buffer := by
    have found : ∃ slot rest, slot.request = supply.request ∧
        (snapshot storage).available = slot :: rest := by
      cases call with
      | booleans initialized call =>
        obtain ⟨slot, rest, request, slots, _, _⟩ := pool.booleans _ _ _ _ call
        exact ⟨slot, rest, request, slots⟩
      | events initialized call =>
        obtain ⟨slot, rest, request, slots, _, _⟩ := pool.events _ _ _ _ call
        exact ⟨slot, rest, request, slots⟩
      | packets initialized call =>
        obtain ⟨slot, rest, request, slots, _, _⟩ := pool.packets _ _ _ _ call
        exact ⟨slot, rest, request, slots⟩
    obtain ⟨slot, rest, request, slots⟩ := found
    have buffers := occurrences.buffers storage
    rw [split, List.map_cons, Pool.Snapshot.buffers, slots, List.map_cons] at buffers
    have same : head.buffer = slot.buffer := (List.cons.inj buffers).1
    simpa [same, ← request] using slot.fits
  exact ⟨requested.1.trans sized.1.symm, sized.2.trans requested.2⟩

private theorem valid_write {platform : Platform} {owns : Token → Backing.Storage → Prop}
    {head : Cell} (valid : head.Valid platform owns) (payload : Payload)
    (fits : Backing.Supports payload.shape head.buffer) :
    (head.write payload).Valid platform owns := ⟨fits, valid.2⟩

/-- Exact response attachments and source-initialized owners consume an ordered
prefix of the actual provider occurrence tape. -/
theorem Supplies.occurrences {R E : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation}
    (law : Occurrences reserve snapshot cells observe) (fills : Fills reserve cells)
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    {storage supplies next} (calls : Supplies reserve storage supplies next)
    (sized : ∀ supply ∈ supplies, Supply.Sized supply)
    (frame : List Cell) (custody : Custody platform owns (cells storage ++ frame)) :
    ∃ locals,
      Attached observe storage supplies locals next ∧
      locals.map Cell.payload = supplies.map Supply.initialized ∧
      stamps (cells storage) = stamps locals ++ stamps (cells next) ∧
      Custody platform owns (locals ++ cells next ++ frame) := by
  induction calls generalizing frame with
  | nil storage => exact ⟨[], .nil _, rfl, rfl, custody⟩
  | @cons storage supply middle rest next head tail ih =>
    have found : ∃ first, cells storage = first :: cells middle ∧
        (observe storage supply.returned middle).Matches (first.write supply.returned) := by
      cases head with
      | booleans initialized call => exact law.booleans _ _ _ _ call
      | events initialized call => exact law.events _ _ _ _ call
      | packets initialized call => exact law.packets _ _ _ _ call
    obtain ⟨first, split, response⟩ := found
    have firstValid := custody.valid first (by simp [split])
    have restCustody : Custody platform owns (cells middle ++ frame) := by
      rw [split] at custody
      exact ⟨fun cell member => custody.valid cell (by simp [member]),
        (List.pairwise_cons.mp custody.exclusive).2,
        by
          cases token : first.token with
          | none => simpa [tokens, token] using custody.unique
          | some _ => exact (List.nodup_cons.mp (by simpa [tokens, token] using custody.unique)).2⟩
    obtain ⟨locals, attached, payloads, partition, kept⟩ :=
      ih (fun supply member => sized supply (by simp [member])) frame restCustody
    refine ⟨first.write supply.initialized :: locals,
      .cons rfl (by simpa [Cell.write] using response) attached,
      by simp [Cell.write, payloads], ?_, ?_⟩
    · simpa only [stamps, split, List.map_cons, Cell.write_stamp, List.cons_append,
        List.cons.injEq, true_and] using partition
    · have reorder : (stamps (first.write supply.initialized :: locals ++ cells next ++ frame)).Perm
          (stamps (cells storage ++ frame)) := by
        simp only [stamps, List.map_cons, List.map_append, Cell.write_stamp]
        rw [split, List.map_cons]
        change (first.stamp :: (stamps locals ++ stamps (cells next) ++ stamps frame)).Perm
          (first.stamp :: (stamps (cells middle) ++ stamps frame))
        rw [partition, List.append_assoc]
      have buffers : ((first.write supply.initialized :: locals ++ cells next ++ frame).map Cell.buffer).Perm
          ((cells storage ++ frame).map Cell.buffer) := by
        simpa [stamps, List.map_map, Function.comp_def, Cell.stamp] using reorder.map Prod.fst
      have unique : (tokens (first.write supply.initialized :: locals ++ cells next ++ frame)).Nodup := by
        have order : (tokens (first.write supply.initialized :: locals ++ cells next ++ frame)).Perm
            (tokens (cells storage ++ frame)) := by
          simpa only [stamps, tokens, List.filterMap_map, Function.comp_def, Cell.stamp] using
            reorder.filterMap (fun stamp => stamp.2)
        exact order.nodup_iff.mpr custody.unique
      refine ⟨?_, custody.exclusive.perm buffers.symm (fun h => Backing.disjoint_symm h), unique⟩
      intro cell member
      rcases List.mem_cons.mp member with rfl | member
      · exact valid_write firstValid supply.initialized
          (fills.fits _ _ _ _ head (sized supply (by simp)) split)
      · exact kept.valid cell member

namespace Cleanup

/-- One exclusive semantic unit per executed reservation-supplied field backing retirement,
including a capacity-zero field. For packet storage this retires only the outer
backing *after* its initialized view has been retired; it must not execute a
second inclusive Vec/Packet destructor or inspect destroyed nested fields.
Cell payloads are erased historical observations, not reusable native values.
Internally created Vec::new() has no birth and is outside this selected work metric; scalar/drop administration is also outside it. A returned reservation attempt is the other unit in the caller sum. -/
structure Effects {W : Type} (platform : Platform)
    (owns : W → Token → Backing.Storage → Prop) (release : W → Cell → W → Prop)
    (spent : W → Nat) : Prop where
  frame : ∀ before cell after kept, release before cell after →
    Custody platform (owns before) (cell :: kept) →
    ∀ value ∈ kept, value.Valid platform (owns after)
  retired : ∀ before cell after, release before cell after →
    ∀ token, cell.token = some token → ¬ owns after token cell.buffer.storage
  absent : ∀ before cell after, release before cell after →
    ∀ token storage, ¬ owns before token storage → ¬ owns after token storage
  charged : ∀ before cell after, release before cell after → spent after = spent before + 1

structure Primitives {W : Type} (platform : Platform)
    (owns : W → Token → Backing.Storage → Prop) (release : W → Cell → W → Prop)
    (spent : W → Nat) : Prop extends Effects platform owns release spent where
  total : ∀ before cell kept, Custody platform (owns before) (cell :: kept) →
    ∃ after, release before cell after

/-- A legal step removes the next declared owner, never an arbitrary live cell.
`remaining` is the residual debt at the *internal* cut after this prefix. -/
inductive Steps {W : Type} (release : W → Cell → W → Prop) :
    W → List Cell → List Cell → W → List Cell → Prop where
  | nil (before pending) : Steps release before pending [] before pending
  | cons {before cell pending middle actions after remaining}
      (head : release before cell middle)
      (tail : Steps release middle pending actions after remaining) :
      Steps release before (cell :: pending) (cell :: actions) after remaining

theorem Steps.partition {W : Type} {release : W → Cell → W → Prop}
    {before pending actions after remaining} (steps : Steps release before pending actions after remaining) :
    pending = actions ++ remaining := by
  induction steps with
  | nil => rfl
  | cons head tail ih => simp [ih]

theorem Steps.complete_iff {W : Type} {release : W → Cell → W → Prop}
    {before pending actions after remaining} (steps : Steps release before pending actions after remaining) :
    remaining = [] ↔ actions = pending := by
  have partition := steps.partition
  constructor
  · intro empty; simpa [empty] using partition.symm
  · intro same
    have lengths := congrArg List.length partition
    simp [same] at lengths
    simpa only [List.length_eq_zero_iff] using lengths

theorem Steps.charged {W : Type} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop} {spent : W → Nat}
    (law : Effects platform owns release spent)
    {before pending actions after remaining} (steps : Steps release before pending actions after remaining) :
    spent after = spent before + actions.length := by
  induction steps with
  | nil => simp
  | cons head tail ih => simp [ih, law.charged _ _ _ head, Nat.add_comm, Nat.add_left_comm]

theorem Steps.absent {W : Type} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop} {spent : W → Nat}
    (law : Effects platform owns release spent)
    {before pending actions after remaining} (steps : Steps release before pending actions after remaining)
    (token : Token) (storage : Backing.Storage) (absent : ¬ owns before token storage) :
    ¬ owns after token storage := by
  induction steps with
  | nil => exact absent
  | cons head tail ih => exact ih (law.absent _ _ _ head _ _ absent)

/-- Preservation for every supplied legal cleanup prefix, independent of
totality or of the existence construction below. Residual debt remains live. -/
theorem Steps.preserves {W : Type} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop} {spent : W → Nat}
    (law : Effects platform owns release spent)
    {before pending actions after remaining} (steps : Steps release before pending actions after remaining)
    (kept : List Cell) (custody : Custody platform (owns before) (pending ++ kept)) :
    Custody platform (owns after) (remaining ++ kept) := by
  induction steps with
  | nil => exact custody
  | @cons before cell pending middle actions after remaining head tail ih =>
    apply ih
    exact ⟨law.frame before cell middle (pending ++ kept) head custody,
      (List.pairwise_cons.mp custody.exclusive).2,
      by
        cases token : cell.token with
        | none => simpa [tokens, token] using custody.unique
        | some _ => exact (List.nodup_cons.mp (by simpa [tokens, token] using custody.unique)).2⟩

theorem Steps.retired {W : Type} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop} {spent : W → Nat}
    (law : Effects platform owns release spent)
    {before pending actions after remaining} (steps : Steps release before pending actions after remaining) :
    ∀ cell ∈ actions, ∀ token, cell.token = some token → ¬ owns after token cell.buffer.storage := by
  induction steps with
  | nil => simp
  | cons head tail ih =>
    intro value member token stamped
    rcases List.mem_cons.mp member with rfl | member
    · exact tail.absent law token value.buffer.storage (law.retired _ _ _ head _ stamped)
    · exact ih value member token stamped

/-- Total local retirement contracts construct the entire declared cleanup,
preserve every retained owner, and consume each allocation birth once. -/
theorem complete {W : Type} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop} {spent : W → Nat}
    (law : Primitives platform owns release spent) (before : W) (pending kept : List Cell)
    (custody : Custody platform (owns before) (pending ++ kept)) :
    ∃ after, Steps release before pending pending after [] ∧
      Custody platform (owns after) kept ∧
      spent after = spent before + pending.length ∧
      (∀ cell ∈ pending, ∀ token, cell.token = some token → ¬ owns after token cell.buffer.storage) := by
  induction pending generalizing before with
  | nil => exact ⟨before, .nil _ _, custody, by simp, by simp⟩
  | cons cell pending ih =>
    obtain ⟨middle, released⟩ := law.total before cell (pending ++ kept) custody
    have following : Custody platform (owns middle) (pending ++ kept) :=
      ⟨law.frame before cell middle (pending ++ kept) released custody,
        (List.pairwise_cons.mp custody.exclusive).2,
        by
          cases token : cell.token with
          | none => simpa [tokens, token] using custody.unique
          | some _ => exact (List.nodup_cons.mp (by simpa [tokens, token] using custody.unique)).2⟩
    obtain ⟨after, steps, retained, charged, retired⟩ := ih middle following
    refine ⟨after, .cons released steps, retained, ?_, ?_⟩
    · simp [charged, law.charged _ _ _ released, Nat.add_comm, Nat.add_left_comm]
    · intro value member token stamped
      rcases List.mem_cons.mp member with rfl | member
      · exact steps.absent law.toEffects token value.buffer.storage
          (law.retired before value middle released token stamped)
      · exact retired value member token stamped

end Cleanup

/-- Error values are owners too. Non-Storage preparation errors are scalar
constructors in this capture. The selected provider may transfer the exact
`Storage` error footprint already present in the enclosing native frame. -/
def errorFootprint {E : Type} (interpret : E → List Cell) : desc.prepared.PrepareError E → List Cell
  | .Storage error => interpret error
  | _ => []

private theorem custody_perm {platform : Platform} {owns : Token → Backing.Storage → Prop}
    {before after : List Cell} (order : after.Perm before) (custody : Custody platform owns before) :
    Custody platform owns after :=
  ⟨fun cell member => custody.valid cell (order.mem_iff.mp member),
    custody.exclusive.perm (order.map Cell.buffer).symm (fun h => Backing.disjoint_symm h),
    (order.filterMap Cell.token).nodup_iff.mpr custody.unique⟩

/-- This first contract carries no amortized credit. Cleanup is charged only
when the selected local retirement step executes. -/
def potential (_cells : List Cell) : Nat := 0

/-- Internal callback-denial observation. The initialized locals are still live
here; no local retirement or its charge has been inferred from factory return. -/
structure Inventory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (snapshot : R → Pool.Snapshot) (cells : R → List Cell)
    (observe : R → Payload → R → Native.Observation) (input : Input R) {error next}
    (cut : Cut reserve input error next) (platform : Platform)
    (owns : Token → Backing.Storage → Prop) (frame : List Cell) (interpretError : E → List Cell) where
  supplies : List Supply
  locals : List Cell
  suppliedAt : R
  attempts : List Schedule.Attempt
  failure : Failure reserve input.storage supplies error next
  suppliedPayloads : supplies.map Supply.initialized = cut.payloads
  supplied : Supplies reserve input.storage supplies suppliedAt
  attached : Attached observe input.storage supplies locals suppliedAt
  payloads : locals.map Cell.payload = cut.payloads
  partition : stamps (cells input.storage) = stamps locals ++ stamps (cells next)
  calls : Schedule.Calls reserve input.storage attempts next
  transfer : Pool.Transfer (snapshot input.storage) attempts (snapshot next) (locals.map Cell.buffer)
  custody : Custody platform owns (locals ++ cells next ++ frame ++ errorFootprint interpretError error)
  attemptBound : attempts.length ≤ supplies.length + 1
  supplyBound : supplies.length ≤ 5

/-- Observations of the actual native cleanup-entry world. Construction uses
the cut's source paths; retained/provider/error owners use their canonical
ordered field census. The bridge must identify the selected native objects. -/
structure CutObservations (W : Type) where
  construction : W → Location → Option Native.Observation
  provider : W → Nat → Option Native.Observation
  frame : W → Nat → Option Native.Observation
  error : W → Nat → Option Native.Observation

def observesFields (observe : Nat → Option Native.Observation) (fields : List Cell) : Prop :=
  ∀ index cell, fields[index]? = some cell →
    ∃ observed, observe index = some observed ∧ observed.Matches cell

/-- This is the explicit native helper-continuity boundary. It authenticates
the *initialized* source fields at the same cleanup-entry world, not merely the
earlier reservation response. It is neither inferred from capacity nor a
completed-cleanup premise, and carries actual frame/error observations too. -/
structure InitializedAt {R E W : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation} {input : Input R} {error next}
    {cut : Cut reserve input error next} {platform : Platform}
    {owns : Token → Backing.Storage → Prop} {frame : List Cell} {interpretError : E → List Cell}
    (observations : CutObservations W) (world : W)
    (inventory : Inventory reserve snapshot cells observe input cut platform owns frame interpretError) : Prop where
  construction : List.Forall₂ (fun location cell => ∃ observed,
    observations.construction world location = some observed ∧ observed.Matches cell)
    cut.phase.locations inventory.locals
  provider : observesFields (observations.provider world) (cells next)
  frame : observesFields (observations.frame world) frame
  error : observesFields (observations.error world) (errorFootprint interpretError error)

/-- A supplied actual cleanup prefix preserves residual owners and charges
only executed retirements. This uses no cleanup-totality premise. The same
internal observation can therefore be attached to any actual admitted cleanup
execution, instead of identifying an existential model run with native code. -/
theorem Inventory.actual_cleanup {R E W : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation} {input : Input R} {error next}
    {cut : Cut reserve input error next} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop}
    {spent : W → Nat} (effects : Cleanup.Effects platform owns release spent)
    {before : W} {frame : List Cell} {interpretError : E → List Cell}
    (inventory : Inventory reserve snapshot cells observe input cut platform (owns before) frame interpretError)
    {actions remaining : List Cell} {after : W}
    (actual : Cleanup.Steps release before inventory.locals.reverse actions after remaining) :
    Custody platform (owns after) (remaining ++ cells next ++ frame ++ errorFootprint interpretError error) ∧
      spent after = spent before + actions.length ∧
      (∀ cell ∈ actions, ∀ token, cell.token = some token → ¬ owns after token cell.buffer.storage) ∧
      (remaining = [] ↔ actions = inventory.locals.reverse) ∧
      inventory.attempts.length + (spent after - spent before) ≤ 11 := by
  have reversed : Custody platform (owns before)
      (inventory.locals.reverse ++ (cells next ++ frame ++ errorFootprint interpretError error)) :=
    custody_perm (List.reverse_perm inventory.locals |>.append_right _)
      (by simpa [List.append_assoc] using inventory.custody)
  have charged := actual.charged effects
  refine ⟨by simpa [List.append_assoc] using actual.preserves effects _ reversed,
    charged, actual.retired effects, actual.complete_iff, ?_⟩
  have length : inventory.locals.length = inventory.supplies.length := by
    have lengths := congrArg List.length (inventory.payloads.trans inventory.suppliedPayloads.symm)
    simpa using lengths
  have partition := congrArg List.length actual.partition
  simp only [List.length_reverse, List.length_append] at partition
  have attempted := inventory.attemptBound
  have bound := inventory.supplyBound
  omega

def Resources {R E W : Type} (reserve : desc.prepared.Reservation R E)
    (snapshot : R → Pool.Snapshot) (cells : R → List Cell)
    (observe : R → Payload → R → Native.Observation) (input : Input R) {error next}
    (cut : Cut reserve input error next) (platform : Platform)
    (owns : W → Token → Backing.Storage → Prop) (release : W → Cell → W → Prop)
    (spent : W → Nat) (before : W) (frame : List Cell) (interpretError : E → List Cell) : Prop :=
  ∃ supplies locals suppliedAt after attempts,
    Failure reserve input.storage supplies error next ∧
    supplies.map Supply.initialized = cut.payloads ∧
    Supplies reserve input.storage supplies suppliedAt ∧
    Attached observe input.storage supplies locals suppliedAt ∧
    locals.map Cell.payload = cut.payloads ∧
    stamps (cells input.storage) = stamps locals ++ stamps (cells next) ∧
    Schedule.Calls reserve input.storage attempts next ∧
    Pool.Transfer (snapshot input.storage) attempts (snapshot next) (locals.map Cell.buffer) ∧
    Custody platform (owns before) (locals ++ cells next ++ frame ++ errorFootprint interpretError error) ∧
    Cleanup.Steps release before locals.reverse locals.reverse after [] ∧
    Custody platform (owns after) (cells next ++ frame ++ errorFootprint interpretError error) ∧
    spent after = spent before + locals.length ∧
    (∀ cell ∈ locals, ∀ token, cell.token = some token → ¬ owns after token cell.buffer.storage) ∧
    attempts.length + (spent after - spent before) ≤ 11

/-- Internal custody theorem for every generated failure cut. The factory return
supplies `cut`; this theorem constructs no cleanup execution. The fixed ownership
interpretation includes the provider's initial occurrence universe and retained
Store/Receipt/error owners at cleanup entry. It is not a native ownership
preservation theorem across the intervening reservation/helper calls. -/
theorem inventory_at_cut {R E : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {native : Pool.NativeBacking R} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation}
    (pool : Pool.Law reserve snapshot native) (occurrences : Occurrences reserve snapshot cells observe)
    (input : Input R) (wf : _root_.Desc.Wf input.store) {error next}
    (cut : Cut reserve input error next)
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    (frame : List Cell) (interpretError : E → List Cell)
    (custody : Custody platform owns
      (cells input.storage ++ frame ++ errorFootprint interpretError error)) :
    Nonempty (Inventory reserve snapshot cells observe input cut platform owns frame interpretError) := by
  obtain ⟨supplies, failure, payloads, planned⟩ := cut.failure
  have sized : ∀ supply ∈ supplies, Supply.Sized supply := by
    intro supply member
    have present : (supply.request, supply.initialized) ∈ cut.plan := by
      rw [← planned]
      exact List.mem_map.mpr ⟨supply, member, rfl⟩
    exact cut.plan_sized pool.contents wf _ present
  have count : supplies.length = cut.payloads.length := by
    have lengths := congrArg List.length payloads
    simpa using lengths
  have bound : supplies.length ≤ 5 := by
    rw [count]
    cases cut <;> simp [Cut.payloads]
  have extract : ∃ locals suppliedAt attempts,
      Supplies reserve input.storage supplies suppliedAt ∧
      Attached observe input.storage supplies locals suppliedAt ∧
      locals.map Cell.payload = cut.payloads ∧
      stamps (cells input.storage) = stamps locals ++ stamps (cells next) ∧
      Schedule.Calls reserve input.storage attempts next ∧
      Pool.Transfer (snapshot input.storage) attempts (snapshot next) (locals.map Cell.buffer) ∧
      Custody platform owns (locals ++ cells next ++ frame ++ errorFootprint interpretError error) ∧
      attempts.length ≤ supplies.length + 1 := by
    cases failure with
    | admission error =>
      refine ⟨[], _, [], .nil _, .nil _, payloads, rfl, .nil _, ?_, custody, by simp⟩
      · exact ⟨rfl, .nil, by simp, by simp⟩
    | @denied supplies middle request error next prior last =>
      obtain ⟨locals, attached, localPayloads, partition, current⟩ :=
        prior.occurrences occurrences (Fills.of_pool pool occurrences) sized
          (frame ++ errorFootprint interpretError (.Storage error))
          (by simpa [List.append_assoc] using custody)
      have equalCells := occurrences.denial _ _ _ _ last
      have calls := prior.schedule.append (.cons last.schedule (.nil _))
      have transfer : Pool.Transfer (snapshot input.storage)
          (Schedule.accepted (supplies.map Supply.request) ++ [⟨request, false⟩])
        (snapshot next) (locals.map Cell.buffer) := by
        obtain ⟨received, transfer⟩ := Pool.calls_transfer pool calls
        have localLength : locals.length = supplies.length := by
          have lengths := congrArg List.length localPayloads
          simpa using lengths
        have buffers : (cells input.storage).map Cell.buffer =
            locals.map Cell.buffer ++ (cells next).map Cell.buffer := by
          have same := congrArg (List.map Prod.fst) partition
          simpa [stamps, List.map_map, Cell.stamp, Function.comp_def, ← equalCells] using same
        have exactBuffers : received = locals.map Cell.buffer := by
          have first := transfer.partition
          rw [← occurrences.buffers input.storage, ← occurrences.buffers next, buffers] at first
          exact List.append_cancel_right first.symm
        exact exactBuffers ▸ transfer
      refine ⟨locals, middle, _, prior, attached, localPayloads.trans payloads, ?_, calls, transfer, ?_, ?_⟩
      · simpa [equalCells] using partition
      · simpa [equalCells, List.append_assoc] using current
      · simp [Schedule.accepted]
  obtain ⟨locals, suppliedAt, attempts, supplied, attached, localPayloads, partition, calls, transfer,
    current, attemptBound⟩ := extract
  exact ⟨⟨supplies, locals, suppliedAt, attempts, failure, payloads, supplied, attached,
    localPayloads, partition, calls, transfer, current, attemptBound, bound⟩⟩

theorem at_cut {R E W : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {native : Pool.NativeBacking R} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation}
    (pool : Pool.Law reserve snapshot native) (occurrences : Occurrences reserve snapshot cells observe)
    (input : Input R) (wf : _root_.Desc.Wf input.store) {error next}
    (cut : Cut reserve input error next)
    {platform : Platform} {owns : W → Token → Backing.Storage → Prop}
    {release : W → Cell → W → Prop} {spent : W → Nat}
    (cleanup : Cleanup.Primitives platform owns release spent)
    (before : W) (frame : List Cell) (interpretError : E → List Cell)
    (custody : Custody platform (owns before)
      (cells input.storage ++ frame ++ errorFootprint interpretError error)) :
    Resources reserve snapshot cells observe input cut platform owns release spent before frame interpretError := by
  obtain ⟨inventory⟩ := inventory_at_cut pool occurrences input wf cut frame interpretError custody
  rcases inventory with ⟨supplies, locals, suppliedAt, attempts, failure, payloads, supplied,
    attached, localPayloads, partition, calls, transfer, current, attemptBound, bound⟩
  have localLength : locals.length = supplies.length := by
    have lengths := congrArg List.length (localPayloads.trans payloads.symm)
    simpa using lengths
  have reversed : Custody platform (owns before)
      (locals.reverse ++ (cells next ++ frame ++ errorFootprint interpretError error)) :=
    custody_perm (List.reverse_perm locals |>.append_right _)
      (by simpa [List.append_assoc] using current)
  obtain ⟨after, steps, retained, charged, retired⟩ := Cleanup.complete cleanup before locals.reverse
    (cells next ++ frame ++ errorFootprint interpretError error) reversed
  refine ⟨supplies, locals, suppliedAt, after, attempts, failure, payloads, supplied, attached, localPayloads,
    partition, calls, transfer, current, steps, retained, by simpa using charged,
    (fun cell member => retired cell (by simpa using member)), ?_⟩
  simp only [List.length_reverse] at charged
  omega

/-- The source recipe covers every initialized owner once. It cannot silently
omit the nested view or the positive-capacity empty history. -/
theorem Resources.recipe {R E W : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation} {input : Input R} {error next}
    {cut : Cut reserve input error next} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop}
    {spent : W → Nat} {before : W} {frame : List Cell} {interpretError : E → List Cell}
    (resources : Resources reserve snapshot cells observe input cut platform owns release spent
      before frame interpretError) :
    ∃ locals after, locals.map Cell.payload = cut.payloads ∧
      locals.length = cut.phase.locations.length ∧
      (cut.phase.cleanup.zip locals.reverse).map Prod.fst = cut.phase.cleanup ∧
      Cleanup.Steps release before locals.reverse locals.reverse after [] ∧
      Custody platform (owns after) (cells next ++ frame ++ errorFootprint interpretError error) ∧
      potential locals = 0 ∧ potential (cells next ++ frame ++ errorFootprint interpretError error) = 0 := by
  obtain ⟨_, locals, _, after, _, _, _, _, _, payloads, _, _, _, _, steps, retained, _⟩ := resources
  have length : locals.length = cut.phase.locations.length := by
    rw [← cut.locations_length]
    have lengths := congrArg List.length payloads
    simpa using lengths
  refine ⟨locals, after, payloads, length, ?_, steps, retained, rfl, rfl⟩
  have equalLength : cut.phase.cleanup.length = locals.reverse.length := by
    simp [cut.phase.cleanup_eq_reverse, length]
  exact List.map_fst_zip (by omega)

/-- The actual factory refusal both supplies the source cut and retains its pure
Store writeback. The resource proof changes no generated result or body. -/
theorem factory_resources {R E W : Type} {reserve : desc.prepared.Reservation R E}
    {snapshot : R → Pool.Snapshot} {native : Pool.NativeBacking R} {cells : R → List Cell}
    {observe : R → Payload → R → Native.Observation}
    (pool : Pool.Law reserve snapshot native) (occurrences : Occurrences reserve snapshot cells observe)
    (input : Input R) (wf : _root_.Desc.Wf input.store) (error : desc.prepared.PrepareError E) (next : R)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve input.store input.program input.owner
      input.env input.limits input.storage = ok (.Err error, back, next))
    {platform : Platform} {owns : W → Token → Backing.Storage → Prop}
    {release : W → Cell → W → Prop} {spent : W → Nat}
    (cleanup : Cleanup.Primitives platform owns release spent)
    (before : W) (frame : List Cell) (interpretError : E → List Cell)
    (custody : Custody platform (owns before)
      (cells input.storage ++ frame ++ errorFootprint interpretError error)) :
    ∃ cut : Cut reserve input error next,
      (∀ result, back result = input.store) ∧
      Resources reserve snapshot cells observe input cut platform owns release spent before frame interpretError := by
  obtain ⟨⟨cut⟩, writeback⟩ := factory_cut reserve input error next back call
  exact ⟨cut, writeback, at_cut pool occurrences input wf cut cleanup before frame interpretError custody⟩

end Minerva.Verification.Desc.PreparedDenial

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Supply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Supply

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Supply.Sized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Supply.Sized

/-- info: 'Minerva.Verification.Desc.PreparedDenial.SupplyCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.SupplyCall

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Supplies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Supplies

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Supplies.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Supplies.append

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Denied' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Denied

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Failure

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.plan

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.plan_payloads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.plan_payloads

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.plan_sized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.plan_sized

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cut.failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cut.failure

/-- info: 'Minerva.Verification.Desc.PreparedDenial.SupplyCall.schedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.SupplyCall.schedule

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Supplies.schedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Supplies.schedule

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Denied.schedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Denied.schedule

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Occurrences' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Occurrences

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Supply.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Supply.Fits

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Attached' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Attached

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Fills' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Fills

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Fills.of_pool' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Fills.of_pool

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Supplies.occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Supplies.occurrences

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Effects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Effects

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Primitives' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Primitives

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.partition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.partition

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.complete_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.complete_iff

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.charged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.charged

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.absent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.absent

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.preserves

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.retired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.Steps.retired

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Cleanup.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Cleanup.complete

/-- info: 'Minerva.Verification.Desc.PreparedDenial.errorFootprint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.errorFootprint

/-- info: 'Minerva.Verification.Desc.PreparedDenial.potential' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.potential

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Inventory

/-- info: 'Minerva.Verification.Desc.PreparedDenial.CutObservations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.CutObservations

/-- info: 'Minerva.Verification.Desc.PreparedDenial.observesFields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.observesFields

/-- info: 'Minerva.Verification.Desc.PreparedDenial.InitializedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.InitializedAt

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Inventory.actual_cleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Inventory.actual_cleanup

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Resources

/-- info: 'Minerva.Verification.Desc.PreparedDenial.inventory_at_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.inventory_at_cut

/-- info: 'Minerva.Verification.Desc.PreparedDenial.at_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.at_cut

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Resources.recipe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Resources.recipe

/-- info: 'Minerva.Verification.Desc.PreparedDenial.factory_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.factory_resources
