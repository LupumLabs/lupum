import Minerva.Verification.Vave.ReceiptIndexedBind
import Minerva.Verification.LiveCutPayload
import Vav.Checker.Canonical

/-! Two admitted native templates, using the same immutable input for the first
append and the tail record. The second append selects the record's first or
last field independently of its width. -/

namespace Minerva.Verification.Vave.ReceiptIndexedBind.Examples

open Aeneas Aeneas.Std Result WP affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily
open Vav Vav.Indexed Vav.Observation

/-- The complete ordered observation for each source template. -/
def entries (long bit : Bool) : List Bool :=
  if long then [!bit, bit, bit] else [bit, !bit]

/-- The Boolean selected by the closed first-or-last consumer. -/
def operand (long bit useLast : Bool) : Bool :=
  if long == useLast then bit else !bit

private def length (long : Bool) : Usize := if long then 3#usize else 2#usize

private def quotation (arity : Usize) (second : Bool) : encoding.Quotation :=
  let index := if second then 1#usize else 0#usize
  ⟨⟨arity, .Parameter index⟩, ⟨arity, .Parameter index⟩,
    ⟨targetCanonicalBytes (.Parameter index), by
      cases second
      · change 13 ≤ Usize.max; scalar_tac
      · change 20 ≤ Usize.max; scalar_tac⟩⟩

private theorem quoted (arity : Usize) (second : Bool) :
    quote_encoding (quotation arity second).term (quotation arity second).bytes =
      ok (.Ok (quotation arity second)) := by
  apply (Quotation.construct_iff _ _ _).mpr
  refine ⟨Checker.validate_canonical _ _ _ rfl ?_, rfl⟩
  cases second
  · change 13 ≤ 262144; decide
  · change 20 ≤ 262144; decide

private def lengthDeclaration (long : Bool) : assignment.Declaration :=
  ⟨⟨(quotation 2#usize true).term, alloc.vec.Vec.deref (quotation 2#usize true).bytes⟩,
    1#usize, ⟨length long, length long⟩⟩

private def labeled : core.Term := .Parameter 0#usize

private def opposite : core.Term := .Choose labeled (.Literal false) (.Literal true)

private def leaf (term : core.Term) : record.Expression :=
  .Value ⟨2#usize, quoteTarget term⟩ ⟨2#usize, term⟩

private def body (long : Bool) : record.Body :=
  ⟨2#usize,
    if long then .Branch .First (leaf opposite) (leaf labeled)
    else .Branch .First (leaf labeled) (leaf opposite),
    7#usize, 3#usize⟩

private def template (long : Bool) : record.Program :=
  ⟨⟨quotation 2#usize true, 1#usize, ⟨length long, length long⟩⟩, body long⟩

private def consumer (useLast : Bool) : record.continuation.Continuation :=
  ⟨false, quotation 2#usize useLast⟩

private def tail (long useLast : Bool) : owned.sequence.Tail :=
  ⟨.Append, template long, consumer useLast⟩

/-- The immutable capture is used by the producer and admitted continuation. -/
def source (long bit : Bool) (useLast : Bool := long) : owned.sequence.Captured :=
  ⟨⟨⟨1#u8, ⟨.Append, .Parameter 0#u8⟩, ⟨[tail long useLast], by scalar_tac⟩⟩⟩,
    ⟨[bit], by scalar_tac⟩⟩

private def entryCode (long : Bool) : Entry 2 :=
  let bit : Indexed.Term 2 := .param 0
  let opposite : Indexed.Term 2 := .branch bit (.lit false) (.lit true)
  if long then .branch .first (.value opposite) (.value bit)
  else .branch .first (.value bit) (.value opposite)

private theorem labelRealized (long : Bool) :
    Vav.AssignmentRealization.Realizes (.Parameter 1#usize) ⟨2, by decide⟩ (lengthDeclaration long) :=
  Vav.Quotation.realizes (quotation 2#usize true).term _ (quotation 2#usize true)
    ⟨2, by decide⟩ rfl (by change 1 < 2; decide) (quoted _ _) _
    rfl _ _ ((Vav.AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl,
      by change 1 < 8; decide⟩)

private theorem labeledEncodes : Vav.RecordSource.Encodes 2 (leaf labeled) (.value (.param 0)) :=
  .value _ _ _ (by simp [quoteTarget, labeled, program.Program.lower, term.Term.lower, core.lower])
    (by change 0 < 2; decide) rfl (.parameter 0#usize (by decide))

private theorem oppositeEncodes : Vav.RecordSource.Encodes 2 (leaf opposite)
    (.value (.branch (.param 0) (.lit false) (.lit true))) :=
  .value _ _ _ (by simp [quoteTarget, opposite, labeled, program.Program.lower, term.Term.lower, core.lower])
    (by change 0 < 2 ∧ True ∧ True; decide) rfl
    (.conditional (.parameter 0#usize (by decide)) (.literal false) (.literal true))

private def templateChecked (long useLast : Bool) : Desc.Vave.Record.Checked (template long) (consumer useLast) where
  declaration := lengthDeclaration long
  view := rfl
  scope := ⟨2, by decide⟩
  realized := labelRealized long
  entry := entryCode long
  body := by
    cases long
    · exact ⟨rfl, .branch .first labeledEncodes oppositeEncodes, rfl, rfl, by decide, by decide, by decide⟩
    · exact ⟨rfl, .branch .first oppositeEncodes labeledEncodes, rfl, rfl, by decide, by decide, by decide⟩
  cases := ⟨false, .param (if useLast then 1 else 0)⟩
  selector := by
    cases useLast
    · exact ⟨rfl, rfl, .parameter 0#usize (by decide), quoted _ _⟩
    · exact ⟨rfl, rfl, .parameter 1#usize (by decide), quoted _ _⟩

private theorem captures_agree (long bit useLast : Bool) :
    Vav.Evaluation.Captures (arity := 1) (bit, ()) (alloc.vec.Vec.deref (source long bit useLast).captures) := by
  refine ⟨rfl, fun index => ?_⟩
  fin_cases index
  rfl

theorem checked (long bit : Bool) (useLast : Bool := long) : RecordsChecked (source long bit useLast) := by
  intro item member
  simp only [source, List.mem_singleton] at member
  subst item
  exact ⟨templateChecked long useLast, (bit, ()), captures_agree long bit useLast⟩

private theorem sourceScoped (long bit useLast : Bool) : SourceScoped (source long bit useLast).program.source := by
  simp [SourceScoped, TailScoped, Vav.Owned.PureScoped, source, tail, template, quotation]

/-- Sequence admission and the capture operation retain the complete source. -/
theorem admitted (long bit : Bool) (useLast : Bool := long) :
    owned.sequence.Program.admit (source long bit useLast).program.source 2#usize = ok (.Ok (source long bit useLast).program) ∧
    owned.sequence.Program.capture (source long bit useLast).program (source long bit useLast).captures =
      ok (.Ok (source long bit useLast)) := by
  exact ⟨(admission_iff _ _ _).mpr ⟨by change 2 ≤ 2; decide, sourceScoped long bit useLast, rfl⟩,
    (capture_iff _ _ _).mpr ⟨rfl, rfl⟩⟩

private theorem interpreted (long bit useLast readout : Bool) :
    sourceEntries (templateChecked long useLast) (bit, ()) readout = entries long bit ∧
    (templateChecked long useLast).cases.eval
      (((templateChecked long useLast).realized.checked.code.recordCode (templateChecked long useLast).entry).eval
        (bit, ()) readout) = operand long bit useLast := by
  have encodes : Indexed.Encodes (lengthDeclaration long).condition.term.body (.param (1 : Fin 2)) :=
    .parameter 1#usize (by decide)
  have code := SubstitutionExecution.realized_code (templateChecked long useLast).realized _ encodes
  unfold sourceEntries
  rw [code, SupportedAssignment.Code.recordCode_eval]
  cases long <;> cases bit <;> cases useLast <;> exact ⟨rfl, rfl⟩

private def readyStorage : Storage Unit :=
  ⟨fun _ _ => ok (.Ok (alloc.vec.Vec.new Alternatives), ()),
    fun _ _ => ok (.Ok (alloc.vec.Vec.new (Option desc.prepared.Receipt)), ())⟩

private theorem readiness : StorageContents readyStorage := by
  constructor <;> intro initial count values next call <;>
    cases call <;> rfl

private def reserve : desc.prepared.Reservation Unit Unit :=
  ⟨fun _ _ => ok (.Ok (alloc.vec.Vec.new Bool), ()),
    fun _ _ => ok (.Ok (alloc.vec.Vec.new desc.Event), ()),
    fun _ _ => ok (.Ok (alloc.vec.Vec.new desc.Packet), ())⟩

private theorem contents : Desc.Prepared.ReservationContents reserve := by
  constructor <;> intro initial count values next call <;>
    cases call <;> rfl

private theorem reservations (requests : List Desc.Prepared.Schedule.Request) :
    Desc.Prepared.Schedule.Calls reserve () (Desc.Prepared.Schedule.accepted requests) () := by
  induction requests with
  | nil => exact .nil ()
  | cons request rest available =>
    cases request with
    | booleans => exact .cons (.booleans (result := .Ok _) rfl) available
    | events => exact .cons (.events (result := .Ok _) rfl) available
    | packets => exact .cons (.packets (result := .Ok _) rfl) available

abbrev invoker := Desc.Vave.Protected.factory reserve

private def entry : desc.Handle := ⟨0#u32, 0#usize, 0#u64⟩
private def initialState : desc.State := ⟨0#usize, 0#u64, alloc.vec.Vec.new Bool, 2#u64, true⟩
private def initialClaim : Desc.Claim := ⟨entry, initialState⟩
private def before : desc.Store :=
  ⟨0#u32, ⟨[initialState], by scalar_tac⟩, ⟨[0#u64], by scalar_tac⟩, alloc.vec.Vec.new desc.Event⟩
private def foreignStore : desc.Store := { before with identity := 1#u32 }
def small : desc.prepared.Limits := ⟨1#usize, 2#usize⟩
def large : desc.prepared.Limits := ⟨2#usize, 2#usize⟩

private theorem initialOwns : Desc.Owns before [initialClaim] :=
  Readout.Examples.start_owns 2#u64

private theorem sourceFirst (long bit useLast : Bool) :
    owned.sequence.Captured.first (source long bit useLast) = ok (.Append, bit) := by
  have found : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
      (source long bit useLast).captures 0#usize = ok bit :=
    (Desc.vec_index _ _ (by change 0 < 1; decide)).trans rfl
  have zero : core.convert.num.FromUsizeU8.from 0#u8 = 0#usize :=
    UScalar.eq_of_val_eq (core.convert.num.FromUsizeU8.from_val_eq 0#u8)
  change (do
    let index ← lift (core.convert.num.FromUsizeU8.from 0#u8)
    let selected ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
      (source long bit useLast).captures index
    ok (owned.Operation.Append, selected)) = _
  simp only [zero, lift, bind_tc_ok, found]

private theorem planSelected (long bit useLast : Bool) (plan : Prepared) (same : plan.source = source long bit useLast)
    (receipt : desc.prepared.Receipt) (written : desc.State)
    (snapshot : receipt.outcome.resource = some written) :
    Prepared.selected plan 0#usize receipt = ok (operand long bit useLast) := by
  have fetched : owned.sequence.Captured.tail plan.source 0#usize =
      ok (some ⟨.Append, template long, consumer useLast, alloc.vec.Vec.deref (source long bit useLast).captures⟩) := by
    rw [same]
    exact (Receipt.tail_at (source long bit useLast) 0#usize (by change 0 < 1; decide)).trans rfl
  let readout : Bool := ¬ ((alloc.vec.Vec.len written.prefix).val % (2#usize).val == 0)
  have selected := view_selection_eq .Append (template long) (consumer useLast) (templateChecked long useLast)
    (bit, ()) (alloc.vec.Vec.deref (source long bit useLast).captures) (captures_agree long bit useLast) receipt readout
  rw [(interpreted long bit useLast _).2] at selected
  simpa only [Prepared.selected, vav.owned.sequence.Captured.tail, fetched, bind_tc_ok,
    desc.prepared.Receipt.impl.outcome, snapshot, core.num.Usize.is_multiple_of,
    UScalar.is_multiple_of, vav.owned.continuation.TailView.select, readout]
    using selected

private structure Appended (store : desc.Store) (origin : Desc.Claim) (bit : Bool)
    (limits : desc.prepared.Limits) where
  receipt : desc.prepared.Receipt
  after : desc.Store
  next : Desc.Claim
  call : invoker.invoke () store (Desc.Source.primitive .Append bit) origin.handle limits =
    ok (.Ok receipt, (), after)
  commit : ∃ native : desc.prepared.Prepared, native.store = store ∧
    desc.prepared.prepared_factory_extraction_root reserve store (Desc.Source.primitive .Append bit)
      origin.handle (Slice.new Bool) limits () = ok (.Ok native, Desc.Prepared.factoryWriteback store, ()) ∧
    native.commit = ok (receipt, { native with store := after })
  owns : Desc.Owns after [next]
  owner : receipt.owner = some next.handle
  tag : receipt.outcome.tag = .Ok
  state : receipt.outcome.resource = some next.state
  transition : Desc.AppendTransition origin.state bit next.state
  lease : next.handle.lease.val = origin.handle.lease.val + 1
  storeId : next.handle.store = origin.handle.store
  trace : after.trace.val = store.trace.val ++ [.Write origin.state.key bit]

private theorem appendAccepted (store : desc.Store) (origin : Desc.Claim) (bit : Bool)
    (limits : desc.prepared.Limits) (nextSize : Usize)
    (owns : Desc.Owns store [origin])
    (room : Desc.StoreRunRoom store (Desc.Source.primitive .Append bit) origin.state)
    (positive : origin.state.allowance ≠ 0#u64)
    (epoch : origin.state.epoch ≠ core.num.U64.MAX)
    (lease : origin.handle.lease.val < U64.max)
    (prefixSize : nextSize.val = origin.state.prefix.val.length + 1)
    (traceSize : nextSize.val = store.trace.val.length + 1)
    (prefixRoom : nextSize ≤ limits.prefix) (traceRoom : nextSize ≤ limits.trace) :
    Nonempty (Appended store origin bit limits) := by
  obtain ⟨nextLease, renewed, leaseVal⟩ := Desc.checked_add_one origin.handle.lease lease
  let admission : desc.prepared.Admission :=
    ⟨{ origin.handle with lease := nextLease }, ⟨.Append, .Constant bit, false⟩,
      bit, none, nextSize, nextSize, 1#usize⟩
  have admitted : desc.prepared.admit Unit store (Desc.Source.primitive .Append bit)
      origin.handle (Slice.new Bool) limits = ok (.Ok admission) := by
    rw [LiveCutPayload.appendAdmission Unit store origin.handle origin.state nextLease bit limits
      owns.head renewed positive epoch, LiveCutPayload.bounded_append (alloc.vec.Vec.len origin.state.prefix) _ nextSize
        (by simpa only [alloc.vec.Vec.len_val] using prefixSize),
      if_pos prefixRoom, bind_tc_ok, LiveCutPayload.bounded_append (alloc.vec.Vec.len store.trace) _ nextSize
        (by simpa only [alloc.vec.Vec.len_val] using traceSize),
      if_pos traceRoom]
    rfl
  obtain ⟨_, native, created, same, ready⟩ := Desc.Prepared.Acceptance.factory reserve contents
    store owns.invariant.shape (Desc.Source.request .Append bit) origin.handle limits admission () ()
    admitted (reservations _)
  let receipt := Desc.Prepared.retained native ready.bounds
  let after := Desc.Prepared.committed native
  have committed : native.commit = ok (receipt, { native with store := after }) :=
    Desc.Prepared.commit_eq native ready.bounds
  have call : invoker.invoke () store (Desc.Source.primitive .Append bit) origin.handle limits =
      ok (.Ok receipt, (), after) := by
    have created' : desc.prepared.prepared_factory_extraction_root reserve store
        (Desc.Source.primitive .Append bit) origin.handle (Slice.new Bool) limits () =
        ok (.Ok native, Desc.Prepared.factoryWriteback store, ()) := created
    simp [Desc.Vave.Protected.factory, created', committed, Desc.Prepared.factoryWriteback]
  obtain ⟨post, _, _, success⟩ := Readout.call_outcome (factory_law reserve contents) () store .Append bit
    origin [] limits receipt () after call owns room
  obtain ⟨written, transition, appended, _, _⟩ := success positive epoch
  obtain ⟨tag, state, events⟩ := appended rfl
  let packet := post.returned (.inl tag)
  have actualState : packet.claim.state = written := Option.some.inj (packet.resource.symm.trans state)
  have nativeState : native.outcome.resource = some written := state
  have actualHandle : packet.claim.handle = native.renewed := by
    apply Option.some.inj
    exact packet.handle.symm.trans (by simp [receipt, Desc.Prepared.retained, nativeState])
  have sameId := congrArg Prod.fst (post.returned_owns packet).2
  have afterTrace : after.trace.val = store.trace.val ++ [.Write origin.state.key bit] := by
    rw [post.trace, events]
  exact ⟨⟨receipt, after, packet.claim, call, ⟨native, same, created, committed⟩,
    (post.returned_owns packet).1, packet.handle, tag, packet.resource, by simpa only [actualState] using transition,
    by rw [actualHandle]; exact ready.generation, sameId, afterTrace⟩⟩

private theorem prefixDenial (bit nextBit : Bool) (step : Appended before initialClaim bit small) (one : step.next.state.prefix.val.length = 1) :
    invoker.invoke () step.after (Desc.Source.primitive .Append nextBit) step.next.handle small =
      ok (.Err .PrefixLimit, (), step.after) := by
  have lease : step.next.handle.lease = 1#u64 := UScalar.eq_of_val_eq step.lease
  have renewed : U64.checked_add step.next.handle.lease 1#u64 = some 2#u64 := by rw [lease]; decide
  have allowance : step.next.state.allowance = 1#u64 := UScalar.eq_of_val_eq (by
    have debit := step.transition.2.2.2.2
    change _ + 1 = 2 at debit
    change _ = 1
    omega)
  have epoch : step.next.state.epoch = 1#u64 := UScalar.eq_of_val_eq step.transition.2.2.2.1
  have admitted : desc.prepared.admit Unit step.after (Desc.Source.primitive .Append nextBit)
      step.next.handle (Slice.new Bool) small = ok (.Err .PrefixLimit) := by
    rw [LiveCutPayload.appendAdmission Unit step.after step.next.handle step.next.state 2#u64 nextBit small
      step.owns.head renewed (by rw [allowance]; decide) (by rw [epoch]; decide),
      LiveCutPayload.bounded_append _ _ 2#usize (by change 2 = step.next.state.prefix.val.length + 1; rw [one]),
      if_neg (show ¬ 2#usize ≤ small.prefix by decide), bind_tc_ok]
  apply Desc.Vave.Protected.factory_error reserve step.after _ step.next.handle small () ()
    .PrefixLimit (fun _ => step.after)
  simp [desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare,
    desc.prepared.materialize, admitted, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

private theorem successor (index next : Usize) (distance : next.val = index.val + 1) :
    index + 1#usize = ok next := by
  obtain ⟨value, added, found⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by have := next.hmax; scalar_tac))
  have same : value = next := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using added

private theorem observeSource (long bit useLast : Bool) (plan : Prepared) (same : plan.source = source long bit useLast)
    (receipt : desc.prepared.Receipt) (value : record.Record desc.prepared.Receipt) (state : desc.State)
    (contact : Receipt.Contact plan [receipt] 0#usize value state) :
    Observes value receipt (entries long bit) := by
  cases plan with
  | mk retained first alternatives =>
    change retained = source long bit useLast at same
    subst retained
    have native := observe_contact _ _ _ _ _ contact (templateChecked long useLast) (bit, ())
      (captures_agree long bit useLast)
    have witness : value.witness = receipt := Option.some.inj contact.occurrence.symm
    rw [← (interpreted long bit useLast (Readout.odd state.prefix.val.length)).1, ← witness]
    exact native

/-- A native caller and all subsequent observations use this one captured source. -/
structure Replay (long bit : Bool) (useLast : Bool := long) where
  start : Residual
  paused : Residual
  middle : desc.Store
  after : desc.Store
  first : desc.prepared.Receipt
  second : desc.prepared.Receipt
  snapshot : desc.State
  secondSnapshot : desc.State
  execution : Execution
  value : record.Record desc.prepared.Receipt
  startSource : start.prepared.source = source long bit useLast
  startCut : AtCut start.prepared start.attempted [] start
  firstPending : Residual.pending start = ok (Desc.Source.primitive .Append bit)
  caller : sequence_caller_with readyStorage invoker (source long bit useLast).program.source 2#usize
    (source long bit useLast).captures none before entry small () () =
    ok (.Ok (.Paused .PrefixLimit paused), some start.prepared, middle, (), ())
  commit : ∃ native : desc.prepared.Prepared, native.store = before ∧
    desc.prepared.prepared_factory_extraction_root reserve before (Desc.Source.primitive .Append bit)
      entry (Slice.new Bool) small () = ok (.Ok native, Desc.Prepared.factoryWriteback before, ()) ∧
    native.commit = ok (first, { native with store := middle })
  pauseRun : Run invoker small start before () (.Paused .PrefixLimit paused) middle () [first] 2
  cut : AtCut start.prepared entry [first] paused
  snapshotTagged : first.outcome.tag = .Ok
  snapshotResource : first.outcome.resource = some snapshot
  snapshotContents : snapshot.prefix.val = [bit]
  initiallyRecorded : Journal.receipt paused.journal 0#usize = ok (some first)
  selected : Prepared.selected paused.prepared 0#usize first = ok (operand long bit useLast)
  savedOperand : paused.selected = operand long bit useLast
  stillPending : Residual.pending paused = ok (Desc.Source.primitive .Append (operand long bit useLast))
  denied : Residual.resume_with invoker paused middle small () =
    ok (.Paused .PrefixLimit paused, middle, ())
  read : Residual.record_for_tail paused 0#usize = ok (some value)
  observes : Observes value first (entries long bit)
  foreign : Residual.resume_with invoker paused foreignStore large () =
    ok (.Paused (.Refused .Foreign) paused, foreignStore, ())
  resumeRun : Run invoker large paused middle () (.Stopped execution) after () [second] 1
  secondCall : invoker.invoke () middle (Desc.Source.primitive .Append (operand long bit useLast))
    paused.attempted large = ok (.Ok second, (), after)
  secondResource : second.outcome.resource = some secondSnapshot
  secondContents : secondSnapshot.prefix.val = [bit, operand long bit useLast]
  complete : execution.stop = .Completed
  returnedSource : execution.prepared.source = source long bit useLast
  order : Journal.receipt execution.journal 0#usize = ok (some first) ∧
    Journal.receipt execution.journal 1#usize = ok (some second)
  readAfter : Execution.record_for_tail execution 0#usize = ok (some value)
  writes : middle.trace.val = [.Write 0#usize bit] ∧
    after.trace.val = [.Write 0#usize bit, .Write 0#usize (operand long bit useLast)]
  wrongReceipt : ¬ Observes value second (entries long bit)
  wrongEntries : ¬ Observes value first (entries long (!bit))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual caller pauses at its selected second append. Resuming under the
same ceiling returns the exact cut and store. Raising the ceiling accepts the
pending append and retains the record of the first receipt. -/
theorem native_field_pause_resume (long bit useLast : Bool) : Nonempty (Replay long bit useLast) := by
  let chosen := operand long bit useLast
  have firstRoom : Desc.StoreRunRoom before (Desc.Source.primitive .Append bit) initialState := by
    constructor
    · change 0 + 1 ≤ Usize.max; scalar_tac
    · change 0 + 2 * 1 ≤ Usize.max; scalar_tac
  obtain ⟨first⟩ := appendAccepted before initialClaim bit small 1#usize initialOwns firstRoom
    (by decide) (Readout.epoch_below _ (by change 1 ≤ U64.max; scalar_tac))
    (by change 0 < U64.max; scalar_tac) rfl rfl (by decide) (by decide)
  have firstBits : first.next.state.prefix.val = [bit] := first.transition.2.2.1
  have firstSize : first.next.state.prefix.val.length = 1 := by rw [firstBits]; rfl
  have firstTrace : first.after.trace.val = [.Write 0#usize bit] := first.trace
  have tailRoom : Desc.StoreRunRoom first.after (Desc.Source.primitive .Append chosen) first.next.state := by
    constructor
    · change first.next.state.prefix.val.length + 1 ≤ Usize.max
      rw [firstSize]
      scalar_tac
    · change first.after.trace.val.length + 2 * 1 ≤ Usize.max
      rw [firstTrace]
      scalar_tac
  have positive : first.next.state.allowance ≠ 0#u64 := by
    have debit := first.transition.2.2.2.2
    change _ + 1 = 2 at debit
    intro zero
    rw [zero] at debit
    contradiction
  have epochRoom : first.next.state.epoch.val + 1 ≤ U64.max := by
    have nextEpoch := first.transition.2.2.2.1
    change _ = 1 at nextEpoch
    rw [nextEpoch]
    scalar_tac
  have leaseRoom : first.next.handle.lease.val < U64.max := by
    rw [first.lease]
    change 1 < U64.max
    scalar_tac
  obtain ⟨second⟩ := appendAccepted first.after first.next chosen large 2#usize first.owns tailRoom
    positive (Readout.epoch_below _ epochRoom) leaseRoom
    (by rw [firstSize]; rfl) (by rw [firstTrace]; rfl) (by decide) (by decide)
  have secondBits : second.next.state.prefix.val = [bit, chosen] := by
    rw [second.transition.2.2.1, firstBits]
    rfl
  have finalTrace : second.after.trace.val = [.Write 0#usize bit, .Write 0#usize chosen] := by
    rw [second.trace, firstTrace, first.transition.1]
    rfl
  have scopeOk : CapturedScoped (source long bit useLast) := ⟨sourceScoped long bit useLast, rfl⟩
  obtain ⟨plan, constructed, compiled, same⟩ := prepared_created readyStorage readiness
    (source long bit useLast) scopeOk (by change 2 ≤ Usize.max; scalar_tac) () ()
    (alloc.vec.Vec.new Alternatives) rfl
  have records : RecordsChecked plan.source := same.symm ▸ checked long bit useLast
  have oneTail : plan.tails.val.length = 1 := by
    rw [compiled.2.2.1, List.length_map, same]
    rfl
  have sourceTail : 0 < plan.source.program.source.tails.val.length := by
    rw [same]
    change 0 < 1
    decide
  have firstProgram : plan.first = Desc.Source.primitive .Append bit := by
    obtain ⟨value, actual, compiledFirst⟩ := compiled.2.2.2
    rw [same, sourceFirst] at actual
    have valueEq : bit = value := congrArg Prod.snd (Result.ok.inj actual)
    rw [← valueEq, same] at compiledFirst
    exact compiledFirst
  obtain ⟨count, countCall, countVal, _⟩ := compiled_count plan compiled
  have countEq : count = 2#usize := UScalar.eq_of_val_eq (by rw [countVal, oneTail]; rfl)
  subst count
  obtain ⟨journal, created, journalAt⟩ := journal_created readyStorage readiness 2#usize () ()
    (alloc.vec.Vec.new (Option desc.prepared.Receipt)) rfl
  let start : Residual := ⟨plan, 0#usize, false, entry, journal⟩
  let paused := nextResidual start 1#usize chosen first.next.handle first.receipt
  let finished := nextResidual paused 2#usize chosen second.next.handle second.receipt
  let execution : Execution := ⟨plan, finished.journal, .Completed⟩
  have startAt : AtCut plan entry [] start :=
    initial_cut plan compiled entry journal (by rw [← countVal]; exact journalAt)
  have firstPicked : Residual.pending start = ok (Desc.Source.primitive .Append bit) :=
    (pending_first plan false entry journal).trans (congrArg ok firstProgram)
  have tailIndexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice owned.sequence.Tail)
      plan.source.program.source.tails 0#usize = ok (tail long useLast) := by
    rw [same]
    exact (Desc.vec_index _ _ (by change 0 < 1; decide)).trans rfl
  have tailPicked : Residual.pending paused = ok (Desc.Source.primitive .Append chosen) := by
    exact pending_source_tail plan compiled 1#usize chosen first.next.handle paused.journal 0#usize
      (tail long useLast) (by decide) (successor_predecessor 0#usize 1#usize rfl) tailIndexed
  have firstSizeEq : start.journal.slots.val.length = (2#usize).val := journal_length journalAt
  have firstFilled : start.journal.filled = start.next := UScalar.eq_of_val_eq journalAt.2.1
  have denied := prefixDenial bit chosen first firstSize
  have chosenByRecord : Prepared.selected plan 0#usize first.receipt = ok chosen :=
    planSelected long bit useLast plan same first.receipt first.next.state first.state
  have retryDenied : Residual.resume_with invoker paused first.after small () =
      ok (.Paused .PrefixLimit paused, first.after, ()) :=
    resume_factory_denied reserve paused first.after first.after small () () .PrefixLimit 2#usize
      _ countCall (by change 1 < 2; decide) tailPicked denied
  have pauseRun : Run invoker small start before () (.Paused .PrefixLimit paused)
      first.after () [first.receipt] 2 :=
    .continued start before () 2#usize 1#usize _ first.after () first.receipt first.next.handle chosen
      _ first.after () [] 1 countCall (by change 0 < 2; decide) firstSizeEq firstFilled
      (successor _ _ rfl) rfl firstPicked first.call first.tag first.owner
      (fun _ => chosenByRecord)
      (by intro impossible; change 2 ≤ 1 at impossible; omega)
      (.denied paused first.after () 2#usize _ first.after () .PrefixLimit countCall
        (by change 1 < 2; decide) tailPicked denied)
  have cut : AtCut plan entry [first.receipt] paused := (pauseRun.end_at plan entry [] startAt).1
  have tailSizeEq : paused.journal.slots.val.length = (2#usize).val := by
    rw [journal_length cut.journal, oneTail]
    rfl
  have resumed : Run invoker large paused first.after () (.Stopped execution)
      second.after () [second.receipt] 1 :=
    .continued paused first.after () 2#usize 2#usize _ second.after () second.receipt second.next.handle
      chosen _ second.after () [] 0 countCall (by change 1 < 2; decide) tailSizeEq rfl
      (successor _ _ rfl) rfl tailPicked second.call second.tag second.owner
      (by intro impossible; change 2 < 2 at impossible; omega) (fun _ => rfl)
      (.completed finished second.after () 2#usize countCall (by change ¬ (2 < 2); decide))
  have started : Prepared.start_backed readyStorage invoker plan before entry small () () =
      ok (.Ok (.Paused .PrefixLimit paused), first.after, (), ()) := by
    simp only [Prepared.start_backed, countCall, bind_tc_ok, created]
    change (do
      let (progress, store, provider) ← Residual.resume_with invoker start before small ()
      ok (core.result.Result.Ok progress, store, (), provider)) = _
    rw [pauseRun.emitted]
    rfl
  have caller : sequence_caller_with readyStorage invoker (source long bit useLast).program.source 2#usize
      (source long bit useLast).captures none before entry small () () =
      ok (.Ok (.Paused .PrefixLimit paused), some plan, first.after, (), ()) := by
    simp [sequence_caller_with, (admitted long bit useLast).1, (admitted long bit useLast).2, constructed, started]
  obtain ⟨value, _, contact⟩ := Receipt.bound_record_exists plan records paused.journal [first.receipt]
    _ cut.journal 0#usize sourceTail first.receipt rfl first.tag first.next.state first.state
  have read : Residual.record_for_tail paused 0#usize = ok (some value) :=
    (Receipt.residual_record_iff plan entry [first.receipt] paused cut _ _).mpr ⟨_, contact⟩
  have ordered := observeSource long bit useLast plan same first.receipt value first.next.state contact
  have foreign : paused.attempted.store ≠ foreignStore.identity := by
    change first.next.handle.store ≠ 1#u32
    rw [first.storeId]
    decide
  have finishedAt : StoppedAt plan [first.receipt, second.receipt] execution :=
    resumed.end_at plan entry [first.receipt] cut
  have actualSecond : Journal.receipt execution.journal 1#usize = ok (some second.receipt) :=
    Receipt.journal_receipt _ _ _ finishedAt.2.1 1#usize
  obtain ⟨_, _, _, firstOccurrence, _, readAfter, _, _⟩ :=
    resume_completed (factory_law reserve contents) records cut oneTail first.owns.invariant.shape
      read resumed.emitted rfl
  have againstSecond : first.receipt ≠ second.receipt := by
    intro equal
    have stateEq : first.next.state = second.next.state := Option.some.inj
      (first.state.symm.trans ((congrArg (fun receipt : desc.prepared.Receipt => receipt.outcome.resource)
        equal).trans second.state))
    have := congrArg (fun state : desc.State => state.prefix.val.length) stateEq
    rw [firstBits, secondBits] at this
    simp at this
  refine ⟨{
    start := start
    paused := paused
    middle := first.after
    after := second.after
    first := first.receipt
    second := second.receipt
    snapshot := first.next.state
    secondSnapshot := second.next.state
    execution := execution
    value := value
    startSource := same
    startCut := startAt
    firstPending := firstPicked
    caller := caller
    commit := first.commit
    pauseRun := pauseRun
    cut := cut
    snapshotTagged := first.tag
    snapshotResource := first.state
    snapshotContents := firstBits
    initiallyRecorded := Receipt.journal_receipt _ _ _ cut.journal 0#usize
    selected := chosenByRecord
    savedOperand := rfl
    stillPending := tailPicked
    denied := retryDenied
    read := read
    observes := ordered
    foreign := ?_
    resumeRun := resumed
    secondCall := second.call
    secondResource := second.state
    secondContents := secondBits
    complete := rfl
    returnedSource := same
    order := ⟨firstOccurrence, actualSecond⟩
    readAfter := readAfter
    writes := ⟨firstTrace, finalTrace⟩
    wrongReceipt := fun wrong => againstSecond (ordered.unique wrong).1
    wrongEntries := ?_ }⟩
  · exact foreign_resume reserve cut (by rw [cut.index, oneTail]; change 1 < 2; decide) foreignStore foreign large ()
  · intro wrong
    have different := (ordered.unique wrong).2
    cases long <;> cases bit <;> simp [entries] at different

/-- The original replay selects the first short field or the last long field. -/
theorem native_prefix_pause_resume (long bit : Bool) : Nonempty (Replay long bit) :=
  native_field_pause_resume long bit long

/-- The actual short template obtains the two ordered entries at its paused cut. -/
theorem short_entries : Nonempty (Replay false true) := native_prefix_pause_resume false true

/-- The actual long template obtains three ordered entries at its paused cut. -/
theorem long_entries : Nonempty (Replay true true) := native_prefix_pause_resume true true

end Minerva.Verification.Vave.ReceiptIndexedBind.Examples

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.entries' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.entries

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.source

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.checked

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.admitted

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.Replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.Replay

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.native_field_pause_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.native_field_pause_resume

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.native_prefix_pause_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.native_prefix_pause_resume

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.short_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.short_entries

/-- info: 'Minerva.Verification.Vave.ReceiptIndexedBind.Examples.long_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ReceiptIndexedBind.Examples.long_entries
