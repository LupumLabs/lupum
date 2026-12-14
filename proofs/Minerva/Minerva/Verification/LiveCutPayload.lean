import Desc.Prepared
import Minerva.Experiments.RunKoszul.LiveHidingPayloadExamples
import Minerva.Verification.VavSequenceFamily.Sequence
import Minerva.Verification.Vave.SequenceReadoutExamples
import Vav.Checker.Canonical

/-! The generated Desc factory connects the retained occurrence payload to
the consuming parity replay and its committed receipt. The hidden identity
step belongs to the mathematical history. -/

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence vave.continuation.sequence.family
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily
open CategoryTheory Minerva.Experiments.RunKoszul
open EndingCells.LiveHiding.Payload

namespace Minerva.Verification.LiveCutPayload

/-- The source submitted by the native singleton control. Its only tail uses
a unary identity template and selects the first argument of the binary
continuation. The quotations retain the canonical bytes of parameter zero. -/
def paritySource : owned.sequence.Captured :=
  let parameter : core.Term := .Parameter 0#usize
  let quotation (arity : Usize) : encoding.Quotation :=
    ⟨⟨arity, Vav.quoteTarget parameter⟩, ⟨arity, parameter⟩,
      ⟨Vav.targetCanonicalBytes parameter, by change 13 ≤ Usize.max; scalar_tac⟩⟩
  let identity := quotation 1#usize
  let template : record.Program :=
    ⟨⟨identity, 0#usize, ⟨1#usize, 1#usize⟩⟩,
      ⟨1#usize, .Value identity.source identity.term, 1#usize, 1#usize⟩⟩
  let tail : owned.sequence.Tail := ⟨.Append, template, ⟨false, quotation 2#usize⟩⟩
  let raw : owned.sequence.Source :=
    ⟨0#u8, ⟨.Append, .Constant false⟩, ⟨[tail], by change 1 ≤ Usize.max; scalar_tac⟩⟩
  ⟨⟨raw⟩, alloc.vec.Vec.new Bool⟩

private abbrev parityInvoker := Readout.Examples.budgeted Readout.Examples.checkedInvoker ()

/-- Resource limits of the native singleton control. -/
def nativeLimits : desc.prepared.Limits := ⟨1#usize, 32#usize⟩

/-- Six successful reservations for the prefix, local trace, history,
packet view, returned resource, and cumulative trace, in that order. -/
abbrev FirstReservations {R E : Type} (reserve : desc.prepared.Reservation R E)
    (initial final : R) : Prop :=
  Desc.Prepared.Schedule.Calls reserve initial (Desc.Prepared.Schedule.accepted
    [.booleans 1#usize, .events 1#usize, .packets 1#usize,
      .booleans 1#usize, .booleans 1#usize, .events 1#usize]) final

/-- Both calls through the generated Desc factory, starting at the admitted
sequence cut. The reservation provider models the boundary used by Rust's
`desc::prepared::Prepared::new`; the native `Heap` is outside the extraction. -/
structure FactoryReplay {R E : Type} (reserve : desc.prepared.Reservation R E)
    (initial final : R) (start paused : Residual) (before middle : desc.Store)
    (receipt : desc.prepared.Receipt) : Prop where
  first : ∃ prepared,
    desc.prepared.prepared_factory_extraction_root reserve before
      (Desc.Source.primitive .Append false) start.attempted (Slice.new Bool)
      nativeLimits initial = ok (.Ok prepared, Desc.Prepared.factoryWriteback before, final) ∧
    prepared.store = before ∧
    Desc.Prepared.Ready prepared ⟨start.attempted, receipt.retired_state⟩
      (Desc.Source.request .Append false) ∧
    prepared.commit = ok (receipt, { prepared with store := middle })
  second : desc.prepared.prepared_factory_extraction_root reserve middle
    (Desc.Source.primitive .Append true) paused.attempted (Slice.new Bool)
    nativeLimits final = ok (.Err .PrefixLimit, fun _ => middle, final)
  current : ∃ written, receipt.outcome.resource = some written ∧
    desc.Store.view middle paused.attempted = ok (.Ok written)
  run : Run (Desc.Vave.Protected.factory reserve) nativeLimits start before initial
    (.Paused .PrefixLimit paused) middle final [receipt] 2

theorem FactoryReplay.resume {R E : Type} {reserve : desc.prepared.Reservation R E}
    {initial final : R} {start paused : Residual} {before middle : desc.Store}
    {receipt : desc.prepared.Receipt} (replay : FactoryReplay reserve initial final start paused before middle receipt) :
    Residual.resume_with (Desc.Vave.Protected.factory reserve) start before nativeLimits initial =
      ok (.Paused .PrefixLimit paused, middle, final) :=
  replay.run.emitted

/-- An append against a live current handle checks the prefix and trace ceilings in order. -/
theorem appendAdmission (E : Type) (before : desc.Store) (owner : desc.Handle)
    (state : desc.State) (lease : U64) (bit : Bool) (limits : desc.prepared.Limits)
    (view : desc.Store.view before owner = ok (.Ok state))
    (renew : U64.checked_add owner.lease 1#u64 = some lease)
    (positive : state.allowance ≠ 0#u64) (epochRoom : state.epoch ≠ core.num.U64.MAX) :
    desc.prepared.admit E before (Desc.Source.primitive .Append bit) owner (Slice.new Bool) limits =
      (do
        let nextPrefix ← desc.prepared.bounded_length (alloc.vec.Vec.len state.prefix) 1#usize limits.prefix
        match nextPrefix with
        | none => ok (.Err .PrefixLimit)
        | some length =>
          let trace ← desc.prepared.bounded_length (alloc.vec.Vec.len before.trace) 1#usize limits.trace
          match trace with
          | none => ok (.Err .TraceLimit)
          | some cumulative => ok (.Ok ⟨{ owner with lease }, ⟨.Append, .Constant bit, false⟩,
              bit, none, length, cumulative, 1#usize⟩)) := by
  let program := Desc.Source.primitive .Append bit
  let step : desc.Step := ⟨.Append, .Constant bit, false⟩
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.Step)
      program.steps 0#usize = ok step :=
    (Desc.vec_index program.steps 0#usize (by change 0 < 1; decide)).trans (by rfl)
  have arity : program.arity = 0#usize := rfl
  have count : alloc.vec.Vec.len program.steps = 1#usize := UScalar.eq_of_val_eq rfl
  have env : Slice.len (Slice.new Bool) = 0#usize := UScalar.eq_of_val_eq rfl
  have events : desc.prepared.event_count true .Append = ok 1#usize := by
    simp [desc.prepared.event_count, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      desc.Kind.Insts.CoreCmpPartialEqKind.eq, desc.Kind.read_discriminant]
  change desc.prepared.admit E before program owner (Slice.new Bool) limits = _
  simp [desc.prepared.admit, view, env, arity, lift, renew, count, indexed, step,
    desc.prepared.closed_argument, desc.prepared.initial_refusal, positive, epochRoom,
    core.option.Option.is_none, events, core.convert.num.FromUsizeBool.from]
  intro _ _
  rfl

/-- The checked increment is returned exactly when it fits the configured ceiling. -/
theorem bounded_append (length limit next : Usize) (increment : next.val = length.val + 1) :
    desc.prepared.bounded_length length 1#usize limit =
      ok (if next ≤ limit then some next else none) := by
  have arithmetic := Usize.checked_add_bv_spec length 1#usize
  cases added : Usize.checked_add length 1#usize with
  | none =>
    rw [added] at arithmetic
    have bound := next.hmax
    scalar_tac
  | some actual =>
    rw [added] at arithmetic
    have equal : actual = next := UScalar.eq_of_val_eq (by have := arithmetic.2.1; scalar_tac)
    subst actual
    by_cases within : next.val ≤ limit.val <;> simp [desc.prepared.bounded_length, lift, added, within]

private theorem prefix_denies_factory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (provider : R) (before : desc.Store) (owner : desc.Handle) (bit : Bool)
    (limits : desc.prepared.Limits)
    (denied : desc.prepared.admit E before (Desc.Source.primitive .Append bit) owner (Slice.new Bool)
      limits = ok (.Err .PrefixLimit)) :
    desc.prepared.prepared_factory_extraction_root reserve before (Desc.Source.primitive .Append bit)
      owner (Slice.new Bool) limits provider = ok (.Err .PrefixLimit, fun _ => before, provider) := by
  simp [desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare,
    desc.prepared.materialize, denied, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- The same first append at prefix limit zero fails before reservation
and returns the original provider and store. -/
theorem zero_prefix_factory {R E : Type} (reserve : desc.prepared.Reservation R E) (provider : R)
    {before : desc.Store} {owner : desc.Handle} {state : desc.State}
    (view : desc.Store.view before owner = ok (.Ok state)) (lease : owner.lease.val < U64.max)
    (empty : state.prefix.val = []) (positive : state.allowance ≠ 0#u64)
    (epochRoom : state.epoch ≠ core.num.U64.MAX) :
    desc.prepared.prepared_factory_extraction_root reserve before (Desc.Source.primitive .Append false)
      owner (Slice.new Bool) { nativeLimits with «prefix» := 0#usize } provider =
      ok (.Err .PrefixLimit, fun _ => before, provider) := by
  let limits := { nativeLimits with «prefix» := 0#usize }
  obtain ⟨next, renew, _⟩ := Desc.checked_add_one owner.lease lease
  have zero : alloc.vec.Vec.len state.prefix = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  apply prefix_denies_factory
  rw [appendAdmission E before owner state next false limits view renew positive epochRoom, zero,
    bounded_append _ _ 1#usize rfl, if_neg (show ¬ 1#usize ≤ limits.prefix by decide), bind_tc_ok]

private theorem denied_without_receipts_keeps_store {start paused : Residual}
    {before after : desc.Store} {limits : desc.prepared.Limits} {initial final attempts : Nat}
    {error : desc.prepared.PrepareError Unit}
    (run : Run parityInvoker limits start before initial (.Paused error paused) after final [] attempts) :
    after = before := by
  cases run with
  | denied residual store provider count program after next error size within picked call =>
    exact (Readout.Examples.budgeted_law Readout.Examples.checked_law ()).denied _ _ _ _ _ _ _ _ call

private theorem firstInvocation {start paused : Residual} {before middle : desc.Store}
    {limits : desc.prepared.Limits} {first : desc.prepared.Receipt} {attempts : Nat}
    (run : Run parityInvoker limits start before 1 (.Paused (.Storage ()) paused) middle 0
      [first] attempts)
    (pending : Residual.pending start = ok (Desc.Source.primitive .Append false)) :
    Readout.Examples.checkedInvoker.invoke () before
      (Desc.Source.primitive .Append false) start.attempted limits = ok (.Ok first, (), middle) := by
  cases run with
  | continued current store provider count index program committed next receipt owner selected
      progress after final receipts attempts size within length filled advance distance picked call
      tagged returned selection finished tail =>
    have same := Result.ok.inj (picked.symm.trans pending)
    subst program
    change (do
      let (result, _, nextStore) ← Readout.Examples.checkedInvoker.invoke () before
        (Desc.Source.primitive .Append false) start.attempted limits
      ok (result, 0, nextStore)) = ok (.Ok first, next, committed) at call
    cases actual : Readout.Examples.checkedInvoker.invoke () before
        (Desc.Source.primitive .Append false) start.attempted limits with
    | fail e => simp [actual] at call
    | div => simp [actual] at call
    | ok value =>
      obtain ⟨result, ⟨⟩, nextStore⟩ := value
      simp only [actual, bind_tc_ok] at call
      obtain ⟨rfl, -, rfl⟩ := call
      rw [denied_without_receipts_keeps_store tail]

private theorem commit_matches_fixture {before committed : desc.Store} {owner : desc.Handle}
    {limits : desc.prepared.Limits} {receipt : desc.prepared.Receipt} (wf : Desc.Wf before)
    (call : Readout.Examples.checkedInvoker.invoke () before
      (Desc.Source.primitive .Append false) owner limits = ok (.Ok receipt, (), committed))
    {prepared : desc.prepared.Prepared} {original : desc.State} (store : prepared.store = before)
    (ready : Desc.Prepared.Ready prepared ⟨owner, original⟩ (Desc.Source.request .Append false)) :
    Desc.Prepared.Ready prepared ⟨owner, receipt.retired_state⟩ (Desc.Source.request .Append false) ∧
      prepared.commit = ok (receipt, { prepared with store := committed }) := by
  let request := Desc.Source.request .Append false
  have returned := (Readout.Examples.checked_law.returned () before request owner limits
    receipt () committed rfl wf call).1
  let actual := Desc.Prepared.retained prepared ready.bounds
  let after := Desc.Prepared.committed prepared
  have generated : prepared.commit = ok (actual, { prepared with store := after }) :=
    Desc.Prepared.commit_eq prepared ready.bounds
  have raw : desc.Store.run before request.program owner request.env =
      ok (.Ok (actual.outcome, actual.owner), after) := by
    have correspondence := ready.correspondence
    rw [generated, store] at correspondence
    exact correspondence.symm
  have sameAfter : after = committed :=
    congrArg Prod.snd (Result.ok.inj (raw.symm.trans returned.raw))
  have viewed := ready.view
  rw [store] at viewed
  have actualPost : Desc.Vave.Protected.Demand.CommitPost
      ⟨request.program, owner, limits⟩ before after actual :=
    ⟨raw, by rw [ready.retired_state]; exact viewed, congrArg desc.Store.trace store,
      by rw [sameAfter]; exact returned.wf, ready.stale⟩
  obtain ⟨sameReceipt, sameStore⟩ := actualPost.unique returned
  have retired := core.result.Result.Ok.inj (Result.ok.inj (viewed.symm.trans returned.prior))
  exact ⟨by rw [← retired]; exact ready,
    by simpa only [sameReceipt, sameStore] using generated⟩

private theorem fixtureCommit {before committed : desc.Store} (origin : Desc.Claim)
    (owns : Desc.Owns before [origin]) (lease : origin.handle.lease.val < U64.max)
    (room : Desc.StoreRunRoom before (Desc.Source.primitive .Append false) origin.state)
    (limits : desc.prepared.Limits) (receipt : desc.prepared.Receipt)
    (call : Readout.Examples.checkedInvoker.invoke () before
      (Desc.Source.primitive .Append false) origin.handle limits = ok (.Ok receipt, (), committed)) :
    ∃ prepared, prepared.store = before ∧
      Desc.Prepared.Ready prepared ⟨origin.handle, receipt.retired_state⟩ (Desc.Source.request .Append false) ∧
      prepared.commit = ok (receipt, { prepared with store := committed }) := by
  obtain ⟨prepared, store, ready⟩ := Desc.Prepared.realizable before origin
    (Desc.Source.request .Append false) owns.invariant.shape owns.head lease room
  exact ⟨prepared, store, commit_matches_fixture owns.invariant.shape call store ready⟩

private def firstAdmission (owner : desc.Handle) : desc.prepared.Admission :=
  ⟨{ owner with lease := 1#u64 }, ⟨.Append, .Constant false, false⟩,
    false, none, 1#usize, 1#usize, 1#usize⟩

private theorem firstAdmitted (E : Type) {before : desc.Store} {owner : desc.Handle} {state : desc.State}
    (view : desc.Store.view before owner = ok (.Ok state))
    (renew : U64.checked_add owner.lease 1#u64 = some 1#u64)
    (positive : state.allowance ≠ 0#u64) (epochRoom : state.epoch ≠ core.num.U64.MAX)
    (empty : alloc.vec.Vec.len state.prefix = 0#usize) (silent : alloc.vec.Vec.len before.trace = 0#usize) :
    desc.prepared.admit E before (Desc.Source.primitive .Append false) owner (Slice.new Bool) nativeLimits =
      ok (.Ok (firstAdmission owner)) := by
  rw [appendAdmission E before owner state 1#u64 false nativeLimits view renew positive epochRoom, empty, silent]
  simp only [bounded_append 0#usize nativeLimits.prefix 1#usize rfl,
    bounded_append 0#usize nativeLimits.trace 1#usize rfl, if_pos (show 1#usize ≤ nativeLimits.prefix by decide),
    if_pos (show 1#usize ≤ nativeLimits.trace by decide), bind_tc_ok, firstAdmission]

private theorem firstFactory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (initial final : R) (law : Desc.Prepared.ReservationContents reserve)
    (calls : FirstReservations reserve initial final) {before middle : desc.Store}
    {owner : desc.Handle} {receipt : desc.prepared.Receipt} {limits : desc.prepared.Limits}
    (wf : Desc.Wf before)
    (admitted : desc.prepared.admit E before (Desc.Source.primitive .Append false) owner
      (Slice.new Bool) nativeLimits = ok (.Ok (firstAdmission owner)))
    (fixture : Readout.Examples.checkedInvoker.invoke () before
      (Desc.Source.primitive .Append false) owner limits = ok (.Ok receipt, (), middle)) :
    ∃ prepared,
      desc.prepared.prepared_factory_extraction_root reserve before (Desc.Source.primitive .Append false)
        owner (Slice.new Bool) nativeLimits initial =
        ok (.Ok prepared, Desc.Prepared.factoryWriteback before, final) ∧
      prepared.store = before ∧
      Desc.Prepared.Ready prepared ⟨owner, receipt.retired_state⟩ (Desc.Source.request .Append false) ∧
      prepared.commit = ok (receipt, { prepared with store := middle }) ∧
      (Desc.Vave.Protected.factory reserve).invoke initial before (Desc.Source.primitive .Append false)
        owner nativeLimits = ok (.Ok receipt, final, middle) := by
  obtain ⟨original, prepared, built, store, ready⟩ := Desc.Prepared.Acceptance.factory reserve law
    before wf (Desc.Source.request .Append false) owner nativeLimits
    (firstAdmission owner) initial final admitted calls
  obtain ⟨ready, commit⟩ := commit_matches_fixture wf fixture store ready
  simp only [Desc.Source.request] at built
  refine ⟨prepared, built, store, ready, commit, ?_⟩
  simp [Desc.Vave.Protected.factory, built, commit, Desc.Prepared.factoryWriteback]

private theorem replayFactoryRun {R E : Type} {reserve : desc.prepared.Reservation R E}
    {initial final : R} {start paused : Residual} {before middle : desc.Store}
    {receipt : desc.prepared.Receipt} {limits : desc.prepared.Limits}
    (fixture : Run parityInvoker limits start before 1 (.Paused (.Storage ()) paused) middle 0 [receipt] 2)
    (first : Residual.pending start = ok (Desc.Source.primitive .Append false))
    (second : Residual.pending paused = ok (Desc.Source.primitive .Append true))
    (accept : (Desc.Vave.Protected.factory reserve).invoke initial before
      (Desc.Source.primitive .Append false) start.attempted nativeLimits = ok (.Ok receipt, final, middle))
    (deny : (Desc.Vave.Protected.factory reserve).invoke final middle
      (Desc.Source.primitive .Append true) paused.attempted nativeLimits = ok (.Err .PrefixLimit, final, middle)) :
    Run (Desc.Vave.Protected.factory reserve) nativeLimits start before initial
      (.Paused .PrefixLimit paused) middle final [receipt] 2 := by
  cases fixture with
  | continued current store provider count index program intermediate next receipt owner selected
      progress after last receipts attempts size within length filled advance distance picked call
      tagged returned selection finished tail =>
    have same := Result.ok.inj (picked.symm.trans first)
    subst program
    have sameStore := denied_without_receipts_keeps_store tail
    subst intermediate
    cases tail with
    | denied residual store provider count program after next error tailSize tailWithin tailPicked tailCall =>
      have same := Result.ok.inj (tailPicked.symm.trans second)
      subst program
      exact .continued _ _ initial _ _ _ _ final _ _ _ _ _ final [] 1 size within length filled
        advance distance picked accept tagged returned selection finished
        (.denied _ _ final _ _ _ final .PrefixLimit tailSize tailWithin tailPicked deny)

private theorem secondFactory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (provider : R) (middle : desc.Store) (owner : desc.Handle) (written : desc.State)
    (current : desc.Store.view middle owner = ok (.Ok written)) (lease : owner.lease = 1#u64)
    (contents : written.prefix.val = [false]) (epoch : written.epoch.val = 1)
    (allowance : written.allowance.val + 1 = 2) :
    desc.prepared.prepared_factory_extraction_root reserve middle (Desc.Source.primitive .Append true)
      owner (Slice.new Bool) nativeLimits provider = ok (.Err .PrefixLimit, fun _ => middle, provider) := by
  apply prefix_denies_factory
  have renew : U64.checked_add owner.lease 1#u64 = some 2#u64 := by rw [lease]; decide
  have oneEpoch : written.epoch = 1#u64 := UScalar.eq_of_val_eq epoch
  have oneAllowance : written.allowance = 1#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  have oneBit : alloc.vec.Vec.len written.prefix = 1#usize :=
    UScalar.eq_of_val_eq (by simp [contents])
  rw [appendAdmission E middle owner written 2#u64 true nativeLimits current renew
    (by rw [oneAllowance]; decide) (by rw [oneEpoch]; decide), oneBit,
    bounded_append _ _ 2#usize rfl, if_neg (show ¬ 2#usize ≤ nativeLimits.prefix by decide), bind_tc_ok]

private theorem pendingSecond {plan : Prepared} {entry : desc.Handle} {paused : Residual}
    {receipt : desc.prepared.Receipt} (cut : AtCut plan entry [receipt] paused)
    (alternatives : plan.tails.val = [⟨Desc.Source.primitive .Append false, Desc.Source.primitive .Append true⟩])
    (selected : paused.selected = true) :
    Residual.pending paused = ok (Desc.Source.primitive .Append true) := by
  obtain ⟨prepared, next, bit, owner, journal⟩ := paused
  have planEq : prepared = plan := cut.prepared_eq
  have index : next = 1#usize := UScalar.eq_of_val_eq cut.index
  change bit = true at selected
  subst prepared next bit
  have fetched := Desc.vec_index plan.tails 0#usize (by simp [alternatives])
  have same : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Alternatives)
      plan.tails 0#usize = ok ⟨Desc.Source.primitive .Append false, Desc.Source.primitive .Append true⟩ := by
    simpa [alternatives] using fetched
  exact pending_tail plan 1#usize true owner journal 0#usize _ (by decide)
    (successor_predecessor _ _ rfl) same

private def ordinal (width : Usize) : finite.Code := ⟨.Fin width⟩

private theorem ordinalWf (width : Usize) : VavFinite.Code.Wf (ordinal width) :=
  VavFinite.Node.Wf.fin width

private def boolIndex (bit : Bool) : finite.Value := .Index (if bit then 1#usize else 0#usize)

private def replayPayload (bits : List Bool) {n : Nat} (size : bits.length = n) : Fin n → Bool :=
  fun i => bits.get (Fin.cast size.symm i)

private theorem replayPayload_contents (bits : List Bool) {n : Nat} (size : bits.length = n) :
    List.ofFn (replayPayload bits size) = bits := by
  subst n
  exact List.ofFn_get bits

open LiveHidingPayloadExamples

private abbrev payloadFamily := retainedPayload CyclicLossExamples.residual false

private def replayRecord (value : payloadFamily.obj retained) :
    RankedRecord (originRank CyclicLossExamples.residual) ((Functor.const _).obj Bool)
      (project.obj LiveHidingPayloadExamples.after) :=
  ⟨savedRecord.1, fun i => value (Fin.cast (savedRecord_length.trans retained_count.symm) i)⟩

/-- The same retained receipt supplies the payload at the residual cut and
both concrete refinements. The budgeted fixture provides the readout trace.
The factory replay proves the two calls at the native limits, conditional
on successful empty-buffer reservations for the first call. -/
theorem retained_singleton_replay (limits : desc.prepared.Limits) :
    ∃ (start paused : Residual) (before middle : desc.Store)
      (receipt : desc.prepared.Receipt) (stage : SuccessfulStage)
      (family : ReceiptFamily) (normal : ReceiptNormal),
      start.prepared.source = paritySource ∧
      paused.prepared.source = paritySource ∧
      owned.sequence.Program.admit paritySource.program.source 2#usize = ok (.Ok paritySource.program) ∧
      owned.sequence.Program.capture paritySource.program paritySource.captures = ok (.Ok paritySource) ∧
      start.prepared.source.captures.val = [] ∧
      start.prepared.first = Desc.Source.primitive .Append false ∧
      AtCut start.prepared start.attempted [] start ∧
      AtCut start.prepared start.attempted [receipt] paused ∧
      (∃ prepared, prepared.store = before ∧
        Desc.Prepared.Ready prepared ⟨start.attempted, receipt.retired_state⟩ (Desc.Source.request .Append false) ∧
        prepared.commit = ok (receipt, { prepared with store := middle })) ∧
      Run parityInvoker limits start before 1 (.Paused (.Storage ()) paused) middle 0 [receipt] 2 ∧
      Residual.resume_with parityInvoker start before limits 1 =
        ok (.Paused (.Storage ()) paused, middle, 0) ∧
      Journal.receipt paused.journal 0#usize = ok (some receipt) ∧
      Residual.successful_for_tail paused 0#usize = ok (.Ok stage) ∧
      VavSequenceFamily.Native.StageAt start.prepared [receipt] 0#usize stage ∧
      stage.producer = 0#usize ∧ stage.receipt = receipt ∧ receipt.outcome.resource = some stage.snapshot ∧
      stage.snapshot.prefix.val = [false] ∧
      Readout.build stage.source = ok ⟨[false], [true]⟩ ∧
      SuccessfulStage.family stage (ordinal 1#usize) (ordinal 2#usize) 2#usize = ok (.Ok family) ∧
      ReceiptFamily.normalize family (boolIndex (stage.snapshot.prefix.val.headD false)) = ok (.Ok normal) ∧
      normal.receipt = receipt ∧ normal.count.val = retained.val.card ∧ normal.normal.width.val = 2 ∧
      normal.normal.rank.val = 0 ∧ ReceiptNormal.decode normal = ok (.Ok (.Index 0#usize)) ∧
      (∃ (residualValue : payloadFamily.obj retained)
        (beforeValue : (project ⋙ payloadFamily).obj LiveHidingPayloadExamples.before)
        (afterValue : (project ⋙ payloadFamily).obj LiveHidingPayloadExamples.after),
        List.ofFn residualValue = stage.snapshot.prefix.val ∧
        List.ofFn beforeValue = stage.snapshot.prefix.val ∧
        List.ofFn afterValue = stage.snapshot.prefix.val ∧
        (project ⋙ payloadFamily).map hiddenStep beforeValue = afterValue ∧
        replayRecord residualValue ∈ concreteEntries ∧ replayRecord residualValue ∈ residualEntries) ∧
      (∀ {R E : Type} (reserve : desc.prepared.Reservation R E) (initial final : R),
        Desc.Prepared.ReservationContents reserve → FirstReservations reserve initial final →
        FactoryReplay reserve initial final start paused before middle receipt) := by
  obtain ⟨paused, middle, _, receipt, _, _, _, run, _, _, _, _⟩ :=
    Readout.Examples.paused_parity_trace limits
  have call := firstInvocation run (pending_first _ _ _ _)
  obtain ⟨logical, store, ready, committedCall⟩ := fixtureCommit _ (Readout.Examples.start_owns 2#u64)
    (by change 0 < U64.max; scalar_tac) (by
      constructor
      · change 0 + 1 ≤ Usize.max
        scalar_tac
      · change 0 + 2 * 1 ≤ Usize.max
        scalar_tac) limits receipt call
  have step := Readout.call_outcome Readout.Examples.checked_law () _ .Append false _ [] limits
    receipt () middle call (Readout.Examples.start_owns 2#u64) (by
      constructor
      · change 0 + 1 ≤ Usize.max
        scalar_tac
      · change 0 + 2 * 1 ≤ Usize.max
        scalar_tac)
  obtain ⟨written, transition, success, _, _⟩ := step.2.2.2 (by decide) (by decide)
  obtain ⟨tag, snapshot, _⟩ := success rfl
  have contents : written.prefix.val = [false] := transition.2.2.1
  have ended := run.end_at _ _ [] (initial_cut _ Readout.Examples.parity_compiled _ _
    (by exact ⟨by decide, rfl, rfl⟩))
  let stage : SuccessfulStage := ⟨paused.prepared.source, 0#usize, receipt, written⟩
  have stageSpec := VavSequenceFamily.Native.residual_stage_iff _ _ _ paused ended.1 0#usize stage
  have got := stageSpec.mpr
    ⟨congrArg Prepared.source ended.1.prepared_eq, rfl, by decide, rfl, tag, snapshot⟩
  have contact := stageSpec.mp got
  have checked : RecordsChecked stage.source := by
    change RecordsChecked paused.prepared.source
    rw [ended.1.prepared_eq]
    exact Readout.Examples.parity_records_checked
  let profile : Readout.Profile stage.source := ⟨[false], [true]⟩
  have builtProfile : Readout.build stage.source = ok profile := by
    change Readout.build paused.prepared.source = ok ⟨[false], [true]⟩
    rw [ended.1.prepared_eq]
    exact Readout.Examples.generated_parity_and_complement.1
  have accepted : Descent.checkSource stage.source ⟨1, 2⟩ = ok true := by
    rw [Descent.checkSource_of_build _ _ _ builtProfile]
    simp [Descent.check, profile]
  obtain ⟨base, constructed⟩ :=
    (new_accepted_iff stage.source checked (ordinal 1#usize) (ordinal 2#usize)
      (ordinalWf _) (ordinalWf _) 2#usize (by
        change paused.prepared.source.program.source.tails.val.length * 2 ≤ 2
        rw [ended.1.prepared_eq]
        decide)).mpr accepted
  have made := new_readout stage.source checked
    (ordinal 1#usize) (ordinal 2#usize) (ordinalWf _) (ordinalWf _) 2#usize base constructed
  let family : ReceiptFamily := ⟨base, 0#usize, receipt, written⟩
  have built := (VavSequenceFamily.Native.family_success_iff stage _ _ _ family).mpr
    ⟨constructed, rfl, rfl, rfl⟩
  have count : alloc.vec.Vec.len family.snapshot.prefix = 1#usize :=
    UScalar.eq_of_val_eq (by simpa [family] using congrArg List.length contents)
  have selected : selectedCode base (alloc.vec.Vec.len family.snapshot.prefix) = ordinal 2#usize := by
    rw [count]
    exact made.2.2.1
  obtain ⟨value, returned, exactValue⟩ := VavFinite.Code.normalize_realizes
    (ordinal 2#usize) (ordinalWf _) (.Index 0#usize) (show Fin 2 from 0) (.index rfl)
  let normal : ReceiptNormal := ⟨base, receipt, 0#usize, alloc.vec.Vec.len family.snapshot.prefix, value⟩
  have normalized :=
    (VavSequenceFamily.Native.normalize_success_iff family (.Index 0#usize) normal).mpr
      ⟨rfl, rfl, rfl, rfl, by rw [selected]; exact returned⟩
  have decoded := (VavSequenceFamily.Native.end_normalization _ Readout.Examples.parity_records_checked _ _ _ ended
    _ _ got _ _ (ordinalWf _) (ordinalWf _) _ _ built _ _ normalized).2.2.2
  refine ⟨_, paused, _, middle, receipt, stage, family, normal, rfl, ?_, ?_, ?_, rfl, rfl, ?_, ended.1,
    ⟨logical, store, ready, committedCall⟩, run, run.emitted, ?_, got,
    contact, rfl, rfl, snapshot, contents, builtProfile, built, ?_, rfl, ?_, exactValue.1, exactValue.2, decoded, ?_, ?_⟩
  · rw [ended.1.prepared_eq]
    rfl
  · exact (admission_iff _ _ _).mpr ⟨by decide, Readout.Examples.parity_compiled.1.1, rfl⟩
  · exact (capture_iff _ _ _).mpr ⟨Readout.Examples.parity_compiled.1.2, rfl⟩
  · exact initial_cut _ Readout.Examples.parity_compiled _ _ ⟨by decide, rfl, rfl⟩
  · exact VavSequenceFamily.Receipt.journal_receipt _ _ _ ended.1.journal 0#usize
  · simpa [stage, contents, boolIndex] using normalized
  · exact (congrArg UScalar.val count).trans retained_count.symm
  · have size : stage.snapshot.prefix.val.length = retained.val.card := by
      rw [contents, retained_count]
      rfl
    have leftSize : stage.snapshot.prefix.val.length =
        (project.obj LiveHidingPayloadExamples.before).val.card := by rw [project_before]; exact size
    have rightSize : stage.snapshot.prefix.val.length =
        (project.obj LiveHidingPayloadExamples.after).val.card := by rw [project_after]; exact size
    have payloadMatches : replayPayload stage.snapshot.prefix.val size = retainedContent := by
      apply List.ofFn_injective
      rw [replayPayload_contents, contents]
      simp [retainedContent, retained_count]
    have recordMatches : replayRecord (replayPayload stage.snapshot.prefix.val size) = savedRecord := by
      rw [payloadMatches]
      rfl
    refine ⟨replayPayload _ size, replayPayload _ leftSize, replayPayload _ rightSize,
      replayPayload_contents _ _, replayPayload_contents _ _, replayPayload_contents _ _, ?_, ?_, ?_⟩
    · exact (hidden_payload_transport CyclicLossExamples.inverse CyclicLossExamples.distinct
        CyclicLossExamples.terminal false hiddenStep hiddenAppend (replayPayload _ leftSize)).trans rfl
    · rw [recordMatches]
      exact savedRecord_in_extension
    · rw [recordMatches, ← extension_projects]
      exact savedRecord_in_extension
  · intro R E reserve initial final law calls
    have owns := Readout.Examples.start_owns 2#u64
    have admitted := firstAdmitted E owns.head (by decide) (by decide) (by decide) rfl rfl
    obtain ⟨prepared, created, sourceStore, actualReady, committed, accepted⟩ :=
      firstFactory reserve initial final law calls owns.invariant.shape admitted call
    have originalOwner : receipt.owner = some paused.attempted := ended.1.attempted
    have current := (step.1.returned_owns ⟨⟨paused.attempted, written⟩, snapshot, originalOwner⟩).1.head
    have retained_eq := congrArg Prod.fst
      (Result.ok.inj ((Desc.Prepared.commit_eq prepared actualReady.bounds).symm.trans committed))
    have resource : prepared.outcome.resource = some written :=
      (congrArg (fun value : desc.prepared.Receipt => value.outcome.resource) retained_eq).trans snapshot
    have renewed : prepared.renewed = paused.attempted := Option.some.inj (by
      simpa [Desc.Prepared.retained, resource] using
        (congrArg desc.prepared.Receipt.owner retained_eq).trans originalOwner)
    have lease : paused.attempted.lease = 1#u64 := by
      apply UScalar.eq_of_val_eq
      rw [← renewed]
      exact actualReady.generation
    have rejected := secondFactory reserve final middle paused.attempted written current lease contents
      transition.2.2.2.1 transition.2.2.2.2
    have denied := Desc.Vave.Protected.factory_error reserve middle (Desc.Source.primitive .Append true)
      paused.attempted nativeLimits final final .PrefixLimit (fun _ => middle) rejected
    have selection := Readout.cut_selected _ Readout.Examples.parity_records_checked
      ⟨[false], [true]⟩ Readout.Examples.generated_parity_and_complement.1 _ _ paused ended.1 receipt
      rfl written snapshot ended.2
    rw [ended.1.index, contents] at selection
    have selected : paused.selected = true := (Option.some.inj (show some true = _ from selection)).symm
    exact ⟨⟨prepared, created, sourceStore, actualReady, committed⟩, rejected,
      ⟨written, snapshot, current⟩,
      replayFactoryRun run (pending_first _ _ _ _) (pendingSecond ended.1 rfl selected) accepted denied⟩

end Minerva.Verification.LiveCutPayload

/-- info: 'Minerva.Verification.LiveCutPayload.paritySource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutPayload.paritySource

/-- info: 'Minerva.Verification.LiveCutPayload.FactoryReplay.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutPayload.FactoryReplay.resume

/-- info: 'Minerva.Verification.LiveCutPayload.zero_prefix_factory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutPayload.zero_prefix_factory

/-- info: 'Minerva.Verification.LiveCutPayload.retained_singleton_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutPayload.retained_singleton_replay

/-- info: 'Minerva.Verification.LiveCutPayload.appendAdmission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutPayload.appendAdmission

/-- info: 'Minerva.Verification.LiveCutPayload.bounded_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutPayload.bounded_append
