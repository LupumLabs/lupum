import Minerva.Verification.PublishedReceiptCustody
import Desc.Source

/-! Two successive returns from the same live slot have equal complete
allowance-refusal outcomes. The caller can retain either occurrence, both, or
neither. This fixture erases all native capacities and allocation identities,
retaining vector contents and a unit retirement state. Interpreting the two
successful checkouts on a Rust bank
requires each actual backing grant to pass, including the second check on the
displaced cumulative trace. The public integration test
`copied_refusal_observation_survives_same_bank_reuse` primes that backing. -/

open Aeneas Aeneas.Std Result
open affectio _root_.Desc _root_.Desc.Prepared
namespace Minerva.Verification.PublishedReceiptCustody.Examples

private def handle (lease : U64) : desc.Handle := ⟨0#u32, 0#usize, lease⟩
private def state := freshState 0#usize 0#u64
private def store (lease : U64) (trace : alloc.vec.Vec desc.Event) : desc.Store :=
  ⟨0#u32, ⟨[state], by scalar_tac⟩, ⟨[lease], by scalar_tac⟩, trace⟩
private def request := Source.request .Append true
private def limits : desc.prepared.Limits := ⟨0#usize, 2#usize⟩
private def step : desc.Step := ⟨.Append, .Constant true, false⟩
private def packet : desc.Packet := ⟨true, state, ⟨0#u64, 0#u64, true, false⟩⟩
private def singleton {α : Type} (x : α) : alloc.vec.Vec α := ⟨[x], by scalar_tac⟩
private def refused : desc.Outcome := ⟨.Refusal, singleton packet, some state, singleton .RefuseAllowance⟩

private theorem single_eq {α : Type} (x : α) : desc.single x = ok (singleton x) := by
  obtain ⟨v, eq, fields⟩ := single_spec x
  exact eq.trans (congrArg ok (Subtype.ext fields))

private theorem evaluated : desc.run_admitted request.program request.env state = ok refused := by
  apply run_single_stopped _ _ _ step _ rfl
  simp only [desc.primitive, step, desc.read, bind_tc_ok, show state.allowance = 0#u64 from rfl,
    state_clone, single_eq]
  rfl

private theorem live (lease : U64) (trace : alloc.vec.Vec desc.Event) :
    desc.Store.view (store lease trace) (handle lease) = ok (.Ok state) :=
  view_live (show Wf (store lease trace) from rfl)
    (show Current (store lease trace) (handle lease) from ⟨rfl, rfl⟩) rfl

private theorem checkedSize (x y z : Usize) (sum : z.val = x.val + y.val) :
    Usize.checked_add x y = some z := by
  have spec := Usize.checked_add_bv_spec x y
  cases eq : Usize.checked_add x y with
  | none => rw [eq] at spec; have := z.hmax; scalar_tac
  | some v =>
    rw [eq] at spec
    exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans sum.symm))

private theorem checkedLease (x z : U64) (sum : z.val = x.val + 1) :
    U64.checked_add x 1#u64 = some z := by
  have spec := U64.checked_add_bv_spec x 1#u64
  cases eq : U64.checked_add x 1#u64 with
  | none => rw [eq] at spec; have := z.hmax; scalar_tac
  | some v =>
    rw [eq] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simpa [sum] using spec.2.1))

private def admission (next : U64) (length : Usize) : desc.prepared.Admission :=
  ⟨handle next, step, true, some .RefuseAllowance, 0#usize, length, 1#usize⟩

private theorem decision (lease next : U64) (trace : alloc.vec.Vec desc.Event) (length : Usize)
    (generation : next.val = lease.val + 1) (total : length.val = trace.val.length + 1) :
    desc.prepared.admit desc.prepared.bank.Error (store lease trace) request.program (handle lease)
      request.env limits =
      ok (if length ≤ 2#usize then .Ok (admission next length) else .Err .TraceLimit) := by
  have selected : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.Step)
      request.program.steps 0#usize = ok step :=
    vec_index request.program.steps 0#usize (by change 0 < 1; decide)
  have prefixSum := checkedSize 0#usize 0#usize 0#usize rfl
  have traceSum := checkedSize (alloc.vec.Vec.len trace) 1#usize length (by simpa using total)
  unfold desc.prepared.admit
  rw [live]
  simp only [bind_tc_ok, show Slice.len request.env = request.program.arity from rfl,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    show (handle lease).lease = lease from rfl, checkedLease lease next generation, lift,
    show alloc.vec.Vec.len request.program.steps = 1#usize from UScalar.eq_of_val_eq rfl, selected,
    step, desc.prepared.closed_argument, desc.prepared.initial_refusal,
    show state.allowance = 0#u64 from rfl, core.option.Option.is_none, desc.prepared.event_count,
    core.convert.num.FromUsizeBool.from, desc.prepared.bounded_length,
    show alloc.vec.Vec.len state.prefix = 0#usize from UScalar.eq_of_val_eq rfl,
    show (store lease trace).trace = trace from rfl, limits]
  by_cases fits : length.val ≤ 2 <;>
    simp [prefixSum, traceSum, fits, admission, handle, step]


/-- An executable contents interpretation for the three native leaves. Unit
carries no claim about allocator capacity or allocation identity. -/
private def clear : desc.prepared.bank.Retirement Unit :=
  ⟨fun _ _ => ok (alloc.vec.Vec.new Bool, ()),
   fun _ _ => ok (alloc.vec.Vec.new desc.Event, ()),
   fun _ v => ok ((alloc.vec.Vec.new desc.Packet, v.val.head?), ())⟩

private theorem clear_valid : Retirement.Primitives clear (fun _ => True) := by
  constructor
  · intro _ _ _; exact ⟨(), rfl, trivial⟩
  · intro _ _ _; exact ⟨(), rfl, trivial⟩
  · intro _ v p _ contents
    refine ⟨(), ?_, trivial⟩
    cases p <;> simp [clear, contents]

private def client (lease : U64) (trace : alloc.vec.Vec desc.Event) (archive : List Publication) :
    Client Unit := ⟨store lease trace, some Bank.emptyBuffers, (), archive⟩

private def record (lease : U64) : Publication := ⟨handle lease, observe refused⟩

private def save (keep : Bool) (lease : U64) (old : List Publication) : List Publication :=
  if keep then record lease :: old else old

private theorem round (lease next : U64) (before after : alloc.vec.Vec desc.Event)
    (length : Usize) (keep : Bool) (archive : List Publication)
    (generation : next.val = lease.val + 1) (total : length.val = before.val.length + 1)
    (fits : length ≤ 2#usize) (trace : after.val = before.val ++ [.RefuseAllowance]) :
    useBank clear keep request (handle lease) limits (client lease before archive) =
        ok (.Ok (some (handle next)), client next after (save keep lease archive)) ∧
      desc.Store.run (store lease before) request.program (handle lease) request.env =
        ok (.Ok (refused, some (handle next)), store next after) ∧
      WritebackAt clear request (handle lease) limits (client lease before archive)
        (store next after) () refused (some (handle next)) := by
  have admitted := decision lease next before length generation total
  rw [if_pos fits] at admitted
  obtain ⟨original, p, storage, _, same, ready, _, checkout, run, _, _, erased⟩ :=
    use_admitted clear clear_valid keep request (handle lease) limits (client lease before archive)
      (admission next length) rfl rfl trivial admitted
  change p.store = store lease before at same
  have origin := ready.view
  rw [same, live] at origin
  have eqState : original = state := (core.result.Result.Ok.inj (Result.ok.inj origin)).symm
  subst original
  have eqOutcome := Result.ok.inj (ready.evaluation.symm.trans evaluated)
  have eqInstalled : p.state = state := by simpa only [eqOutcome, StoredOutcome, refused] using ready.stored
  have eqLease : p.renewed.lease = next :=
    UScalar.eq_of_val_eq (ready.generation.trans generation.symm)
  have eqHandle : p.renewed = handle next := by
    change desc.Handle.mk p.renewed.store p.renewed.key p.renewed.lease = _
    rw [ready.identity, same, ready.key, eqLease]
    rfl
  have eqTrace : p.trace = after := by
    apply Subtype.ext
    rw [ready.trace, same, eqOutcome, trace]
    rfl
  have installed : committed p = store next after := by
    rw [committed, same, eqHandle, eqInstalled, eqTrace]
    rfl
  cases storage
  constructor
  · simpa only [eqOutcome, eqHandle, installed, refused, Option.map_some, save, record, client]
      using checkout
  · constructor
    · simpa only [eqOutcome, eqHandle, installed, refused, Option.map_some, client] using run
    · simpa only [eqOutcome, eqHandle, installed, refused, Option.map_some] using erased


/-- Reached bank and interpreter results, including the read from the first
commit's erased backward value. The archive indexes the two source inputs in
this execution; the returned owners advance the same store slot. -/
structure TwoRefusals (keepFirst keepSecond : Bool) where
  retire : desc.prepared.bank.Retirement Unit
  request : Request
  limits : desc.prepared.Limits
  input : desc.Handle
  firstOwner : desc.Handle
  secondOwner : desc.Handle
  initial : Client Unit
  middle : Client Unit
  finalState : Client Unit
  outcome : desc.Outcome
  emptyArchive : initial.archive = []
  first : useBank retire keepFirst request input limits initial = ok (.Ok (some firstOwner), middle)
  second : useBank retire keepSecond request firstOwner limits middle = ok (.Ok (some secondOwner), finalState)
  firstRun : desc.Store.run initial.store request.program input request.env =
    ok (.Ok (outcome, some firstOwner), middle.store)
  secondRun : desc.Store.run middle.store request.program firstOwner request.env =
    ok (.Ok (outcome, some secondOwner), finalState.store)
  firstWriteback : WritebackAt retire request input limits initial middle.store middle.retirement
    outcome (some firstOwner)
  secondWriteback : WritebackAt retire request firstOwner limits middle finalState.store finalState.retirement
    outcome (some secondOwner)
  refused : outcome.tag = .Refusal ∧ outcome.trace.val = [.RefuseAllowance] ∧
    ∃ p, outcome.history.val = [p] ∧ outcome.resource = some p.view
  generations : resourceId input = resourceId firstOwner ∧ resourceId firstOwner = resourceId secondOwner ∧
    firstOwner.lease.val = input.lease.val + 1 ∧ secondOwner.lease.val = firstOwner.lease.val + 1
  returnedSlots : middle.home = some Bank.emptyBuffers ∧ finalState.home = some Bank.emptyBuffers
  firstLookup : lookup input finalState.archive =
    (if keepFirst then some ⟨input, observe outcome⟩ else none)
  secondLookup : lookup firstOwner finalState.archive =
    (if keepSecond then some ⟨firstOwner, observe outcome⟩ else none)
  staleInput : desc.Store.view finalState.store input = ok (.Err .Stale)
  staleFirstOwner : desc.Store.view finalState.store firstOwner = ok (.Err .Stale)
  current : ∃ s, desc.Store.view finalState.store secondOwner = ok (.Ok s)
  denied : useBank retire true request secondOwner limits finalState = ok (.Err .TraceLimit, finalState)

private def trace0 := alloc.vec.Vec.new desc.Event
private def trace1 := singleton desc.Event.RefuseAllowance
private def trace2 : alloc.vec.Vec desc.Event := ⟨[.RefuseAllowance, .RefuseAllowance], by scalar_tac⟩

/-- Both checkouts here operate on erased empty vectors. A native realization
requires adequate capacity in every role at each checkout. Retirement supplies
the displaced store trace as cumulative backing for the second grant. -/
private def execution (keepFirst keepSecond : Bool) : TwoRefusals keepFirst keepSecond := by
  let archive1 := save keepFirst 0#u64 []
  let archive2 := save keepSecond 1#u64 archive1
  have first :=
    round 0#u64 1#u64 trace0 trace1 1#usize keepFirst [] rfl rfl (by decide) rfl
  have second :=
    round 1#u64 2#u64 trace1 trace2 2#usize keepSecond archive1 rfl rfl (by decide) rfl
  have denied := decision 2#u64 3#u64 trace2 3#usize rfl rfl
  rw [if_neg (by decide)] at denied
  refine {
    retire := clear, request, limits, input := handle 0#u64, firstOwner := handle 1#u64,
    secondOwner := handle 2#u64, initial := client 0#u64 trace0 [], middle := client 1#u64 trace1 archive1,
    finalState := client 2#u64 trace2 archive2, outcome := refused, emptyArchive := rfl,
    first := first.1, second := second.1, firstRun := first.2.1, secondRun := second.2.1,
    firstWriteback := first.2.2, secondWriteback := second.2.2,
    refused := ⟨rfl, rfl, packet, rfl, rfl⟩, generations := ⟨rfl, rfl, rfl, rfl⟩,
    returnedSlots := ⟨rfl, rfl⟩, firstLookup := ?_, secondLookup := ?_,
    staleInput := ?_, staleFirstOwner := ?_, current := ⟨state, live _ _⟩, denied := ?_ }
  · cases keepFirst <;> cases keepSecond <;> rfl
  · cases keepFirst <;> cases keepSecond <;> rfl
  · apply view_stale rfl
    change some (2#u64) ≠ some (0#u64)
    decide
  · apply view_stale rfl
    change some (2#u64) ≠ some (1#u64)
    decide
  · simp only [useBank, client, denied, bind_tc_ok]

/-- A complete execution of the capacity-erased model for each retention policy. -/
theorem two_refusals (keepFirst keepSecond : Bool) : Nonempty (TwoRefusals keepFirst keepSecond) :=
  ⟨execution keepFirst keepSecond⟩

/-- Changing only the first capture produces identical generated stores, bank
contents and later outcome. No read of those final fields can determine whether
the caller recorded the first occurrence. -/
theorem retention_fork (keepSecond : Bool) :
    ∃ kept : TwoRefusals true keepSecond, ∃ skipped : TwoRefusals false keepSecond,
      kept.retire = skipped.retire ∧ kept.request = skipped.request ∧ kept.limits = skipped.limits ∧
      kept.initial = skipped.initial ∧ kept.input = skipped.input ∧ kept.firstOwner = skipped.firstOwner ∧
      kept.secondOwner = skipped.secondOwner ∧ kept.outcome = skipped.outcome ∧
      kept.finalState.store = skipped.finalState.store ∧ kept.finalState.home = skipped.finalState.home ∧
      ∀ read : desc.Store → Option Bank.Buffers → Option Publication,
        ¬ (read kept.finalState.store kept.finalState.home = lookup kept.input kept.finalState.archive ∧
           read skipped.finalState.store skipped.finalState.home = lookup skipped.input skipped.finalState.archive) := by
  let kept := execution true keepSecond
  let skipped := execution false keepSecond
  refine ⟨kept, skipped, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro read ⟨a, b⟩
  rw [kept.firstLookup] at a
  rw [skipped.firstLookup] at b
  simpa using a.symm.trans b

/-- No decoder of the complete interpreter outcome can recover the input
occurrence on every successful call, even for this one request. -/
theorem no_outcome_decoder {first second : Bool} (run : TwoRefusals first second) :
    ¬ ∃ recover : desc.Outcome → desc.Handle,
      ∀ store input outcome owner after,
        desc.Store.run store run.request.program input run.request.env = ok (.Ok (outcome, owner), after) →
        recover outcome = input := by
  rintro ⟨recover, correct⟩
  have a := correct _ _ _ _ _ run.firstRun
  have b := correct _ _ _ _ _ run.secondRun
  have same := congrArg (fun h : desc.Handle => h.lease.val) (a.symm.trans b)
  have advanced := run.generations.2.2.1
  omega

/-- Reading the old owner successfully from the generated retirement
writeback is compatible with the impossibility of every current ownership
claim for that handle, including claims with an arbitrary disjoint frame. -/
theorem no_reconstructed_grant {first second : Bool} (run : TwoRefusals first second) :
    WritebackAt run.retire run.request run.input run.limits run.initial run.middle.store
      run.middle.retirement run.outcome (some run.firstOwner) ∧
    ∀ state frame, ¬ Owns run.finalState.store (⟨run.firstOwner, state⟩ :: frame) := by
  refine ⟨run.firstWriteback, ?_⟩
  intro state frame owns
  have view : desc.Store.view run.finalState.store run.firstOwner = ok (.Ok state) := owns.head
  rw [run.staleFirstOwner] at view
  cases view

/-- Three publications reuse one lease across a different key and a different
store. Each lookup returns the entire original publication. -/
theorem lookup_distinguishes_key_and_store :
    let first : Publication := ⟨⟨0#u32, 0#usize, 3#u64⟩, ⟨.Refusal, none⟩⟩
    let otherKey : Publication := ⟨⟨0#u32, 1#usize, 3#u64⟩, ⟨.Ok, none⟩⟩
    let otherStore : Publication := ⟨⟨1#u32, 0#usize, 3#u64⟩, ⟨.Fault, none⟩⟩
    let archive := [first, otherKey, otherStore]
    lookup first.origin archive = some first ∧
      lookup otherKey.origin archive = some otherKey ∧
      lookup otherStore.origin archive = some otherStore :=
  ⟨rfl, rfl, rfl⟩

/-- The first publication retains the exact refusal observation after the
second monitored call. -/
theorem monitored_publication_has_exact_payload :
    let run := execution true true
    lookup run.input run.finalState.archive =
      some ⟨run.input, ⟨desc.Tag.Refusal,
        some (true, { before := 0#u64, after := 0#u64, bit := true, tag := false })⟩⟩ :=
  (execution true true).firstLookup

end Minerva.Verification.PublishedReceiptCustody.Examples

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Examples.TwoRefusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Examples.TwoRefusals

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Examples.two_refusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Examples.two_refusals

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Examples.retention_fork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Examples.retention_fork

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Examples.no_outcome_decoder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Examples.no_outcome_decoder

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Examples.no_reconstructed_grant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Examples.no_reconstructed_grant

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Examples.lookup_distinguishes_key_and_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Examples.lookup_distinguishes_key_and_store

/-- info: 'Minerva.Verification.PublishedReceiptCustody.Examples.monitored_publication_has_exact_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PublishedReceiptCustody.Examples.monitored_publication_has_exact_payload
