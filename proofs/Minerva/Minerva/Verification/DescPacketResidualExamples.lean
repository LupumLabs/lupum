import Minerva.Verification.DescPacketResidual

/-!
# Actual stop controls

The inhabited fixtures call the generated store interpreter with one selected
owner and two distinct framed owners. Fault replay below observes the stored
write; the fault resource view contains only the frame.
-/

namespace Minerva.Verification.DescPacketResidualExamples

open Aeneas Aeneas.Std Result
open affectio vav_core
open Minerva.Process.Packet
open MinervaExtract.ResultModel
open _root_.Desc _root_.Desc.RunResult _root_.Desc.DependentResult
open Minerva.Verification.DescPacket Minerva.Verification.DescPacketResidual

private def origin : Claim :=
  ⟨{ store := 0#u32, key := 0#usize, lease := 0#u64 }, freshState 0#usize 1#u64⟩

private def firstFrame : Claim :=
  ⟨{ store := 0#u32, key := 1#usize, lease := 0#u64 }, freshState 1#usize 7#u64⟩

private def secondFrame : Claim :=
  ⟨{ store := 0#u32, key := 2#usize, lease := 0#u64 }, freshState 2#usize 9#u64⟩

private def claims : List Claim := [firstFrame, secondFrame]

private def before : desc.Store :=
  { identity := 0#u32, resources := ⟨[origin.state, firstFrame.state, secondFrame.state], by scalar_tac⟩,
    leases := ⟨[0#u64, 0#u64, 0#u64], by scalar_tac⟩, trace := alloc.vec.Vec.new desc.Event }

private theorem fixture_owns : Owns before (origin :: claims) := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · intro i bound
    change i < 3 at bound
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  · decide
  · intro claim member
    simp only [claims, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact view_live (show Wf before from rfl) (show Current before _ from ⟨rfl, rfl⟩) rfl

private theorem fixture_room (operation : owned.Operation) :
    StoreRunRoom before (Source.request operation true).program origin.state := by
  constructor <;> simp [before, origin, freshState, Source.request, Source.primitive] <;> scalar_tac

private theorem fixture_judgment (operation : owned.Operation) :
    RunJudgment (Source.request operation true).program (Source.request operation true).env
      origin claims before
      (desc.Store.run before (Source.request operation true).program origin.handle
        (Source.request operation true).env) :=
  fixture_owns.run_judgment _ _ (admitted_scoped (Source.request operation true).admitted)
    (fixture_room operation)

private def unitRule (request : Request) (initial : desc.State) :
    Rule request initial (fun _ => Unit) := fun _ _ => ()

private theorem interpreted_protocol {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (call : r = ok (.Ok (outcome, renewed), after)) :
    interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after) := by
  have classified : normalize r = ok (.Err (.protocol outcome renewed tag), after) := by
    rw [call]
    exact normalize_stopped outcome renewed after tag
  have projected : State.mapValue Sigma.fst (interpret judgment rule) = normalize r :=
    certify_project P r _
  rw [classified] at projected
  cases hr : interpret judgment rule with
  | fail _ => rw [hr] at projected; cases projected
  | div => rw [hr] at projected; cases projected
  | ok pair =>
    rcases pair with ⟨result, state⟩
    cases result with
    | Ok _ => rw [hr] at projected; cases projected
    | Err _ =>
        rw [hr] at projected
        simp only [State.mapValue, State.chain, State.restore, State.normalize, Dependent.chain] at projected
        have stopEq := core.result.Result.Err.inj (congrArg Prod.fst (Result.ok.inj projected))
        have stateEq := congrArg Prod.snd (Result.ok.inj projected)
        cases stopEq
        cases stateEq
        rfl

private def step (operation : owned.Operation) (bit : Bool) : desc.Step :=
  ⟨Source.kind operation, .Constant bit, false⟩

private def resultOutcome : desc.StepResult → desc.Outcome
  | .Returned packet state =>
      ⟨.Ok, ⟨[packet], by scalar_tac⟩, some state,
        ⟨[.Write state.key packet.value], by scalar_tac⟩⟩
  | .Stopped outcome => outcome

private theorem outcome_ext {a b : desc.Outcome}
    (tag : a.tag = b.tag) (history : a.history.val = b.history.val)
    (resource : a.resource = b.resource) (trace : a.trace.val = b.trace.val) : a = b := by
  cases a; cases b
  simp_all only [Subtype.val_inj]

private theorem single_provenance (operation : owned.Operation) (bit : Bool) (initial : desc.State)
    {outcome : desc.Outcome}
    (path : RunProvenance (Source.primitive operation bit) (Slice.new Bool) initial outcome) :
    ∃ result, PrimitiveTrace (step operation bit) (Slice.new Bool) (initialPacket initial)
      initial result ∧ outcome = resultOutcome result := by
  obtain ⟨index, state, prior, stopped, path, complete⟩ := path
  generalize hh : outcome.history.val = history at path
  generalize ht : outcome.trace.val = trace at path
  cases path with
  | start => simp [Source.primitive] at complete
  | returned previous bound action =>
    simp only [Source.primitive, List.length_singleton, Nat.lt_one_iff] at bound
    cases bound
    cases previous
    exact ⟨_, action, outcome_ext complete.2.1 hh complete.2.2 ht⟩
  | stopped previous bound action =>
    simp only [Source.primitive, List.length_singleton, Nat.lt_one_iff] at bound
    cases bound
    cases previous
    exact ⟨_, action, outcome_ext complete.1 hh complete.2 ht⟩

private theorem classify_refusal {outcome : desc.Outcome}
    (path : RunProvenance (Source.primitive .RefuseAfterAppend true) (Slice.new Bool)
      origin.state outcome) :
    outcome.tag = .Refusal ∧ outcome.trace.val = [.Write 0#usize true, .RefuseDomain] := by
  obtain ⟨result, action, same⟩ := single_provenance .RefuseAfterAppend true origin.state path
  obtain ⟨bit, read, action⟩ := action
  have bitEq : true = bit := by simpa [step, desc.read] using read
  subst bit
  have positive : origin.state.allowance ≠ 0#u64 := by decide
  have epoch : origin.state.epoch ≠ core.num.U64.MAX := by decide
  simp only [positive, epoch, ↓reduceIte] at action
  obtain ⟨_, _, terminal, resultEq, tag, _, _, trace⟩ := action
  simp only [resultEq, resultOutcome] at same
  rw [same]
  exact ⟨tag, trace⟩

private theorem classify_fault {outcome : desc.Outcome}
    (path : RunProvenance (Source.primitive .FaultAfterAppend true) (Slice.new Bool)
      origin.state outcome) :
    outcome.tag = .Fault ∧ outcome.trace.val = [.Write 0#usize true, .Fault] := by
  obtain ⟨result, action, same⟩ := single_provenance .FaultAfterAppend true origin.state path
  obtain ⟨bit, read, action⟩ := action
  have bitEq : true = bit := by simpa [step, desc.read] using read
  subst bit
  have positive : origin.state.allowance ≠ 0#u64 := by decide
  have epoch : origin.state.epoch ≠ core.num.U64.MAX := by decide
  simp only [positive, epoch, ↓reduceIte] at action
  obtain ⟨_, _, terminal, resultEq, tag, _, _, trace⟩ := action
  simp only [resultEq, resultOutcome] at same
  rw [same]
  exact ⟨tag, trace⟩

private theorem fixture_run (operation : owned.Operation) :
    ∃ outcome renewed after stored,
      desc.Store.run before (Source.request operation true).program origin.handle
          (Source.request operation true).env = ok (.Ok (outcome, renewed), after) ∧
        RunPost (Source.request operation true).program (Source.request operation true).env
          origin claims before after outcome renewed ∧
        RunState (Source.request operation true).program (Source.request operation true).env
          origin.state outcome stored ∧ after.resources.val[0]? = some stored := by
  have hwf : Wf before := rfl
  have current : Current before origin.handle := ⟨rfl, rfl⟩
  obtain ⟨outcome, stored, next, trace, _, _, _, _, _, _, call, _, state⟩ :=
    run_live_spec (program := (Source.request operation true).program)
      (env := (Source.request operation true).env) hwf current rfl rfl
      (by simp [origin]; scalar_tac) (admitted_scoped (Source.request operation true).admitted)
      (fixture_room operation)
  have judgment := fixture_judgment operation
  rw [call] at judgment
  exact ⟨outcome, _, _, stored, call, judgment, state, rfl⟩

/-- The actual domain-refusal call renews the selected owner after its write. -/
theorem actual_refusal_after_write :
    ∃ (outcome : desc.Outcome) (renewed : Option desc.Handle) (after : desc.Store),
    ∃ tag : outcome.tag = .Refusal,
      interpret (fixture_judgment .RefuseAfterAppend)
          (unitRule (Source.request .RefuseAfterAppend true) origin.state) =
        ok (.Err (.protocol outcome renewed (Or.inl tag)), after) ∧
      after.trace.val = [.Write 0#usize true, .RefuseDomain] ∧
      ∃ native : Returned outcome renewed, native.claim.state.prefix.val = [true] ∧
        (ResourceCode.tensor packetCode (frameCode claims)).Matches Fin.elim0
          (.tensor (claimPacket native.claim) (frame claims)) ∧
        Represents after (native.claim :: claims)
          (.tensor (claimPacket native.claim) (frame claims)) ∧
        association native.claim = association origin := by
  obtain ⟨outcome, renewed, after, _, call, post, _, _⟩ := fixture_run .RefuseAfterAppend
  obtain ⟨tag, trace⟩ := classify_refusal post.provenance
  have stopped := interpreted_protocol (fixture_judgment .RefuseAfterAppend)
    (unitRule _ _) (Or.inl tag) call
  obtain ⟨native, matched, related⟩ := refusal_context (fixture_judgment .RefuseAfterAppend)
    (unitRule _ _) tag stopped
  refine ⟨outcome, renewed, after, tag, stopped, ?_, native, ?_, matched, related,
    refusal_association (fixture_judgment .RefuseAfterAppend) (unitRule _ _) tag stopped native⟩
  · simpa [before, trace] using post.trace
  · simpa [origin, freshState, trace, writeBits] using
      (refusal_state (fixture_judgment .RefuseAfterAppend) (unitRule _ _) tag stopped native).replay.prefix_eq

/-- The generated fault commits its write, while the typed resource view contains just the frame. -/
theorem actual_fault_after_write :
    ∃ (outcome : desc.Outcome) (renewed : Option desc.Handle) (after : desc.Store),
    ∃ tag : outcome.tag = .Fault,
      interpret (fixture_judgment .FaultAfterAppend)
          (unitRule (Source.request .FaultAfterAppend true) origin.state) =
        ok (.Err (.protocol outcome renewed (Or.inr tag)), after) ∧
      outcome.resource = none ∧ renewed = none ∧
      after.trace.val = [.Write 0#usize true, .Fault] ∧
      (frameCode claims).Matches Fin.elim0 (frame claims) ∧
      Represents after claims (frame claims) ∧ ¬ Nonempty (Returned outcome renewed) ∧
      ∃ stored, after.resources.val[0]? = some stored ∧ stored.prefix.val = [true] := by
  obtain ⟨outcome, renewed, after, stored, call, post, state, slot⟩ := fixture_run .FaultAfterAppend
  obtain ⟨tag, trace⟩ := classify_fault post.provenance
  have stopped := interpreted_protocol (fixture_judgment .FaultAfterAppend)
    (unitRule _ _) (Or.inr tag) call
  have metadata := fault_metadata (fixture_judgment .FaultAfterAppend) (unitRule _ _) tag stopped
  have context := fault_context (fixture_judgment .FaultAfterAppend) (unitRule _ _) tag stopped
  exact ⟨outcome, renewed, after, tag, stopped, metadata.1, metadata.2,
    by simpa [before, trace] using post.trace, context.1, context.2,
    fault_cannot_returned (fixture_judgment .FaultAfterAppend) (unitRule _ _) tag stopped,
    stored, slot, by simpa [origin, freshState, trace, writeBits] using state.replay.prefix_eq⟩

/-- Both framed claims retain their exact handles and immutable states at a real stop. -/
theorem preserved_two_owner_frame {request : Request} {origin first second : Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin [first, second] before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after)) :
    (frameCode [first, second]).Matches Fin.elim0 (frame [first, second]) ∧
      Represents after [first, second] (frame [first, second]) ∧
      desc.Store.view after first.handle = ok (.Ok first.state) ∧
      desc.Store.view after second.handle = ok (.Ok second.state) := by
  have owns := (protocol_post judgment rule tag stopped).frame
  exact ⟨frame_matches _, represents_frame owns, owns.head, owns.tail.head⟩

/-- Equal inventory cannot hide a reversed ordered frame. -/
theorem inventory_does_not_validate_field_order {store : desc.Store} {first second : Claim}
    (owns : Owns store [first, second]) :
    Represents store [first, second] (frame [second, first]) ∧
      ¬ (frameCode [first, second]).Matches Fin.elim0 (frame [second, first]) := by
  refine ⟨⟨owns, ?_⟩, ?_⟩
  · simp only [frame_occurrences, List.map_cons, List.map_nil]
    exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ [])
  · intro matched
    have same : resourceId first.handle = resourceId second.handle := by
      have field := matched.1.1
      exact Data.key.inj field
    have distinct := owns.distinct
    simp [same] at distinct

theorem stale_origin_cannot_reenter {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed tag), after)) :
    desc.Store.view after origin.handle = ok (.Err .Stale) ∧
      ¬ Represents after (origin :: claims) (.tensor (claimPacket origin) (frame claims)) :=
  ⟨protocol_stale judgment rule tag stopped, protocol_old_unusable judgment rule tag stopped _⟩

/-- A current refusal owner remains in the error branch, so it cannot enter the normal binder. -/
theorem refusal_owner_remains_err {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation} {n m : Nat}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {outcome : desc.Outcome}
    {renewed : Option desc.Handle} {after : desc.Store} (tag : outcome.tag = .Refusal)
    (stopped : interpret judgment rule = ok (.Err (.protocol outcome renewed (Or.inl tag)), after))
    (native : Returned outcome renewed) (continuation : Value Key Key (n + 1) (m + 1))
    (env : DataEnvironment Key Key n) (resources : ResourceEnvironment Key Key m) :
    desc.Store.view after native.claim.handle = ok (.Ok native.claim.state) ∧
      attach (interpret judgment rule) = ok (.Err (.protocol outcome renewed (Or.inl tag)), after) ∧
      bindActual continuation env resources (interpret judgment rule) = none := by
  refine ⟨refusal_lease judgment rule tag stopped native, ?_, ?_⟩
  · rw [stopped]
    rfl
  · rw [stopped]
    rfl

/-- Actual generation exhaustion is startup refusal: no transition or renewed metadata is returned. -/
theorem startup_exhaustion_unchanged {store : desc.Store} {claim : Claim} {claims : List Claim}
    (owns : Owns store (claim :: claims)) (exhausted : claim.handle.lease.val = U64.max) :
    desc.Store.run store (Source.request .Append true).program claim.handle
        (Source.request .Append true).env = ok (.Err .Exhausted, store) ∧
      normalize (desc.Store.run store (Source.request .Append true).program claim.handle
        (Source.request .Append true).env) = ok (.Err (.startup .Exhausted), store) ∧
      desc.Store.view store claim.handle = ok (.Ok claim.state) := by
  have call := run_exhausted (program := (Source.request .Append true).program)
    (env := (Source.request .Append true).env) owns.head rfl exhausted
  exact ⟨call, by rw [call]; rfl, owns.head⟩

/-- The startup branch preserves the caller's current owner at the unchanged pre-state. -/
theorem startup_interpretation_unchanged {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (owns : Owns before (origin :: claims))
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {reason : desc.Refusal} {after : desc.Store}
    (stopped : interpret judgment rule = ok (.Err (.startup reason), after)) :
    after = before ∧ desc.Store.view after origin.handle = ok (.Ok origin.state) := by
  have unchanged := startup_unchanged judgment rule stopped
  exact ⟨unchanged, by rw [unchanged]; exact owns.head⟩

theorem all_stops_skip_binding {P : Success → Type} {n m : Nat}
    (continuation : Value Key Key (n + 1) (m + 1))
    (env : DataEnvironment Key Key n) (resources : ResourceEnvironment Key Key m)
    (stop : Stop) (after : desc.Store) (error : Error) :
    bindActual (P := P) continuation env resources (ok (.Err stop, after)) = none ∧
      bindActual (P := P) continuation env resources (fail error) = none ∧
      bindActual (P := P) continuation env resources div = none := ⟨rfl, rfl, rfl⟩

/-- The sequence adapter keeps the accumulated writes and the exact returned refusal state. -/
theorem source_refusal_keeps_all_writes {source : owned.Source} {checked : Source.Checked source}
    {inputs : Source.Inputs checked.program} {before after : desc.Store} {origin : Claim}
    {claims : List Claim} (ready : Source.Ready checked inputs before origin claims)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} (tag : outcome.tag = .Refusal)
    (stopped : SourceDependent.execute ready =
      ok (.Err (.protocol outcome renewed (Or.inl tag)), after)) :
    ∃ native : Returned outcome renewed, ∃ events,
      Represents after (native.claim :: claims) (.tensor (claimPacket native.claim) (frame claims)) ∧
      after.trace.val = before.trace.val ++ events ∧
      native.claim.state.prefix.val = origin.state.prefix.val ++ writeBits events := by
  obtain ⟨native, _, related, _⟩ := source_refusal_context ready tag stopped
  obtain ⟨events, trace, written, _⟩ := source_refusal_trace ready tag stopped native
  exact ⟨native, events, related, trace, written⟩

/-- Faulting sequence observation adds no selected owner to the represented frame. -/
theorem source_fault_keeps_frame_and_trace {source : owned.Source} {checked : Source.Checked source}
    {inputs : Source.Inputs checked.program} {before after : desc.Store} {origin : Claim}
    {claims : List Claim} (ready : Source.Ready checked inputs before origin claims)
    {outcome : desc.Outcome} {renewed : Option desc.Handle} (tag : outcome.tag = .Fault)
    (stopped : SourceDependent.execute ready =
      ok (.Err (.protocol outcome renewed (Or.inr tag)), after)) :
    Represents after claims (frame claims) ∧ outcome.resource = none ∧ renewed = none ∧
      ∃ events, after.trace.val = before.trace.val ++ events ∧
        SequencePath (Source.first checked inputs).program (Source.first checked inputs).env
          origin.state (Source.next checked inputs) outcome events := by
  exact ⟨(source_fault_context ready tag stopped).2, source_fault_trace ready tag stopped⟩

private def stopOperation (fault : Bool) : owned.Operation :=
  if fault then .FaultAfterAppend else .RefuseAfterAppend

private def sourceProgram (fault : Bool) : owned.Program :=
  { arity := 0#u8, first := .Append, argument := .Constant false,
    «then» := stopOperation fault, body := .CursorParity }

private def sourceChecked (fault : Bool) : Source.Checked (Vav.Owned.quote (sourceProgram fault)) :=
  ⟨sourceProgram fault, Vav.Owned.admit_quote _ (by simp [sourceProgram, Vav.Owned.Scoped,
    Vav.Owned.PureScoped, Vav.Owned.BodyScoped])⟩

private def sourceInputs (fault : Bool) : Source.Inputs (sourceChecked fault).program := Fin.elim0

private def sourceOrigin : Claim := { origin with state := freshState 0#usize 2#u64 }

private def sourceBefore : desc.Store :=
  { before with resources := ⟨[sourceOrigin.state, firstFrame.state, secondFrame.state], by scalar_tac⟩ }

private theorem source_owns : Owns sourceBefore (sourceOrigin :: claims) := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · intro i bound
    change i < 3 at bound
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> rfl
  · decide
  · intro claim member
    simp only [claims, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact view_live (show Wf sourceBefore from rfl)
        (show Current sourceBefore _ from ⟨rfl, rfl⟩) rfl

private theorem source_ready (fault : Bool) :
    Source.Ready (sourceChecked fault) (sourceInputs fault) sourceBefore sourceOrigin claims :=
  Source.Ready.ofBounds _ _ source_owns
    (by simp [sourceOrigin, freshState]; scalar_tac)
    (by simp [sourceBefore, before]; scalar_tac)

private theorem live_owned_run {store : desc.Store} {origin : Claim} {claims : List Claim}
    (owns : Owns store (origin :: claims)) (request : Request)
    (room : StoreRunRoom store request.program origin.state)
    (lease : origin.handle.lease.val < U64.max) :
    ∃ outcome renewed after,
      desc.Store.run store request.program origin.handle request.env = ok (.Ok (outcome, renewed), after) ∧
        RunPost request.program request.env origin claims store after outcome renewed ∧
        ∀ native : Returned outcome renewed,
          native.claim.handle.lease.val = origin.handle.lease.val + 1 := by
  obtain ⟨current, slotEq, live⟩ := view_ok owns.invariant.shape owns.head
  have slotRoom : StoreRunRoom store request.program (slot store origin.handle owns.invariant.shape current) := by
    rwa [← slotEq]
  have liveSlot : (slot store origin.handle owns.invariant.shape current).live = true := by
    rw [← slotEq]
    exact live
  obtain ⟨outcome, stored, next, trace, _, _, _, _, generation, _, call, _, _⟩ :=
    run_live_spec owns.invariant.shape current liveSlot request.environment lease
      (admitted_scoped request.admitted) slotRoom
  have judgment := owns.run_judgment request.program request.env (admitted_scoped request.admitted) room
  rw [call] at judgment
  refine ⟨outcome, _, _, call, judgment, ?_⟩
  intro native
  have handleEq : native.claim.handle = { store := store.identity, key := origin.handle.key, lease := next } :=
    Option.some.inj (native.handle.symm.trans (by rw [native.resource]; rfl))
  rw [handleEq]
  exact generation

private theorem classify_append (bit : Bool) (initial : desc.State) {outcome : desc.Outcome}
    (positive : initial.allowance ≠ 0#u64) (epoch : initial.epoch ≠ core.num.U64.MAX)
    (path : RunProvenance (Source.primitive .Append bit) (Slice.new Bool) initial outcome) :
    outcome.tag = .Ok ∧ ∃ terminal, outcome.resource = some terminal ∧
      AppendTransition initial bit terminal ∧ outcome.trace.val = [.Write initial.key bit] := by
  obtain ⟨result, action, same⟩ := single_provenance .Append bit initial path
  obtain ⟨readBit, read, action⟩ := action
  have bitEq : bit = readBit := by simpa [step, desc.read] using read
  subst readBit
  simp only [positive, epoch, ↓reduceIte] at action
  obtain ⟨terminal, transition, resultEq⟩ := action
  simp only [step, Source.kind] at resultEq
  simp only [resultEq, resultOutcome] at same
  rw [same]
  exact ⟨rfl, terminal, rfl, transition, by simp [receipt, transition.1]⟩

private theorem classify_second_stop (fault : Bool) (initial : desc.State) {outcome : desc.Outcome}
    (positive : initial.allowance ≠ 0#u64) (epoch : initial.epoch ≠ core.num.U64.MAX)
    (path : RunProvenance (Source.primitive (stopOperation fault) true) (Slice.new Bool) initial outcome) :
    outcome.tag = (if fault then .Fault else .Refusal) ∧
      outcome.trace.val = [.Write initial.key true, if fault then .Fault else .RefuseDomain] := by
  obtain ⟨result, action, same⟩ := single_provenance (stopOperation fault) true initial path
  obtain ⟨bit, read, action⟩ := action
  have bitEq : true = bit := by simpa [step, desc.read] using read
  subst bit
  simp only [positive, epoch, ↓reduceIte] at action
  cases fault <;> simp only [stopOperation, Bool.false_eq_true, ↓reduceIte, step, Source.kind] at action
  all_goals
    obtain ⟨_, _, terminal, resultEq, tag, _, _, trace⟩ := action
    simp only [resultEq, resultOutcome] at same
    rw [same]
    exact ⟨tag, trace⟩

private theorem restored_protocol {P : Success → Type} (actual : Computation (Sigma P))
    {outcome : desc.Outcome} {renewed : Option desc.Handle} {after : desc.Store}
    (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    (erased : restore (State.mapValue Sigma.fst actual) = ok (.Ok (outcome, renewed), after)) :
    actual = ok (.Err (.protocol outcome renewed tag), after) := by
  cases actual with
  | fail _ => cases erased
  | div => cases erased
  | ok pair =>
    rcases pair with ⟨result, state⟩
    cases result with
    | Ok packet =>
      simp only [State.mapValue, State.chain, State.restore, State.normalize, Dependent.chain,
        restore, Success.raw] at erased
      have outcomeEq : packet.1.outcome = outcome := congrArg Prod.fst (core.result.Result.Ok.inj
        (congrArg Prod.fst (Result.ok.inj erased)))
      have successful := packet.1.tag
      rw [outcomeEq] at successful
      rcases tag with tag | tag <;> cases successful.symm.trans tag
    | Err stop =>
      cases stop with
      | startup _ => cases erased
      | protocol _ _ _ =>
        simp only [State.mapValue, State.chain, State.restore, State.normalize, Dependent.chain,
          restore] at erased
        cases erased
        rfl

/-- Both actual source calls write; the dependent cursor selects the second bit before its stop. -/
theorem actual_two_call_stop (fault : Bool) :
    ∃ (outcome : desc.Outcome) (renewed : Option desc.Handle) (after : desc.Store),
    ∃ tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault,
      SourceDependent.execute (source_ready fault) = ok (.Err (.protocol outcome renewed tag), after) ∧
      outcome.tag = (if fault then .Fault else .Refusal) ∧
      after.trace.val = [.Write 0#usize false, .Write 0#usize true, if fault then .Fault else .RefuseDomain] ∧
      if fault then
        (frameCode claims).Matches Fin.elim0 (frame claims) ∧ Represents after claims (frame claims) ∧
          outcome.resource = none ∧ renewed = none
      else
        ∃ native : Returned outcome renewed,
          (ResourceCode.tensor packetCode (frameCode claims)).Matches Fin.elim0
            (.tensor (claimPacket native.claim) (frame claims)) ∧
          Represents after (native.claim :: claims) (.tensor (claimPacket native.claim) (frame claims)) ∧
          native.claim.state.prefix.val = [false, true] := by
  let ready := source_ready fault
  obtain ⟨firstOutcome, firstRenewed, middle, firstCall, firstPost, firstGeneration⟩ :=
    live_owned_run ready.owns (Source.first (sourceChecked fault) (sourceInputs fault))
      ready.firstRoom (by simp [sourceOrigin, origin]; scalar_tac)
  obtain ⟨firstTag, terminal, resource, transition, firstTrace⟩ :=
    classify_append false sourceOrigin.state (by decide) (by decide) firstPost.provenance
  let native := firstPost.returned (Or.inl firstTag)
  have terminalEq : native.claim.state = terminal := Option.some.inj (native.resource.symm.trans resource)
  rw [← terminalEq] at transition
  have prefixOne : native.claim.state.prefix.val.length = 1 := by
    simpa [sourceOrigin, freshState] using congrArg List.length transition.2.2.1
  have keyZero : native.claim.state.key = 0#usize := transition.1
  have allowanceOne : native.claim.state.allowance = 1#u64 := by
    apply UScalar.eq_of_val_eq
    have remaining := transition.2.2.2.2
    change native.claim.state.allowance.val + 1 = 2 at remaining
    change native.claim.state.allowance.val = 1
    omega
  have epochOne : native.claim.state.epoch = 1#u64 :=
    UScalar.eq_of_val_eq transition.2.2.2.1
  have nextEq : Source.next (sourceChecked fault) (sourceInputs fault) firstOutcome native.claim.state =
      Source.request (stopOperation fault) true := by
    change Source.request (stopOperation fault) (native.claim.state.prefix.val.length % 2 == 1) = _
    rw [prefixOne]
    rfl
  have secondRoom : StoreRunRoom middle (Source.request (stopOperation fault) true).program native.claim.state := by
    rw [← nextEq]
    exact ready.nextRoom firstOutcome firstRenewed middle native firstCall firstPost firstTag
  obtain ⟨outcome, renewed, after, secondCall, secondPost, _⟩ :=
    live_owned_run (firstPost.returned_owns native).1 (Source.request (stopOperation fault) true)
      secondRoom (by rw [firstGeneration native]; simp [sourceOrigin, origin]; scalar_tac)
  obtain ⟨finalTag, finalTrace⟩ := classify_second_stop fault native.claim.state
    (by rw [allowanceOne]; decide) (by rw [epochOne]; decide) secondPost.provenance
  have stoppedTag : outcome.tag = .Refusal ∨ outcome.tag = .Fault := by
    cases fault with
    | false => exact Or.inl finalTag
    | true => exact Or.inr finalTag
  have raw : Source.run (sourceChecked fault) (sourceInputs fault) sourceBefore sourceOrigin.handle =
      ok (.Ok (outcome, renewed), after) := by
    unfold Source.run
    rw [firstCall, thenRun_success _ _ _ firstTag]
    simp only [runNext, native.resource, native.handle]
    rw [nextEq]
    exact secondCall
  have stopped := restored_protocol (SourceDependent.execute ready) stoppedTag
    ((SourceDependent.execute_erases ready).trans raw)
  have completeTrace : after.trace.val =
      [.Write 0#usize false, .Write 0#usize true, if fault then .Fault else .RefuseDomain] := by
    rw [secondPost.trace, firstPost.trace, firstTrace, finalTrace, keyZero]
    rfl
  refine ⟨outcome, renewed, after, stoppedTag, stopped, finalTag, completeTrace, ?_⟩
  cases fault with
  | false =>
    obtain ⟨returned, matched, related, _⟩ := source_refusal_context ready finalTag stopped
    obtain ⟨events, trace, written, _⟩ := source_refusal_trace ready finalTag stopped returned
    have eventEq : events = [.Write 0#usize false, .Write 0#usize true, .RefuseDomain] := by
      simpa [sourceBefore, before, completeTrace] using trace.symm
    exact ⟨returned, matched, related,
      by simpa [sourceOrigin, freshState, eventEq, writeBits] using written⟩
  | true =>
    have context := source_fault_context ready finalTag stopped
    have metadata := source_fault_trace ready finalTag stopped
    exact ⟨context.1, context.2, metadata.1, metadata.2.1⟩

end Minerva.Verification.DescPacketResidualExamples

/-- info: 'Minerva.Verification.DescPacketResidualExamples.actual_refusal_after_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.actual_refusal_after_write
/-- info: 'Minerva.Verification.DescPacketResidualExamples.actual_fault_after_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.actual_fault_after_write
/-- info: 'Minerva.Verification.DescPacketResidualExamples.preserved_two_owner_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.preserved_two_owner_frame
/-- info: 'Minerva.Verification.DescPacketResidualExamples.inventory_does_not_validate_field_order' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.inventory_does_not_validate_field_order
/-- info: 'Minerva.Verification.DescPacketResidualExamples.stale_origin_cannot_reenter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.stale_origin_cannot_reenter
/-- info: 'Minerva.Verification.DescPacketResidualExamples.refusal_owner_remains_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.refusal_owner_remains_err
/-- info: 'Minerva.Verification.DescPacketResidualExamples.startup_exhaustion_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.startup_exhaustion_unchanged
/-- info: 'Minerva.Verification.DescPacketResidualExamples.startup_interpretation_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.startup_interpretation_unchanged
/-- info: 'Minerva.Verification.DescPacketResidualExamples.all_stops_skip_binding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.all_stops_skip_binding
/-- info: 'Minerva.Verification.DescPacketResidualExamples.source_refusal_keeps_all_writes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.source_refusal_keeps_all_writes
/-- info: 'Minerva.Verification.DescPacketResidualExamples.source_fault_keeps_frame_and_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.source_fault_keeps_frame_and_trace
/-- info: 'Minerva.Verification.DescPacketResidualExamples.actual_two_call_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketResidualExamples.actual_two_call_stop
