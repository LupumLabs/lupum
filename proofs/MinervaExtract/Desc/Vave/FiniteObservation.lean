import Desc.Vave.Execution

open Aeneas Aeneas.Std Result affectio vav_core

namespace Desc.Vave.FiniteObservation

open Source

inductive Budget where
  | none | one | two
  deriving DecidableEq

inductive Observation where
  | firstExhausted
  | tailExhausted (x : Bool)
  | tailReturned (x y : Bool)
  | tailRefused (x y : Bool)
  | tailFaulted (x y : Bool)
  deriving DecidableEq

def observe (budget : Budget) (tail : owned.Operation) (x y : Bool) : Observation :=
  match budget with
  | .none => .firstExhausted
  | .one => .tailExhausted x
  | .two => match tail with
    | .Append => .tailReturned x y
    | .RefuseAfterAppend => .tailRefused x y
    | .FaultAfterAppend => .tailFaulted x y

def written : Observation → List Bool
  | .firstExhausted => []
  | .tailExhausted x => [x]
  | .tailReturned x y | .tailRefused x y | .tailFaulted x y => [x, y]

/-- The partial projection checks the stop stage and the complete store trace. -/
def project (execution : vave.Execution) (store : desc.Store) : Option Observation :=
  match execution, store.trace.val with
  | .Refused .First _, [.RefuseAllowance] => some .firstExhausted
  | .Refused .Then _, [.Write _ x, .RefuseAllowance] => some (.tailExhausted x)
  | .Returned _, [.Write _ x, .Write _ y] => some (.tailReturned x y)
  | .Refused .Then _, [.Write _ x, .Write _ y, .RefuseDomain] => some (.tailRefused x y)
  | .Faulted .Then _, [.Write _ x, .Write _ y, .Fault] => some (.tailFaulted x y)
  | _, _ => none

def allowance : Budget → Std.U64
  | .none => 0#u64
  | .one => 1#u64
  | .two => 2#u64

def program (tail : owned.Operation) : owned.Program :=
  { arity := 2#u8, first := .Append, argument := .Parameter 0#u8,
    «then» := tail, body := .Pure (.Parameter 1#u8) }

def source (tail : owned.Operation) : owned.Source := Vav.Owned.quote (program tail)

private def checked (tail : owned.Operation) : Checked (source tail) :=
  ⟨program tail, Vav.Owned.admit_quote _ (by simp [program, Vav.Owned.Scoped,
    Vav.Owned.PureScoped, Vav.Owned.BodyScoped])⟩

def arguments (x y : Bool) : Slice Bool := ⟨[x, y], by scalar_tac⟩

private def step (operation : owned.Operation) (bit : Bool) : desc.Step :=
  ⟨kind operation, .Constant bit, false⟩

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

private theorem single_provenance (operation : owned.Operation) (bit : Bool)
    (before : desc.State) {outcome : desc.Outcome}
    (path : RunProvenance (primitive operation bit) (Slice.new Bool) before outcome) :
    ∃ result, PrimitiveTrace (step operation bit) (Slice.new Bool) (initialPacket before) before result ∧
      outcome = resultOutcome result := by
  obtain ⟨index, state, prior, stopped, path, complete⟩ := path
  generalize hh : outcome.history.val = history at path
  generalize ht : outcome.trace.val = trace at path
  cases path with
  | start => simp [primitive] at complete
  | returned previous bound action =>
    simp only [primitive, List.length_singleton, Nat.lt_one_iff] at bound
    cases bound
    cases previous
    refine ⟨_, action, ?_⟩
    exact outcome_ext complete.2.1 hh complete.2.2 ht
  | stopped previous bound action =>
    simp only [primitive, List.length_singleton, Nat.lt_one_iff] at bound
    cases bound
    cases previous
    refine ⟨_, action, ?_⟩
    exact outcome_ext complete.1 hh complete.2 ht

private def exhaustedOutcome (bit : Bool) (state : desc.State) : desc.Outcome :=
  ⟨.Refusal, ⟨[receipt (step .Append bit) bit state state], by scalar_tac⟩,
    some state, ⟨[.RefuseAllowance], by scalar_tac⟩⟩

private def advancedOutcome (operation : owned.Operation) (bit : Bool)
    (before after : desc.State) : desc.Outcome :=
  match operation with
  | .Append => resultOutcome (.Returned (receipt (step operation bit) bit before after) after)
  | .RefuseAfterAppend =>
    ⟨.Refusal, ⟨[receipt (step operation bit) bit before after], by scalar_tac⟩,
      some after, ⟨[.Write before.key bit, .RefuseDomain], by scalar_tac⟩⟩
  | .FaultAfterAppend =>
    ⟨.Fault, alloc.vec.Vec.new _, none, ⟨[.Write before.key bit, .Fault], by scalar_tac⟩⟩

private theorem transition_unique {before left right : desc.State} {bit : Bool}
    (hl : AppendTransition before bit left) (hr : AppendTransition before bit right) : left = right :=
  (hl.replay (events := [.Write before.key bit]) rfl).unique (hr.replay rfl)

private theorem exhausted_evaluation (operation : owned.Operation) (bit : Bool) (state : desc.State)
    (zero : state.allowance = 0#u64)
    (room : state.prefix.val.length + 1 ≤ Usize.max) :
    desc.run_admitted (primitive operation bit) (Slice.new Bool) state =
      ok (exhaustedOutcome bit state) := by
  obtain ⟨outcome, call, _, _, _, _, path⟩ := run_admitted_bounded
    (primitive operation bit) (Slice.new Bool) state
    (by simp [primitive, ScopedTerm]) ⟨room, by simp [primitive]; scalar_tac⟩
  obtain ⟨result, action, same⟩ := single_provenance operation bit state path
  obtain ⟨readBit, read, action⟩ := action
  have bitEq : bit = readBit := by simpa [step, desc.read] using read
  subst readBit
  simp only [zero, ↓reduceIte] at action
  obtain ⟨terminal, rfl, tag, history, resource, trace⟩ := action
  rw [same] at call
  have terminalEq : terminal = exhaustedOutcome bit state :=
    outcome_ext tag (by simpa [exhaustedOutcome, receipt, step] using history) resource trace
  simpa [resultOutcome, terminalEq] using call

private theorem advanced_evaluation (operation : owned.Operation) (bit : Bool)
    (before after : desc.State) (transition : AppendTransition before bit after)
    (positive : before.allowance ≠ 0#u64) (epoch : before.epoch ≠ core.num.U64.MAX)
    (room : before.prefix.val.length + 1 ≤ Usize.max) :
    desc.run_admitted (primitive operation bit) (Slice.new Bool) before =
      ok (advancedOutcome operation bit before after) := by
  obtain ⟨outcome, call, _, _, _, _, path⟩ := run_admitted_bounded
    (primitive operation bit) (Slice.new Bool) before
    (by simp [primitive, ScopedTerm]) ⟨room, by simp [primitive]; scalar_tac⟩
  obtain ⟨result, action, same⟩ := single_provenance operation bit before path
  obtain ⟨readBit, read, action⟩ := action
  have bitEq : bit = readBit := by simpa [step, desc.read] using read
  subst readBit
  simp only [positive, epoch, ↓reduceIte] at action
  obtain ⟨actual, actualTransition, action⟩ := action
  have stateEq := transition_unique actualTransition transition
  subst actual
  cases operation with
  | Append =>
    cases action
    simpa [same, advancedOutcome] using call
  | RefuseAfterAppend =>
    obtain ⟨terminal, rfl, tag, history, resource, trace⟩ := action
    have terminalEq : terminal = advancedOutcome .RefuseAfterAppend bit before after :=
      outcome_ext tag history resource trace
    simpa [same, resultOutcome, terminalEq] using call
  | FaultAfterAppend =>
    obtain ⟨terminal, rfl, tag, history, resource, trace⟩ := action
    have terminalEq : terminal = advancedOutcome .FaultAfterAppend bit before after :=
      outcome_ext tag history resource trace
    simpa [same, resultOutcome, terminalEq] using call

private def stored (identity : Std.U32) (state : desc.State) (lease : Std.U64)
    (trace : alloc.vec.Vec desc.Event) : desc.Store :=
  ⟨identity, ⟨[state], by scalar_tac⟩, ⟨[lease], by scalar_tac⟩, trace⟩

private def owner (identity : Std.U32) (lease : Std.U64) : desc.Handle := ⟨identity, 0#usize, lease⟩

private theorem run_stored (identity : Std.U32) (operation : owned.Operation) (bit : Bool)
    (before after : desc.State) (lease nextLease : Std.U64)
    (priorTrace finalTrace : alloc.vec.Vec desc.Event) (outcome : desc.Outcome)
    (live : before.live = true) (generation : nextLease.val = lease.val + 1)
    (evaluated : desc.run_admitted (primitive operation bit) (Slice.new Bool) before = ok outcome)
    (trace : finalTrace.val = priorTrace.val ++ outcome.trace.val)
    (resource : outcome.resource = some after ∨
      (outcome.resource = none ∧ FaultReplay before after outcome.trace.val)) :
    desc.Store.run (stored identity before lease priorTrace) (primitive operation bit)
      (owner identity lease) (Slice.new Bool) =
      ok (.Ok (outcome, if outcome.resource.isSome then some (owner identity nextLease) else none),
        stored identity after nextLease finalTrace) := by
  have hwf : Wf (stored identity before lease priorTrace) := rfl
  have hc : Current (stored identity before lease priorTrace) (owner identity lease) := ⟨rfl, rfl⟩
  obtain ⟨actualLease, hl, actualTrace, ht, retained, faulted⟩ := run_ok hwf hc live
    (program := primitive operation bit) (env := Slice.new Bool) rfl
    (by simp only [owner]; scalar_tac) evaluated
    (by have := finalTrace.property; rw [trace, List.length_append] at this; exact this)
  have leaseEq : actualLease = nextLease := UScalar.eq_of_val_eq (hl.trans generation.symm)
  have traceEq : actualTrace = finalTrace := Subtype.ext (ht.trans trace.symm)
  subst actualLease; subst actualTrace
  rcases resource with retainedState | ⟨absent, replay⟩
  · simpa [stored, owner, retainedState, alloc.vec.Vec.set, Slice.set] using retained after retainedState
  · obtain ⟨actual, call, actualReplay⟩ := private_fault_total outcome before
      (by have := after.prefix.property; rw [replay.prefix_eq, List.length_append] at this; exact this)
    have actualEq := actualReplay.unique replay
    subst actual
    simpa [stored, owner, absent, alloc.vec.Vec.set, Slice.set] using faulted absent after call

private def endpoint (identity : Std.U32) (lease : Std.U64) (state : desc.State)
    (outcome : desc.Outcome) : vave.Endpoint :=
  ⟨owner identity lease, state, ⟨outcome.history, outcome.trace⟩⟩

private def advancedInvocation (identity : Std.U32) (lease : Std.U64)
    (operation : owned.Operation) (bit : Bool) (before after : desc.State) : vave.Invocation :=
  let outcome := advancedOutcome operation bit before after
  match operation with
  | .Append => .Returned (endpoint identity lease after outcome)
  | .RefuseAfterAppend => .Refused (endpoint identity lease after outcome)
  | .FaultAfterAppend => .Faulted ⟨outcome.history, outcome.trace⟩

private theorem exhausted_call (identity : Std.U32) (operation : owned.Operation) (bit : Bool)
    (state : desc.State) (lease nextLease : Std.U64)
    (priorTrace finalTrace : alloc.vec.Vec desc.Event)
    (live : state.live = true) (generation : nextLease.val = lease.val + 1)
    (zero : state.allowance = 0#u64) (room : state.prefix.val.length + 1 ≤ Usize.max)
    (trace : finalTrace.val = priorTrace.val ++ [.RefuseAllowance]) :
    vave.invoke (stored identity state lease priorTrace) (primitive operation bit) (owner identity lease) =
      ok (.Ok (.Refused (endpoint identity nextLease state (exhaustedOutcome bit state))),
        stored identity state nextLease finalTrace) := by
  exact invoke_refused _ (run_stored identity operation bit state state lease nextLease
    priorTrace finalTrace (exhaustedOutcome bit state) live generation
    (exhausted_evaluation operation bit state zero room) trace (.inl rfl))

private theorem advanced_call (identity : Std.U32) (operation : owned.Operation) (bit : Bool)
    (before after : desc.State) (lease nextLease : Std.U64)
    (priorTrace finalTrace : alloc.vec.Vec desc.Event)
    (live : before.live = true) (generation : nextLease.val = lease.val + 1)
    (transition : AppendTransition before bit after)
    (positive : before.allowance ≠ 0#u64) (epoch : before.epoch ≠ core.num.U64.MAX)
    (room : before.prefix.val.length + 1 ≤ Usize.max)
    (trace : finalTrace.val = priorTrace.val ++ (advancedOutcome operation bit before after).trace.val) :
    vave.invoke (stored identity before lease priorTrace) (primitive operation bit) (owner identity lease) =
      ok (.Ok (advancedInvocation identity nextLease operation bit before after),
        stored identity after nextLease finalTrace) := by
  have evaluated := advanced_evaluation operation bit before after transition positive epoch room
  cases operation with
  | Append =>
    exact invoke_returned _ (run_stored identity .Append bit before after lease nextLease
      priorTrace finalTrace _ live generation evaluated trace (.inl rfl))
  | RefuseAfterAppend =>
    exact invoke_refused _ (run_stored identity .RefuseAfterAppend bit before after lease nextLease
      priorTrace finalTrace _ live generation evaluated trace (.inl rfl))
  | FaultAfterAppend =>
    exact invoke_faulted _ (run_stored identity .FaultAfterAppend bit before after lease nextLease
      priorTrace finalTrace _ live generation evaluated trace
      (.inr ⟨rfl, transition.replay rfl⟩))

private def prepared (tail : owned.Operation) (x y : Bool) : vave.Prepared :=
  ⟨primitive .Append x, .Pure (primitive tail y)⟩

private theorem prepares (tail : owned.Operation) (x y : Bool) :
    vave.Prepared.new (program tail) (arguments x y) = ok (.Ok (prepared tail x y)) := by
  exact prepare_eq (checked tail) (arguments x y) rfl

private def emptyStore (identity : Std.U32) : desc.Store :=
  ⟨identity, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

private def initial (budget : Budget) : desc.State := freshState 0#usize (allowance budget)

private def once (remaining : Std.U64) (x : Bool) : desc.State :=
  ⟨0#usize, 1#u64, ⟨[x], by scalar_tac⟩, remaining, true⟩

private def twice (x y : Bool) : desc.State :=
  ⟨0#usize, 2#u64, ⟨[x, y], by scalar_tac⟩, 0#u64, true⟩

private def firstTrace (x : Bool) : alloc.vec.Vec desc.Event :=
  ⟨[.Write 0#usize x], by scalar_tac⟩

private def secondTrace (tail : owned.Operation) (x y : Bool) : alloc.vec.Vec desc.Event :=
  match tail with
  | .Append => ⟨[.Write 0#usize x, .Write 0#usize y], by scalar_tac⟩
  | .RefuseAfterAppend => ⟨[.Write 0#usize x, .Write 0#usize y, .RefuseDomain], by scalar_tac⟩
  | .FaultAfterAppend => ⟨[.Write 0#usize x, .Write 0#usize y, .Fault], by scalar_tac⟩

private theorem finite_run (budget : Budget) (tail : owned.Operation) (x y : Bool) (identity : Std.U32) :
    ∃ execution after,
      vave.Prepared.run (prepared tail x y)
        (stored identity (initial budget) 0#u64 (alloc.vec.Vec.new _)) (owner identity 0#u64) =
        ok (execution, after) ∧
      project execution after = some (observe budget tail x y) ∧
      after.resources.val.map (fun state => state.prefix.val) = [written (observe budget tail x y)] := by
  cases budget with
  | none =>
    have call := exhausted_call identity .Append x (initial .none) 0#u64 1#u64
      (alloc.vec.Vec.new _) ⟨[.RefuseAllowance], by scalar_tac⟩ rfl rfl rfl
      (by simp [initial, freshState]; scalar_tac) rfl
    refine ⟨.Refused .First (endpoint identity 1#u64 (initial .none)
      (exhaustedOutcome x (initial .none))),
      stored identity (initial .none) 1#u64 ⟨[.RefuseAllowance], by scalar_tac⟩, ?_, rfl, rfl⟩
    simp only [vave.Prepared.run, prepared, call, bind_tc_ok, uncurry]
  | one =>
    have firstCall := advanced_call identity .Append x (initial .one) (once 0#u64 x) 0#u64 1#u64
      (alloc.vec.Vec.new _) (firstTrace x) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
      (by decide) (by decide) (by simp [initial, freshState]; scalar_tac) rfl
    have secondCall := exhausted_call identity tail y (once 0#u64 x) 1#u64 2#u64
      (firstTrace x) ⟨[.Write 0#usize x, .RefuseAllowance], by scalar_tac⟩ rfl rfl rfl
      (by simp [once]; scalar_tac) rfl
    refine ⟨.Refused .Then (endpoint identity 2#u64 (once 0#u64 x)
      (exhaustedOutcome y (once 0#u64 x))),
      stored identity (once 0#u64 x) 2#u64 ⟨[.Write 0#usize x, .RefuseAllowance], by scalar_tac⟩,
      ?_, rfl, rfl⟩
    simp only [vave.Prepared.run, prepared, firstCall, advancedInvocation, bind_tc_ok,
      uncurry, vave.Continuation.select, endpoint, secondCall]
  | two =>
    have firstCall := advanced_call identity .Append x (initial .two) (once 1#u64 x) 0#u64 1#u64
      (alloc.vec.Vec.new _) (firstTrace x) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
      (by decide) (by decide) (by simp [initial, freshState]; scalar_tac) rfl
    have secondCall := advanced_call identity tail y (once 1#u64 x) (twice x y) 1#u64 2#u64
      (firstTrace x) (secondTrace tail x y) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
      (by change 1#u64 ≠ 0#u64; decide) (by change 1#u64 ≠ core.num.U64.MAX; decide)
      (by simp [once]; scalar_tac)
      (by cases tail <;> rfl)
    refine ⟨finish (endpoint identity 1#u64 (once 1#u64 x)
      (advancedOutcome .Append x (initial .two) (once 1#u64 x)))
      (.Ok (advancedInvocation identity 2#u64 tail y (once 1#u64 x) (twice x y))),
      stored identity (twice x y) 2#u64 (secondTrace tail x y), ?_, ?_, ?_⟩
    · cases tail <;> simp only [vave.Prepared.run, prepared, firstCall, advancedInvocation,
        bind_tc_ok, uncurry, vave.Continuation.select, endpoint, secondCall, finish]
    · cases tail <;> rfl
    · cases tail <;> rfl

private theorem allocated (budget : Budget) (identity : Std.U32) :
    desc.Store.allocate (emptyStore identity) (allowance budget) =
      ok (owner identity 0#u64, stored identity (initial budget) 0#u64 (alloc.vec.Vec.new _)) := by
  simp [desc.Store.allocate, desc.State.fresh, alloc.vec.Vec.push, emptyStore, stored,
    owner, initial, freshState, alloc.vec.Vec.len, U32.max, U32.numBits]
  constructor <;> rfl

/-- Admission, fresh allocation, preparation, and execution are all generated calls. -/
theorem realizes (budget : Budget) (tail : owned.Operation) (x y : Bool) (identity : Std.U32) :
    ∃ handle before compiled execution after,
      owned.Program.admit (source tail) = ok (.Ok (program tail)) ∧
      desc.Store.allocate
        ⟨identity, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        (allowance budget) = ok (handle, before) ∧
      vave.Prepared.new (program tail) (arguments x y) = ok (.Ok compiled) ∧
      vave.Prepared.run compiled before handle = ok (execution, after) ∧
      project execution after = some (observe budget tail x y) ∧
      after.resources.val.map (fun state => state.prefix.val) = [written (observe budget tail x y)] := by
  obtain ⟨execution, after, run, projection, writes⟩ := finite_run budget tail x y identity
  exact ⟨_, _, _, execution, after, (checked tail).admitted, allocated budget identity,
    prepares tail x y, run, projection, writes⟩

/-- Determinism extends the inhabited fixture's classification to every matching call. -/
theorem classifies (budget : Budget) (tail : owned.Operation) (x y : Bool) (identity : Std.U32)
    {handle : desc.Handle} {before after : desc.Store} {compiled : vave.Prepared}
    {execution : vave.Execution}
    (allocation : desc.Store.allocate
      ⟨identity, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
      (allowance budget) = ok (handle, before))
    (preparation : vave.Prepared.new (program tail) (arguments x y) = ok (.Ok compiled))
    (run : vave.Prepared.run compiled before handle = ok (execution, after)) :
    project execution after = some (observe budget tail x y) ∧
      after.resources.val.map (fun state => state.prefix.val) = [written (observe budget tail x y)] := by
  obtain ⟨h, b, c, e, a, _, alloc, prep, call, projection, writes⟩ := realizes budget tail x y identity
  rw [allocation] at alloc
  cases alloc
  rw [preparation] at prep
  cases prep
  rw [run] at call
  cases call
  exact ⟨projection, writes⟩

theorem off_diagonal_write_order (tail : owned.Operation) :
    observe .two tail false true ≠ observe .two tail true false := by
  cases tail <;> decide

theorem fault_does_not_roll_back (x y : Bool) :
    written (observe .two .FaultAfterAppend x y) ≠ [x] := by
  simp [observe, written]

theorem exhausted_tail_does_not_write (tail : owned.Operation) (x y : Bool) :
    written (observe .one tail x y) ≠ [x, y] := by
  simp [observe, written]

/-- Exchange changes the two pure arguments while retaining operation order. -/
def exchange : Slice owned.Pure := ⟨[.Parameter 1#u8, .Parameter 0#u8], by scalar_tac⟩

private def exchanged (tail : owned.Operation) : owned.Program :=
  Vav.Owned.mapProgram 2#u8 exchange (program tail)

private theorem exchange_valid (tail : owned.Operation) :
    Vav.Owned.Substitution 2#u8 (program tail).arity exchange := by
  refine ⟨by decide, rfl, ?_⟩
  simp [exchange, Vav.Owned.PureScoped]

private theorem exchange_prepares (tail : owned.Operation) (x y : Bool) :
    vave.Prepared.new (exchanged tail) (arguments x y) = ok (.Ok (prepared tail y x)) := by
  exact prepare_eq (pullback (checked tail) (exchange_valid tail)) (arguments x y) rfl

/-- On the diagonal, generated exchange and preparation retain the whole run result. -/
theorem diagonal_execution (tail : owned.Operation) (bit : Bool) :
    ∃ mapped forward reverse,
      owned.Program.reindex (program tail) 2#u8 exchange = ok (.Ok mapped) ∧
      vave.Prepared.new (program tail) (arguments bit bit) = ok (.Ok forward) ∧
      vave.Prepared.new mapped (arguments bit bit) = ok (.Ok reverse) ∧
      ∀ store handle, vave.Prepared.run forward store handle = vave.Prepared.run reverse store handle := by
  exact ⟨exchanged tail, prepared tail bit bit, prepared tail bit bit,
    pullback_generated (checked tail) (exchange_valid tail), prepares tail bit bit,
    exchange_prepares tail bit bit, fun _ _ => rfl⟩

/-- Off the diagonal the same generated exchange realizes the reversed write observation. -/
theorem exchange_realizes (budget : Budget) (tail : owned.Operation) (x y : Bool) (identity : Std.U32) :
    ∃ mapped handle before compiled execution after,
      owned.Program.reindex (program tail) 2#u8 exchange = ok (.Ok mapped) ∧
      owned.Program.admit (Vav.Owned.quote mapped) = ok (.Ok mapped) ∧
      desc.Store.allocate
        ⟨identity, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        (allowance budget) = ok (handle, before) ∧
      vave.Prepared.new mapped (arguments x y) = ok (.Ok compiled) ∧
      vave.Prepared.run compiled before handle = ok (execution, after) ∧
      project execution after = some (observe budget tail y x) ∧
      after.resources.val.map (fun state => state.prefix.val) = [written (observe budget tail y x)] := by
  obtain ⟨execution, after, run, projection, writes⟩ := finite_run budget tail y x identity
  exact ⟨exchanged tail, _, _, _, execution, after,
    pullback_generated (checked tail) (exchange_valid tail),
    (pullback (checked tail) (exchange_valid tail)).admitted, allocated budget identity,
    exchange_prepares tail x y, run, projection, writes⟩

/-- Every matching generated exchange has the reversed observation. -/
theorem exchange_classifies (budget : Budget) (tail : owned.Operation) (x y : Bool) (identity : Std.U32)
    {mapped : owned.Program} {handle : desc.Handle} {before after : desc.Store}
    {compiled : vave.Prepared} {execution : vave.Execution}
    (reindex : owned.Program.reindex (program tail) 2#u8 exchange = ok (.Ok mapped))
    (allocation : desc.Store.allocate
      ⟨identity, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
      (allowance budget) = ok (handle, before))
    (preparation : vave.Prepared.new mapped (arguments x y) = ok (.Ok compiled))
    (run : vave.Prepared.run compiled before handle = ok (execution, after)) :
    project execution after = some (observe budget tail y x) ∧
      after.resources.val.map (fun state => state.prefix.val) = [written (observe budget tail y x)] := by
  obtain ⟨m, h, b, c, e, a, indexed, _, alloc, prep, call, projection, writes⟩ :=
    exchange_realizes budget tail x y identity
  rw [reindex] at indexed
  cases indexed
  rw [allocation] at alloc
  cases alloc
  rw [preparation] at prep
  cases prep
  rw [run] at call
  cases call
  exact ⟨projection, writes⟩

/-- Exhausted runs can agree after projection while their attempted-bit receipts differ. -/
theorem projection_loses_receipts (identity : Std.U32) :
    ∃ handle before leftPlan rightPlan left right after,
      desc.Store.allocate
        ⟨identity, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
        0#u64 = ok (handle, before) ∧
      vave.Prepared.new (program .Append) (arguments false true) = ok (.Ok leftPlan) ∧
      vave.Prepared.new (program .Append) (arguments true false) = ok (.Ok rightPlan) ∧
      vave.Prepared.run leftPlan before handle = ok (left, after) ∧
      vave.Prepared.run rightPlan before handle = ok (right, after) ∧
      project left after = project right after ∧ left ≠ right := by
  let state := initial .none
  let trace : alloc.vec.Vec desc.Event := ⟨[.RefuseAllowance], by scalar_tac⟩
  let left := vave.Execution.Refused .First (endpoint identity 1#u64 state (exhaustedOutcome false state))
  let right := vave.Execution.Refused .First (endpoint identity 1#u64 state (exhaustedOutcome true state))
  have call (bit : Bool) := exhausted_call identity .Append bit state 0#u64 1#u64
    (alloc.vec.Vec.new _) trace rfl rfl rfl
    (by simp [state, initial, freshState]; scalar_tac) rfl
  dsimp only [state] at call
  refine ⟨_, _, prepared .Append false true, prepared .Append true false, left, right,
    stored identity state 1#u64 trace, allocated .none identity,
    prepares .Append false true, prepares .Append true false, ?_, ?_, rfl, ?_⟩
  · simp only [vave.Prepared.run, prepared, call, bind_tc_ok, uncurry]; rfl
  · simp only [vave.Prepared.run, prepared, call, bind_tc_ok, uncurry]; rfl
  · intro same
    have receiptValues := congrArg (fun execution => match execution with
      | .Refused _ endpoint => endpoint.observation.history.val.map desc.Packet.value
      | _ => []) same
    change [false] = [true] at receiptValues
    cases receiptValues

end Desc.Vave.FiniteObservation

/-- info: 'Desc.Vave.FiniteObservation.Budget' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.Budget

/-- info: 'Desc.Vave.FiniteObservation.Observation' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.Observation

/-- info: 'Desc.Vave.FiniteObservation.observe' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.observe

/-- info: 'Desc.Vave.FiniteObservation.written' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.written

/-- info: 'Desc.Vave.FiniteObservation.project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.project

/-- info: 'Desc.Vave.FiniteObservation.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.allowance

/-- info: 'Desc.Vave.FiniteObservation.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.program

/-- info: 'Desc.Vave.FiniteObservation.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.source

/-- info: 'Desc.Vave.FiniteObservation.arguments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.arguments

/-- info: 'Desc.Vave.FiniteObservation.realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.realizes

/-- info: 'Desc.Vave.FiniteObservation.classifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.classifies

/-- info: 'Desc.Vave.FiniteObservation.off_diagonal_write_order' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.off_diagonal_write_order

/-- info: 'Desc.Vave.FiniteObservation.fault_does_not_roll_back' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.fault_does_not_roll_back

/-- info: 'Desc.Vave.FiniteObservation.exhausted_tail_does_not_write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.exhausted_tail_does_not_write

/-- info: 'Desc.Vave.FiniteObservation.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.exchange

/-- info: 'Desc.Vave.FiniteObservation.diagonal_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.diagonal_execution

/-- info: 'Desc.Vave.FiniteObservation.exchange_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.exchange_realizes

/-- info: 'Desc.Vave.FiniteObservation.projection_loses_receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.projection_loses_receipts

/-- info: 'Desc.Vave.FiniteObservation.exchange_classifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.FiniteObservation.exchange_classifies
