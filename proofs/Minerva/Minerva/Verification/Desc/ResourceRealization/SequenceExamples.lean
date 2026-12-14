import Minerva.Verification.Desc.ResourceRealization.Sequence
import Minerva.Verification.Desc.ResourceRealization.Examples

/-! Actual finite schedules, reusing the existing leaf controls. Raw invalid
metadata is tested at admission, outside `Realizes`; no rejected-owned state is
introduced. The selected tail below is a logical selector, not a Rust compiler. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.ResourceRealization.SequenceExamples

open _root_.Desc _root_.Desc.FrameSchedule ResourceRealization.Sequence

private theorem post_of_step {store after : desc.Store} {holding output : Holding}
    {status : Status} {frame : List Claim} {command : Command} {reply : Reply}
    (owned : Realizes store holding status frame) (ready : Admissible store command holding status)
    (call : step command holding store = ok ((reply, output), after)) :
    Realizes after output (nextStatus status reply) frame ∧
      after.trace.val = store.trace.val ++ emitted holding status reply ∧ Saved holding reply ∧
      (StartupRefusal reply → after = store ∧ output = holding) := by
  obtain ⟨r, q, s, executed, endpoint, trace, saved, refused⟩ := step_realizes owned command ready
  rw [call] at executed
  cases Result.ok.inj executed
  exact ⟨endpoint, trace, saved, refused⟩

private theorem one_history {store after : desc.Store} {holding output : Holding}
    {status : Status} {frame : List Claim} {command : Command} {reply : Reply}
    (owned : Realizes store holding status frame) (ready : Admissible store command holding status)
    (call : step command holding store = ok ((reply, output), after)) :
    Along frame [(0, command)] holding status store [(0, reply)]
      [(holding.key, emitted holding status reply)] output after := by
  obtain ⟨endpoint, trace, saved, refused⟩ := post_of_step owned ready call
  exact .cons owned ready call trace saved refused (.nil endpoint)

private theorem ready_one {store : desc.Store} {holding : Holding} {status : Status}
    {command : Command} (ready : Admissible store command holding status) :
    ReadyAlong [(0, command)] holding status store :=
  ⟨ready, fun _ _ _ _ => trivial⟩

private theorem advance_ready (store : desc.Store) (holding : Holding) (status : Status) :
    Admissible store .advance holding status := by
  cases status <;> cases holding <;> trivial

private def faultProgram : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := .FaultAfterAppend, term := .Constant true, tag := false }], by scalar_tac⟩ }

private def foreignHandle : desc.Handle := { (Frame.first 0#u64).handle with store := 8#u32 }

private def domainProgram : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := .RefuseAfterAppend, term := .Constant true, tag := false }], by scalar_tac⟩ }

private theorem domain_returns :
    ∃ outcome endpoint,
      desc.run_admitted domainProgram Frame.noArgs (Frame.first 0#u64).state = ok outcome ∧
      outcome.tag = .Refusal ∧ outcome.resource = some endpoint ∧
      outcome.trace.val = [.Write 0#usize true, .RefuseDomain] := by
  obtain ⟨result, primitive, _, provenance⟩ := primitive_total
    { kind := .RefuseAfterAppend, term := .Constant true, tag := false }
    Frame.noArgs (initialPacket (Frame.first 0#u64).state) (Frame.first 0#u64).state
    (by simp [ScopedTerm]) (by simp [Frame.first, Frame.cell]; scalar_tac)
  obtain ⟨bit, evaluated, events⟩ := provenance
  obtain rfl : bit = true := by simpa [desc.read] using evaluated.symm
  simp only [show (Frame.first 0#u64).state.allowance ≠ 0#u64 by decide,
    show (Frame.first 0#u64).state.epoch ≠ core.num.U64.MAX by decide, ↓reduceIte] at events
  obtain ⟨endpoint, _, outcome, rfl, tag, _, resource, trace⟩ := events
  exact ⟨outcome, endpoint, run_single_stopped domainProgram Frame.noArgs
    (Frame.first 0#u64).state _ outcome rfl primitive, tag, resource, trace⟩

private theorem domain_native :
    ∃ outcome endpoint current after,
      outcome.tag = .Refusal ∧ outcome.resource = some endpoint ∧
      outcome.trace.val = [.Write 0#usize true, .RefuseDomain] ∧
      desc.Store.run (Frame.pairStore 0#u64) domainProgram (Frame.first 0#u64).handle Frame.noArgs =
        ok (.Ok (outcome, some current), after) ∧
      current.lease = 1#u64 ∧ after.trace.val = [.Write 0#usize true, .RefuseDomain] ∧
      Realizes after (.handle current) (.live endpoint) [Frame.second] := by
  have owned : Realizes (Frame.pairStore 0#u64) (.handle (Frame.first 0#u64).handle)
      (.live (Frame.first 0#u64).state) [Frame.second] := Frame.pair_owns _
  have hs : Scoped domainProgram := by simp [Scoped, domainProgram, ScopedTerm]
  have room : StoreRunRoom (Frame.pairStore 0#u64) domainProgram (Frame.first 0#u64).state := by
    constructor <;> simp [domainProgram, Frame.first, Frame.cell, Frame.pairStore] <;> scalar_tac
  obtain ⟨outcome, stored, next, trace, evaluation, _, _, number, appended, _, _, native⟩ :=
    Frame.accepted (Frame.pair_owns 0#u64) domainProgram Frame.noArgs hs rfl
      (by simp [Frame.first]; scalar_tac) room
  obtain ⟨outcome', endpoint, evaluated, tag, resource, events⟩ := domain_returns
  rw [evaluation] at evaluated
  cases evaluated
  simp only [resource, Option.map_some] at native
  have post := run_realizes owned domainProgram Frame.noArgs hs room native
  refine ⟨outcome, endpoint, _, _, tag, resource, events, native,
    UScalar.eq_of_val_eq (by simpa [Frame.first] using number), ?_, ?_⟩
  · simpa [Frame.pairStore, events] using appended
  · simpa [Holding.ofRun, nextStatus, resource] using post.1

/-- At the last generation both selectors refuse; the returned live suspension
can be attempted again but neither attempt makes progress or emits close. -/
theorem exhausted_retry_control :
    let maximum := 18446744073709551615#u64
    let once := suspendedWrite maximum
    let held := Holding.suspended once
    exec [(0, .force), (0, .discard)] (fun _ : Fin 1 => held) (Frame.pairStore maximum) =
      ok (([(0, .force (.Err (.Exhausted, once))), (0, .discard (.Err (.Exhausted, once)))],
        [(0#usize, []), (0#usize, [])], fun _ => held), Frame.pairStore maximum) ∧
      Realizes (Frame.pairStore maximum) held (.live (Frame.first maximum).state) [Frame.second] := by
  dsimp only
  let maximum := 18446744073709551615#u64
  let once := suspendedWrite maximum
  have owned : Realizes (Frame.pairStore maximum) (.suspended once)
      (.live (Frame.first maximum).state) [Frame.second] := Frame.pair_owns maximum
  have run : desc.Store.run (Frame.pairStore maximum) once.program once.handle once.env.deref =
      ok (.Err .Exhausted, Frame.pairStore maximum) :=
    run_exhausted owned.head rfl (by simp [once, suspendedWrite, maximum]; scalar_tac)
  have force : step .force (.suspended once) (Frame.pairStore maximum) =
      ok ((.force (.Err (.Exhausted, once)), .suspended once), Frame.pairStore maximum) := by
    simp [step, desc.Once.force, run, Holding.ofForce]
  have closed : desc.Store.close (Frame.pairStore maximum) once.handle =
      ok (.Err .Exhausted, Frame.pairStore maximum) :=
    close_exhausted owned.head (by simp [once, suspendedWrite, maximum]; scalar_tac)
  have discard : step .discard (.suspended once) (Frame.pairStore maximum) =
      ok ((.discard (.Err (.Exhausted, once)), .suspended once), Frame.pairStore maximum) := by
    simp [step, desc.Once.discard, closed, Holding.ofDiscard]
  have first := one_history owned (command := .force)
    ⟨Frame.write_scoped true, by
      constructor <;> simp [once, suspendedWrite, Frame.write, Frame.first, Frame.cell, Frame.pairStore]
        <;> scalar_tac⟩ force
  have second := one_history owned (command := .discard)
    (by simp [Admissible, Ready, Frame.pairStore]; scalar_tac) discard
  exact ⟨by simpa [statusAfter, nextStatus, emitted, events, once, suspendedWrite, maximum, Holding.key] using
    (first.append second).exec_eq, owned⟩

/-- A real committed fault is followed by two actual stale retries, with its
terminal certificate, committed write/fault block and disjoint frame retained. -/
theorem fault_retries_control :
    ∃ outcome after,
      outcome.tag = .Fault ∧
      exec [(0, .run faultProgram Frame.noArgs),
        (0, .advance), (0, .close)]
        (fun _ : Fin 1 => .handle (Frame.first 0#u64).handle) (Frame.pairStore 0#u64) =
        ok (([(0, .run (.Ok (outcome, none))), (0, .advance (.Err .Stale)),
          (0, .close (.Err .Stale))],
          [(0#usize, [.Write 0#usize true, .Fault]), (0#usize, []), (0#usize, [])],
          fun _ => .handle (Frame.first 0#u64).handle), after) ∧
      after.resources.val[0]?.map (fun state => state.prefix.val) = some [true] ∧
      Realizes after (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] := by
  obtain ⟨outcome, after, native, fault, trace, storedPrefix, consumed⟩ :=
    ResourceRealization.Examples.committed_fault_control
  let program := faultProgram
  change desc.Store.run (Frame.pairStore 0#u64) program (Frame.first 0#u64).handle Frame.noArgs =
    ok (.Ok (outcome, none), after) at native
  have owned : Realizes (Frame.pairStore 0#u64) (.handle (Frame.first 0#u64).handle)
      (.live (Frame.first 0#u64).state) [Frame.second] := Frame.pair_owns _
  have firstCall : step (.run program Frame.noArgs) (.handle (Frame.first 0#u64).handle)
      (Frame.pairStore 0#u64) = ok ((.run (.Ok (outcome, none)),
        .handle (Frame.first 0#u64).handle), after) := by simp [step, native, Holding.ofRun]
  have admitted : Admissible (Frame.pairStore 0#u64) (.run program Frame.noArgs)
      (.handle (Frame.first 0#u64).handle) (.live (Frame.first 0#u64).state) :=
    ⟨by simp [Scoped, program, faultProgram, ScopedTerm], by
      constructor <;> simp [program, faultProgram, Frame.first, Frame.cell, Frame.pairStore] <;> scalar_tac⟩
  have first := one_history owned admitted firstCall
  have stale := consumed.2.stale
  dsimp only [owner] at stale
  have secondCall : step .advance (.handle (Frame.first 0#u64).handle) after =
      ok ((.advance (.Err .Stale), .handle (Frame.first 0#u64).handle), after) := by
    simp [step, advance_refused stale, Holding.ofAdvance]
  have thirdCall : step .close (.handle (Frame.first 0#u64).handle) after =
      ok ((.close (.Err .Stale), .handle (Frame.first 0#u64).handle), after) := by
    simp [step, close_refused stale]
  have second := one_history consumed (command := .advance) trivial secondCall
  have third := one_history consumed (command := .close) trivial thirdCall
  refine ⟨outcome, after, fault, ?_, storedPrefix, consumed⟩
  have empty : outcome.resource = none := by
    obtain ⟨_, _, checked, post⟩ := owned.run program Frame.noArgs
      (by simp [Scoped, program, faultProgram, ScopedTerm])
      ⟨by simp [program, faultProgram, Frame.first, Frame.cell]; scalar_tac,
       by simp [program, faultProgram, Frame.pairStore]; scalar_tac⟩
    dsimp only [owner] at checked post
    rw [native] at checked
    cases checked
    simpa [OutcomeShape, fault] using post.2.1
  have events : outcome.trace.val = [.Write 0#usize true, .Fault] := by
    have emittedTrace : after.trace.val = outcome.trace.val := by
      simpa [Frame.pairStore, emitted, ResourceRealization.events] using
        (post_of_step owned admitted firstCall).2.1
    exact emittedTrace.symm.trans trace
  have later : Along [Frame.second] [(0, .advance), (0, .close)]
      (.handle (Frame.first 0#u64).handle)
      (statusAfter (.live (Frame.first 0#u64).state) [(0, .run (.Ok (outcome, none)))]) after
      [(0, .advance (.Err .Stale)), (0, .close (.Err .Stale))]
      [(0#usize, []), (0#usize, [])] (.handle (Frame.first 0#u64).handle) after := by
    simpa [statusAfter, nextStatus, empty, emitted, Holding.key, Frame.first] using second.append third
  simpa [statusAfter, nextStatus, empty, emitted, ResourceRealization.events, events, program,
    Holding.key, Frame.first] using (first.append later).exec_eq

/-- Separate raw admission negatives do not assert a rejected-owned state or
manufacture a terminal certificate. The live Boolean control remains inhabited. -/
theorem admission_and_boolean_control :
    (desc.Store.run (Frame.pairStore 0#u64) (Frame.write true) foreignHandle Frame.noArgs =
        ok (.Err .Foreign, Frame.pairStore 0#u64) ∧
      ¬ Realizes (Frame.pairStore 0#u64) (.handle foreignHandle)
        (.live (Frame.first 0#u64).state) [Frame.second]) ∧
    (footprint [Frame.first 0#u64]).Nonempty ∧
      ¬ ∃ observe : Unit → Bool, ∀ bit,
        observe ((fun _ : Bool × Holding => ()) (bit, .handle (Frame.first 0#u64).handle)) = bit := by
  exact ⟨⟨ResourceRealization.Examples.foreign_metadata_control.1,
    ResourceRealization.Examples.foreign_metadata_control.2.1⟩,
    ResourceRealization.Examples.retained_boolean_control⟩

/-- A stale raw suspension after an ordinary successful advance is rejected
unchanged. Its old metadata is not classified as live or terminally consumed. -/
theorem stale_admission_control :
    ∃ current after,
      desc.Store.advance (Frame.pairStore 0#u64) (Frame.first 0#u64).handle =
        ok (.Ok current, after) ∧ current.lease = 1#u64 ∧
      desc.Once.force (suspendedWrite 0#u64) after =
        ok (.Err (.Stale, suspendedWrite 0#u64), after) ∧
      desc.Once.discard (suspendedWrite 0#u64) after =
        ok (.Err (.Stale, suspendedWrite 0#u64), after) ∧
      ¬ Realizes after (.suspended (suspendedWrite 0#u64))
        (.live (Frame.first 0#u64).state) [Frame.second] := by
  obtain ⟨next, number, native⟩ := advance_ok (Frame.pair_owns 0#u64).head
    (by simp [Frame.first, Frame.pairStore]) (by simp [Frame.first]; scalar_tac)
  let after := { Frame.pairStore 0#u64 with leases := (Frame.pairStore 0#u64).leases.set 0#usize next }
  have stale : desc.Store.view after (suspendedWrite 0#u64).handle = ok (.Err .Stale) := by
    apply stale_of_set (store := Frame.pairStore 0#u64) rfl rfl (by simp [suspendedWrite, Frame.pairStore])
    simpa [suspendedWrite, Frame.first] using number
  exact ⟨_, after, native, UScalar.eq_of_val_eq (by simpa [Frame.first] using number),
    force_refused stale, discard_refused stale, refused_not_live stale⟩

/-- Close emits its exact block; retry of the consumed generation is a distinct
invocation returning Stale without another close. -/
theorem close_retry_control :
    ∃ after,
      exec [(0, .close), (0, .advance)]
        (fun _ : Fin 1 => .handle (Frame.first 0#u64).handle) (Frame.pairStore 0#u64) =
        ok (([(0, .close (.Ok ())), (0, .advance (.Err .Stale))],
          [(0#usize, [.Close 0#usize 0#usize]), (0#usize, [])],
          fun _ => .handle (Frame.first 0#u64).handle), after) ∧
      Realizes after (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] := by
  obtain ⟨after, native, trace, consumed, _⟩ := ResourceRealization.Examples.closed_control
  have owned : Realizes (Frame.pairStore 0#u64) (.handle (Frame.first 0#u64).handle)
      (.live (Frame.first 0#u64).state) [Frame.second] := Frame.pair_owns _
  have firstCall : step .close (.handle (Frame.first 0#u64).handle) (Frame.pairStore 0#u64) =
      ok ((.close (.Ok ()), .handle (Frame.first 0#u64).handle), after) := by simp [step, native]
  have first := one_history owned (command := .close)
    (by simp [Admissible, Ready, Frame.pairStore]; scalar_tac) firstCall
  have stale := consumed.2.stale
  dsimp only [owner] at stale
  have secondCall : step .advance (.handle (Frame.first 0#u64).handle) after =
      ok ((.advance (.Err .Stale), .handle (Frame.first 0#u64).handle), after) := by
    simp [step, advance_refused stale, Holding.ofAdvance]
  have second := one_history consumed (command := .advance) trivial secondCall
  have zero : alloc.vec.Vec.len (Frame.cell 0#usize).prefix = 0#usize := UScalar.eq_of_val_eq rfl
  exact ⟨after, by simpa [statusAfter, nextStatus, emitted, events, Holding.key,
    owner, Frame.first, zero] using (first.append second).exec_eq, consumed⟩

/-- Actual other-key execution preserves the fault's certificate and its frame
with the other operation's actual renewed/refused owner. -/
theorem other_key_control :
    ∃ before renewed after,
      Realizes before (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] ∧
      step .advance (.handle Frame.second.handle) before =
        ok ((.advance (.Ok renewed), .handle renewed), after) ∧
      renewed.lease = 1#u64 ∧
      after.trace = before.trace ∧
      Realizes after (.handle (Frame.first 0#u64).handle) .consumed
        [{ handle := renewed, state := Frame.second.state }] := by
  obtain ⟨_, before, _, _, _, _, consumed⟩ := ResourceRealization.Examples.committed_fault_control
  obtain ⟨next, number, _, native⟩ := Frame.advanced consumed.1
    (by simp [Frame.second]; scalar_tac)
  let renewed : desc.Handle := { store := before.identity, key := Frame.second.handle.key, lease := next }
  let target :=
    { before with
      resources := before.resources.set Frame.second.handle.key Frame.second.state,
      leases := before.leases.set Frame.second.handle.key next }
  have stepCall : step .advance (.handle Frame.second.handle) before =
      ok ((.advance (.Ok renewed), .handle renewed), target) := by
    simp [step, native, Holding.ofAdvance, renewed, target]
  obtain ⟨result, after, call, trace, preserved⟩ := other_advance_realizes consumed (by decide)
  rw [stepCall] at call
  cases Result.ok.inj call
  exact ⟨before, _, _, consumed, stepCall,
    UScalar.eq_of_val_eq (by simpa [Frame.second] using number), trace, preserved⟩

/-- The accepted suspension prefix spends the last available generation. Its
later force locally refuses unchanged, while the original handle remains stale.
The complete sequence therefore does not return its original store/owner. -/
theorem spent_prefix_refusal_control :
    ∃ once after,
      desc.Once.suspend (Frame.pairStore 18446744073709551614#u64) (Frame.write true)
        (Frame.first 18446744073709551614#u64).handle noEnv = ok (.Ok once, after) ∧
      once.handle.lease = 18446744073709551615#u64 ∧
      exec [(0, .suspend (Frame.write true) noEnv), (0, .force)]
        (fun _ : Fin 1 => .handle (Frame.first 18446744073709551614#u64).handle)
        (Frame.pairStore 18446744073709551614#u64) =
        ok (([(0, .suspend (.Ok once)), (0, .force (.Err (.Exhausted, once)))],
          [(0#usize, []), (0#usize, [])], fun _ => .suspended once), after) ∧
      desc.Store.view after (Frame.first 18446744073709551614#u64).handle = ok (.Err .Stale) ∧
      Realizes after (.suspended once) (.live (Frame.first 18446744073709551614#u64).state)
        [Frame.second] := by
  let start := 18446744073709551614#u64
  have owned : Realizes (Frame.pairStore start) (.handle (Frame.first start).handle)
      (.live (Frame.first start).state) [Frame.second] := Frame.pair_owns _
  obtain ⟨next, number, native⟩ := suspend_ok (program := Frame.write true) (env := noEnv)
    owned.invariant.shape (view_ok owned.invariant.shape owned.head).1 rfl
    (by simp [owner, Frame.first, start]; scalar_tac) rfl
  dsimp only [owner] at number
  let once := suspendedWrite next
  let after := { Frame.pairStore start with leases := (Frame.pairStore start).leases.set 0#usize next }
  change desc.Once.suspend (Frame.pairStore start) (Frame.write true) (Frame.first start).handle noEnv =
    ok (.Ok once, after) at native
  have last : next = 18446744073709551615#u64 := UScalar.eq_of_val_eq (by
    simpa [Frame.first, start] using number)
  have firstCall : step (.suspend (Frame.write true) noEnv) (.handle (Frame.first start).handle)
      (Frame.pairStore start) = ok ((.suspend (.Ok once), .suspended once), after) := by
    simp [step, native, Holding.ofSuspend]
  have first := one_history owned (command := .suspend (Frame.write true) noEnv) trivial firstCall
  have suspended : Realizes after (.suspended once) (.live (Frame.first start).state) [Frame.second] :=
    (post_of_step owned (command := .suspend (Frame.write true) noEnv) trivial firstCall).1
  have refused : desc.Store.run after once.program once.handle once.env.deref =
      ok (.Err .Exhausted, after) := run_exhausted suspended.head rfl
    (by simp [once, suspendedWrite, last]; scalar_tac)
  have secondCall : step .force (.suspended once) after =
      ok ((.force (.Err (.Exhausted, once)), .suspended once), after) := by
    simp [step, desc.Once.force, refused, Holding.ofForce]
  have second := one_history suspended (command := .force)
    ⟨Frame.write_scoped true, by
      constructor <;> simp [once, suspendedWrite, Frame.write, Frame.first, Frame.cell, after, Frame.pairStore]
        <;> scalar_tac⟩ secondCall
  have stale : desc.Store.view after (Frame.first start).handle = ok (.Err .Stale) := by
    apply stale_of_set (store := Frame.pairStore start) rfl rfl (by simp [Frame.first, Frame.pairStore])
    simpa [Frame.first] using number
  exact ⟨once, after, native, by simpa [once, suspendedWrite] using last,
    by simpa [statusAfter, nextStatus, emitted, events, once, suspendedWrite, Holding.key,
      Frame.first] using (first.append second).exec_eq, stale, suspended⟩

/-- A domain refusal is an accepted run with committed events and a renewed
owner. The next actual command uses that returned handle, not the old input. -/
theorem domain_refusal_renewed_control :
    ∃ outcome endpoint current middle result after,
      desc.Store.run (Frame.pairStore 0#u64) domainProgram (Frame.first 0#u64).handle Frame.noArgs =
        ok (.Ok (outcome, some current), middle) ∧
      outcome.tag = .Refusal ∧ outcome.resource = some endpoint ∧ current.lease = 1#u64 ∧
      step .advance (.handle current) middle =
        ok ((.advance result, Holding.ofAdvance current result), after) ∧
      exec [(0, .run domainProgram Frame.noArgs), (0, .advance)]
        (fun _ : Fin 1 => .handle (Frame.first 0#u64).handle) (Frame.pairStore 0#u64) =
        ok (([(0, .run (.Ok (outcome, some current))), (0, .advance result)],
          [(0#usize, [.Write 0#usize true, .RefuseDomain]), (current.key, [])],
          fun _ => Holding.ofAdvance current result), after) ∧
      Realizes after (Holding.ofAdvance current result) (.live endpoint) [Frame.second] ∧
      after.trace.val = [.Write 0#usize true, .RefuseDomain] := by
  obtain ⟨outcome, endpoint, current, middle, tag, resource, events, native, number, trace, live⟩ := domain_native
  have owned : Realizes (Frame.pairStore 0#u64) (.handle (Frame.first 0#u64).handle)
      (.live (Frame.first 0#u64).state) [Frame.second] := Frame.pair_owns _
  have admitted : Admissible (Frame.pairStore 0#u64) (.run domainProgram Frame.noArgs)
      (.handle (Frame.first 0#u64).handle) (.live (Frame.first 0#u64).state) := by
    constructor
    · simp [Scoped, domainProgram, ScopedTerm]
    · constructor <;> simp [domainProgram, Frame.first, Frame.cell, Frame.pairStore] <;> scalar_tac
  have firstCall : step (.run domainProgram Frame.noArgs) (.handle (Frame.first 0#u64).handle)
      (Frame.pairStore 0#u64) = ok ((.run (.Ok (outcome, some current)), .handle current), middle) := by
    simp [step, native, Holding.ofRun]
  have first := one_history owned admitted firstCall
  obtain ⟨result, after, advanced, _⟩ := live.advance
  dsimp only [owner] at advanced
  have secondCall : step .advance (.handle current) middle =
      ok ((.advance result, Holding.ofAdvance current result), after) := by simp [step, advanced]
  have post := advance_realizes live advanced
  have second := one_history live (advance_ready _ _ _) secondCall
  have midStatus : statusAfter (.live (Frame.first 0#u64).state)
      [(0, .run (.Ok (outcome, some current)))] = .live endpoint := by
    simp [statusAfter, nextStatus, resource]
  rw [← midStatus] at second
  exact ⟨outcome, endpoint, current, middle, result, after, native, tag, resource, number,
    secondCall, by simpa [statusAfter, nextStatus, resource, emitted, ResourceRealization.events,
      events, Holding.key, Frame.first] using (first.append second).exec_eq,
    post.1, by simpa [post.2] using trace⟩

private def isDomainReturn : Reply → Bool
  | .run (.Ok (outcome, some _)) =>
      match outcome.tag with
      | .Refusal => true
      | _ => false
  | _ => false

private def selectDomain (replies : List (Fin 1 × Reply)) (_ : List Block) (_ : Holding)
    (_ : Status) (_ : desc.Store) : Schedule 1 :=
  if replies.any (fun entry => isDomainReturn entry.2) then [(0, .advance)] else []

private theorem selected_ready (replies : List (Fin 1 × Reply)) (log : List Block)
    (holding : Holding) (status : Status) (store : desc.Store) :
    ReadyAlong (selectDomain replies log holding status store) holding status store := by
  unfold selectDomain
  split
  · exact ready_one (advance_ready _ _ _)
  · trivial

/-- The selector inspects the actual domain-refusal reply. The second exec is
from its actual renewed holding/store, and the combined log retains both blocks. -/
theorem selected_domain_tail_control :
    ∃ outcome endpoint current middle r₂ l₂ final after,
      outcome.tag = .Refusal ∧ outcome.resource = some endpoint ∧
      exec [(0, .run domainProgram Frame.noArgs)]
        (fun _ : Fin 1 => .handle (Frame.first 0#u64).handle) (Frame.pairStore 0#u64) =
        ok (([(0, .run (.Ok (outcome, some current)))], [(0#usize, outcome.trace.val)],
          fun _ => .handle current), middle) ∧
      selectDomain [(0, .run (.Ok (outcome, some current)))] [(0#usize, outcome.trace.val)]
        (.handle current) (.live endpoint) middle = [(0, .advance)] ∧
      exec [(0, .advance)] (fun _ => .handle current) middle = ok ((r₂, l₂, fun _ => final), after) ∧
      exec [(0, .run domainProgram Frame.noArgs), (0, .advance)]
        (fun _ : Fin 1 => .handle (Frame.first 0#u64).handle) (Frame.pairStore 0#u64) =
        ok (([(0, .run (.Ok (outcome, some current)))] ++ r₂,
          [(0#usize, outcome.trace.val)] ++ l₂, fun _ => final), after) ∧
      Realizes after final (statusAfter (.live endpoint) r₂) [Frame.second] ∧
      after.trace.val = [.Write 0#usize true, .RefuseDomain] ++ flatten l₂ := by
  obtain ⟨outcome, endpoint, current, middle, tag, resource, events, native, _, _, _⟩ := domain_native
  have owned : Realizes (Frame.pairStore 0#u64) (.handle (Frame.first 0#u64).handle)
      (.live (Frame.first 0#u64).state) [Frame.second] := Frame.pair_owns _
  have admitted : Admissible (Frame.pairStore 0#u64) (.run domainProgram Frame.noArgs)
      (.handle (Frame.first 0#u64).handle) (.live (Frame.first 0#u64).state) := by
    constructor
    · simp [Scoped, domainProgram, ScopedTerm]
    · constructor <;> simp [domainProgram, Frame.first, Frame.cell, Frame.pairStore] <;> scalar_tac
  have call : step (.run domainProgram Frame.noArgs) (.handle (Frame.first 0#u64).handle)
      (Frame.pairStore 0#u64) = ok ((.run (.Ok (outcome, some current)), .handle current), middle) := by
    simp [step, native, Holding.ofRun]
  have known := (one_history owned admitted call).exec_eq
  obtain ⟨r₁, l₁, q₁, s₁, r₂, l₂, final, after, first, second, combined, _, realized, trace⟩ :=
    exec_selected_tail [(0, .run domainProgram Frame.noArgs)] selectDomain owned (ready_one admitted)
      (fun _ _ _ _ _ => selected_ready _ _ _ _ _)
  have same := first.symm.trans known
  simp only [Result.ok.injEq, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, eqHolding⟩, rfl⟩ := same
  have eqFinal : q₁ = .handle current := congrFun eqHolding 0
  subst q₁
  refine ⟨outcome, endpoint, current, s₁, r₂, l₂, final, after, tag, resource,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [emitted, ResourceRealization.events, Holding.key, Frame.first] using known
  · simp [selectDomain, isDomainReturn, tag]
  · simpa [selectDomain, isDomainReturn, tag] using second
  · simpa [selectDomain, isDomainReturn, tag, emitted, ResourceRealization.events,
      Holding.key, Frame.first] using combined
  · simpa [statusAfter_append, statusAfter, nextStatus, resource] using realized
  · simpa [Frame.pairStore, flatten, emitted, ResourceRealization.events, events] using trace

end Minerva.Verification.Desc.ResourceRealization.SequenceExamples

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.exhausted_retry_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.exhausted_retry_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.fault_retries_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.fault_retries_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.admission_and_boolean_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.admission_and_boolean_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.stale_admission_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.stale_admission_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.close_retry_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.close_retry_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.other_key_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.other_key_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.spent_prefix_refusal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.spent_prefix_refusal_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.domain_refusal_renewed_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.domain_refusal_renewed_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.SequenceExamples.selected_domain_tail_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.SequenceExamples.selected_domain_tail_control
