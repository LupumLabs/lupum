import Desc.FrameSchedule

/-!
Authority carried by the existing store-schedule holdings. A holding remains useful
bookkeeping after its generation is spent; only the live case below asserts `Owns`.
Consumption has an actual terminal transition as its origin, not merely a refused view.
-/

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.ResourceRealization

open _root_.Desc _root_.Desc.FrameSchedule

/-- The native handle named by schedule bookkeeping, whether current or spent. -/
def owner : Holding → desc.Handle
  | .handle handle => handle
  | .suspended once => once.handle

/-- Live authority includes its exact endpoint state. -/
inductive Status where
  | live (state : desc.State)
  | consumed

/-- Only successful close/discard and owner-losing fault replies consume authority.
An outer refusal, including an invalid incoming handle, is not a consumption event. -/
def Terminal : Reply → Prop
  | .run (.Ok (outcome, none)) | .force (.Ok (outcome, none)) => outcome.tag = .Fault
  | .close (.Ok _) | .discard (.Ok _) => True
  | _ => False

/-- A consumed holding has a witnessed transition from live authority. Transport
preserves that certificate observationally; it does not assert execution or store lineage. -/
inductive Consumed : desc.Store → Holding → Prop where
  | terminal {before after : desc.Store} {command : Command} {input output : Holding}
      {state : desc.State} {frame : List Claim} {reply : Reply}
      (owned : Owns before ({ handle := owner input, state } :: frame))
      (executed : step command input before = ok ((reply, output), after))
      (terminal : Terminal reply)
      (stale : desc.Store.view after (owner output) = ok (.Err .Stale)) :
      Consumed after output
  | transport {before after : desc.Store} {holding : Holding}
      (consumed : Consumed before holding)
      (same : desc.Store.view after (owner holding) = desc.Store.view before (owner holding)) :
      Consumed after holding

theorem Consumed.stale {store : desc.Store} {holding : Holding}
    (h : Consumed store holding) :
    desc.Store.view store (owner holding) = ok (.Err .Stale) := by
  induction h with
  | terminal _ _ _ stale => exact stale
  | transport _ same ih => exact same.trans ih

/-- The frame retains its ordinary claims; a consumed slot contributes no live claim. -/
def Realizes (store : desc.Store) (holding : Holding) (status : Status) (frame : List Claim) : Prop :=
  match status with
  | .live state => Owns store ({ handle := owner holding, state } :: frame)
  | .consumed => Owns store frame ∧ Consumed store holding

theorem Realizes.frame {store : desc.Store} {holding : Holding} {status : Status}
    {frame : List Claim} (h : Realizes store holding status frame) : Owns store frame := by
  cases status with
  | live _ => exact h.tail
  | consumed => exact h.1

/-- Refused metadata supplies no live claim. This theorem does not classify it as consumed. -/
theorem refused_not_live {store : desc.Store} {holding : Holding} {state : desc.State}
    {frame : List Claim} {refusal : desc.Refusal}
    (refused : desc.Store.view store (owner holding) = ok (.Err refusal)) :
    ¬ Realizes store holding (.live state) frame := by
  intro live
  rw [live.head] at refused
  cases refused

theorem consumed_not_live {store : desc.Store} {holding : Holding} {state : desc.State}
    {frame : List Claim} (h : Realizes store holding .consumed frame) :
    ¬ Realizes store holding (.live state) frame := by
  exact refused_not_live h.2.stale

/-- A startup refusal preserves the incoming status. A domain refusal inside an
accepted run instead uses its returned endpoint and renewed handle. -/
def nextStatus (status : Status) : Reply → Status
  | .run (.Ok (outcome, _)) | .force (.Ok (outcome, _)) =>
      match outcome.resource with
      | some state => .live state
      | none => .consumed
  | .close (.Ok _) | .discard (.Ok _) => .consumed
  | _ => status

/-- Exact emitted events; the complete reply remains a separate observation. -/
def events (holding : Holding) (state : desc.State) : Reply → List desc.Event
  | .run (.Ok (outcome, _)) | .force (.Ok (outcome, _)) => outcome.trace.val
  | .close (.Ok _) | .discard (.Ok _) =>
      [.Close (owner holding).key (alloc.vec.Vec.len state.prefix)]
  | _ => []

/-- Native force/discard refusals return the actual saved suspension. -/
def Saved (holding : Holding) : Reply → Prop
  | .force (.Err (_, saved)) | .discard (.Err (_, saved)) => holding = .suspended saved
  | _ => True

/-- An outer refusal occurs before entry. It differs from an outcome tagged `Refusal`. -/
def StartupRefusal : Reply → Prop
  | .run (.Err _) | .close (.Err _) | .advance (.Err _) | .suspend (.Err _)
  | .force (.Err _) | .discard (.Err _) => True
  | _ => False

/-- Resource room is required only for a matching operation on a live holding. -/
def Ready (store : desc.Store) (command : Command) (holding : Holding) (state : desc.State) : Prop :=
  match command, holding with
  | .run program _, .handle _ => Scoped program ∧ StoreRunRoom store program state
  | .force, .suspended once => Scoped once.program ∧ StoreRunRoom store once.program state
  | .close, .handle _ | .discard, .suspended _ => store.trace.val.length < Usize.max
  | _, _ => True

private theorem fault_of_none {outcome : desc.Outcome} (shape : OutcomeShape outcome)
    (none : outcome.resource = none) : outcome.tag = .Fault := by
  cases tag : outcome.tag <;> simp [OutcomeShape, tag, none] at shape ⊢

private theorem step_run {store after : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle : desc.Handle} {result : core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal}
    (h : desc.Store.run store program handle env = ok (result, after)) :
    step (.run program env) (.handle handle) store =
      ok ((.run result, Holding.ofRun handle result), after) := by
  simp [step, h]

/-- Complete run-result correspondence, including startup refusal and owner-losing fault. -/
theorem run_realizes {store after : desc.Store} {handle : desc.Handle} {state : desc.State}
    {frame : List Claim} (owned : Realizes store (.handle handle) (.live state) frame)
    (program : desc.Program) (env : Slice Bool) (hs : Scoped program)
    (room : StoreRunRoom store program state)
    {result : core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal}
    (executed : desc.Store.run store program handle env = ok (result, after)) :
    Realizes after (Holding.ofRun handle result) (nextStatus (.live state) (.run result)) frame ∧
      after.trace.val = store.trace.val ++ events (.handle handle) state (.run result) := by
  obtain ⟨result', after', call, post⟩ := owned.run program env hs room
  dsimp only [owner] at call post
  rw [executed] at call
  cases call
  cases result with
  | Err refusal =>
    subst after
    exact ⟨owned, by simp [events]⟩
  | Ok pair =>
    rcases pair with ⟨outcome, renewed⟩
    rcases post with ⟨owns, shape, trace, stale, _⟩
    refine ⟨?_, trace⟩
    cases resource : outcome.resource with
    | none =>
      cases renewed with
      | some _ => simp [RunOwns, resource] at owns
      | none =>
        simp only [Realizes, nextStatus, resource, Holding.ofRun]
        refine ⟨by simpa [RunOwns, resource] using owns, ?_⟩
        exact .terminal owned (step_run executed) (fault_of_none shape resource) stale
    | some endpoint =>
      cases renewed with
      | none => simp [RunOwns, resource] at owns
      | some current =>
        simp only [RunOwns, resource] at owns
        simpa [Realizes, nextStatus, Holding.ofRun, owner, resource] using owns.1

private theorem force_run {store after : desc.Store} {once : desc.Once}
    {outcome : desc.Outcome} {renewed : Option desc.Handle}
    (executed : desc.Once.force once store = ok (.Ok (outcome, renewed), after)) :
    desc.Store.run store once.program once.handle once.env.deref =
      ok (.Ok (outcome, renewed), after) := by
  cases call : desc.Store.run store once.program once.handle once.env.deref with
  | ok pair =>
    rcases pair with ⟨result, target⟩
    cases result with
    | Err _ => simp [desc.Once.force, call] at executed
    | Ok _ => simpa [desc.Once.force, call] using executed
  | fail _ => simp [desc.Once.force, call] at executed
  | div => simp [desc.Once.force, call] at executed

/-- Force preserves the saved suspension on startup refusal and otherwise realizes
the complete result of the generated run that it actually enters. -/
theorem force_realizes {store after : desc.Store} {once : desc.Once} {state : desc.State}
    {frame : List Claim} (owned : Realizes store (.suspended once) (.live state) frame)
    (hs : Scoped once.program) (room : StoreRunRoom store once.program state)
    {result : core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once)}
    (executed : desc.Once.force once store = ok (result, after)) :
    Realizes after (Holding.ofForce once result) (nextStatus (.live state) (.force result)) frame ∧
      after.trace.val = store.trace.val ++ events (.suspended once) state (.force result) ∧
      Saved (.suspended once) (.force result) := by
  obtain ⟨result', after', call, post⟩ := owned.force hs room
  rw [executed] at call
  cases call
  cases result with
  | Err pair =>
    rcases pair with ⟨refusal, saved⟩
    rcases post with ⟨rfl, rfl⟩
    exact ⟨owned, by simp [events], rfl⟩
  | Ok pair =>
    obtain ⟨outcome, renewed⟩ := pair
    have underlying := run_realizes owned once.program once.env.deref hs room (force_run executed)
    cases renewed <;>
      simpa [Holding.ofRun, Holding.ofForce, nextStatus, events, Saved] using
        And.intro underlying.1 (And.intro underlying.2 trivial)

private theorem step_close {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result Unit desc.Refusal}
    (h : desc.Store.close store handle = ok (result, after)) :
    step .close (.handle handle) store = ok ((.close result, .handle handle), after) := by
  simp [step, h]

/-- A successful close leaves stale bookkeeping and a terminal-consumption witness. -/
theorem close_realizes {store after : desc.Store} {handle : desc.Handle} {state : desc.State}
    {frame : List Claim} (owned : Realizes store (.handle handle) (.live state) frame)
    (room : store.trace.val.length < Usize.max) {result : core.result.Result Unit desc.Refusal}
    (executed : desc.Store.close store handle = ok (result, after)) :
    Realizes after (.handle handle) (nextStatus (.live state) (.close result)) frame ∧
      after.trace.val = store.trace.val ++ events (.handle handle) state (.close result) := by
  obtain ⟨result', after', call, post⟩ := owned.close room
  dsimp only [owner] at call post
  rw [executed] at call
  cases call
  cases result with
  | Err refusal =>
    subst after
    exact ⟨owned, by simp [events]⟩
  | Ok value =>
    rcases post with ⟨frameOwned, trace, stale, _⟩
    exact ⟨⟨frameOwned, .terminal owned (step_close executed) trivial stale⟩, trace⟩

private theorem discard_close {store after : desc.Store} {once : desc.Once}
    (executed : desc.Once.discard once store = ok (.Ok (), after)) :
    desc.Store.close store once.handle = ok (.Ok (), after) := by
  cases call : desc.Store.close store once.handle with
  | ok pair =>
    rcases pair with ⟨result, target⟩
    cases result with
    | Err _ => simp [desc.Once.discard, call] at executed
    | Ok _ => simpa [desc.Once.discard, call] using executed
  | fail _ => simp [desc.Once.discard, call] at executed
  | div => simp [desc.Once.discard, call] at executed

/-- Discard returns the exact saved suspension on refusal and consumes authority on close. -/
theorem discard_realizes {store after : desc.Store} {once : desc.Once} {state : desc.State}
    {frame : List Claim} (owned : Realizes store (.suspended once) (.live state) frame)
    (room : store.trace.val.length < Usize.max)
    {result : core.result.Result Unit (desc.Refusal × desc.Once)}
    (executed : desc.Once.discard once store = ok (result, after)) :
    Realizes after (Holding.ofDiscard once result) (nextStatus (.live state) (.discard result)) frame ∧
      after.trace.val = store.trace.val ++ events (.suspended once) state (.discard result) ∧
      Saved (.suspended once) (.discard result) := by
  obtain ⟨result', after', call, post⟩ := owned.discard room
  rw [executed] at call
  cases call
  cases result with
  | Err pair =>
    rcases pair with ⟨refusal, saved⟩
    rcases post with ⟨rfl, rfl⟩
    exact ⟨owned, by simp [events], rfl⟩
  | Ok value =>
    cases value
    have underlying := close_realizes owned room (discard_close executed)
    exact ⟨underlying.1, underlying.2, trivial⟩

private theorem advance_trace {store after : desc.Store} {handle : desc.Handle}
    {result : core.result.Result desc.Handle desc.Refusal} (hwf : Wf store)
    (executed : desc.Store.advance store handle = ok (result, after)) : after.trace = store.trace := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err refusal => rw [advance_refused hv] at executed; cases executed; rfl
  | Ok state =>
    obtain ⟨current, _, _⟩ := view_ok hwf hv
    by_cases room : handle.lease.val < U64.max
    · obtain ⟨next, _, call⟩ := advance_ok hv current.key room
      rw [call] at executed
      cases executed
      rfl
    · have full : handle.lease.val = U64.max := by
        have bound : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      rw [advance_exhausted hv full] at executed
      cases executed
      rfl

theorem advance_realizes {store after : desc.Store} {handle : desc.Handle} {state : desc.State}
    {frame : List Claim} (owned : Realizes store (.handle handle) (.live state) frame)
    {result : core.result.Result desc.Handle desc.Refusal}
    (executed : desc.Store.advance store handle = ok (result, after)) :
    Realizes after (Holding.ofAdvance handle result) (nextStatus (.live state) (.advance result)) frame ∧
      after.trace = store.trace := by
  have trace := advance_trace owned.invariant.shape executed
  obtain ⟨result', after', call, post⟩ := owned.advance
  dsimp only [owner] at call post
  rw [executed] at call
  cases call
  refine ⟨?_, trace⟩
  cases result with
  | Err refusal => subst after; exact owned
  | Ok renewed => exact post.1

private theorem suspend_trace {store after : desc.Store} {handle : desc.Handle}
    {program : desc.Program} {env : alloc.vec.Vec Bool}
    {result : core.result.Result desc.Once desc.Refusal} (hwf : Wf store)
    (executed : desc.Once.suspend store program handle env = ok (result, after)) :
    after.trace = store.trace := by
  by_cases fit : env.val.length = program.arity.val
  · have lengths : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq fit
    cases call : desc.Store.advance store handle with
    | ok pair =>
      rcases pair with ⟨advanced, target⟩
      have trace := advance_trace hwf call
      cases advanced <;> simp [desc.Once.suspend, lengths, call,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at executed <;>
        obtain ⟨_, rfl⟩ := executed <;> exact trace
    | fail _ => simp [desc.Once.suspend, lengths, call] at executed
    | div => simp [desc.Once.suspend, lengths, call] at executed
  · rw [suspend_env fit] at executed
    cases executed
    rfl

theorem suspend_realizes {store after : desc.Store} {handle : desc.Handle} {state : desc.State}
    {frame : List Claim} (owned : Realizes store (.handle handle) (.live state) frame)
    (program : desc.Program) (env : alloc.vec.Vec Bool)
    {result : core.result.Result desc.Once desc.Refusal}
    (executed : desc.Once.suspend store program handle env = ok (result, after)) :
    Realizes after (Holding.ofSuspend handle result) (nextStatus (.live state) (.suspend result)) frame ∧
      after.trace = store.trace := by
  have trace := suspend_trace owned.invariant.shape executed
  obtain ⟨result', after', call, post⟩ := owned.suspend program env
  dsimp only [owner] at call post
  rw [executed] at call
  cases call
  refine ⟨?_, trace⟩
  cases result with
  | Err refusal => subst after; exact owned
  | Ok once => exact post.2.2.1

/-- Every matching generated operation has a complete returned reply, exact trace,
and a realized successor status. Mismatched selectors preserve the input unchanged. -/
theorem step_live {store : desc.Store} {holding : Holding} {state : desc.State}
    {frame : List Claim} (owned : Realizes store holding (.live state) frame)
    (command : Command) (ready : Ready store command holding state) :
    ∃ reply output after, step command holding store = ok ((reply, output), after) ∧
      Realizes after output (nextStatus (.live state) reply) frame ∧
      after.trace.val = store.trace.val ++ events holding state reply ∧ Saved holding reply ∧
      (StartupRefusal reply → after = store ∧ output = holding) := by
  cases command with
  | run program env =>
    cases holding with
    | handle handle =>
      obtain ⟨result, after, call, nativePost⟩ := owned.run program env ready.1 ready.2
      dsimp only [owner] at call nativePost
      have post := run_realizes owned program env ready.1 ready.2 call
      refine ⟨.run result, _, after, step_run call, post.1, post.2, trivial, ?_⟩
      intro refused
      cases result with
      | Err _ => exact ⟨nativePost, rfl⟩
      | Ok _ => cases refused
    | suspended once => exact ⟨.mismatch, _, store, rfl, owned, by simp [events], trivial, False.elim⟩
  | close =>
    cases holding with
    | handle handle =>
      obtain ⟨result, after, call, nativePost⟩ := owned.close ready
      dsimp only [owner] at call nativePost
      have post := close_realizes owned ready call
      refine ⟨.close result, _, after, step_close call, post.1, post.2, trivial, ?_⟩
      intro refused
      cases result with
      | Err _ => exact ⟨nativePost, rfl⟩
      | Ok _ => cases refused
    | suspended once => exact ⟨.mismatch, _, store, rfl, owned, by simp [events], trivial, False.elim⟩
  | advance =>
    cases holding with
    | handle handle =>
      obtain ⟨result, after, call, nativePost⟩ := owned.advance
      dsimp only [owner] at call nativePost
      have post := advance_realizes owned call
      refine ⟨.advance result, _, after, by simp [step, call], post.1,
        by simp [events, post.2], trivial, ?_⟩
      intro refused
      cases result with
      | Err _ => exact ⟨nativePost, rfl⟩
      | Ok _ => cases refused
    | suspended once => exact ⟨.mismatch, _, store, rfl, owned, by simp [events], trivial, False.elim⟩
  | suspend program env =>
    cases holding with
    | handle handle =>
      obtain ⟨result, after, call, nativePost⟩ := owned.suspend program env
      dsimp only [owner] at call nativePost
      have post := suspend_realizes owned program env call
      refine ⟨.suspend result, _, after, by simp [step, call], post.1,
        by simp [events, post.2], trivial, ?_⟩
      intro refused
      cases result with
      | Err _ => exact ⟨nativePost, rfl⟩
      | Ok _ => cases refused
    | suspended once => exact ⟨.mismatch, _, store, rfl, owned, by simp [events], trivial, False.elim⟩
  | force =>
    cases holding with
    | handle handle => exact ⟨.mismatch, _, store, rfl, owned, by simp [events], trivial, False.elim⟩
    | suspended once =>
      obtain ⟨result, after, call, nativePost⟩ := owned.force ready.1 ready.2
      have post := force_realizes owned ready.1 ready.2 call
      refine ⟨.force result, _, after, by simp [step, call], post.1, post.2.1, post.2.2, ?_⟩
      intro refused
      cases result with
      | Err _ => exact ⟨nativePost.2, rfl⟩
      | Ok _ => cases refused
  | discard =>
    cases holding with
    | handle handle => exact ⟨.mismatch, _, store, rfl, owned, by simp [events], trivial, False.elim⟩
    | suspended once =>
      obtain ⟨result, after, call, nativePost⟩ := owned.discard ready
      have post := discard_realizes owned ready call
      refine ⟨.discard result, _, after, by simp [step, call], post.1, post.2.1, post.2.2, ?_⟩
      intro refused
      cases result with
      | Err _ => exact ⟨nativePost.2, rfl⟩
      | Ok _ => cases refused

/-- A retry of consumed bookkeeping returns it unchanged. It supplies no live owner,
even when suspension's environment check has priority over the stale-handle check. -/
theorem step_consumed {store : desc.Store} {holding : Holding} {frame : List Claim}
    (owned : Realizes store holding .consumed frame) (command : Command) :
    ∃ reply, step command holding store = ok ((reply, holding), store) ∧
      nextStatus .consumed reply = .consumed ∧ Saved holding reply := by
  have stale := owned.2.stale
  cases command with
  | run program env =>
    cases holding with
    | handle handle =>
      simp only [owner] at stale
      exact ⟨.run (.Err .Stale), by simp [step, run_refused program env stale, Holding.ofRun], rfl, trivial⟩
    | suspended _ => exact ⟨.mismatch, rfl, rfl, trivial⟩
  | close =>
    cases holding with
    | handle handle =>
      simp only [owner] at stale
      exact ⟨.close (.Err .Stale), by simp [step, close_refused stale], rfl, trivial⟩
    | suspended _ => exact ⟨.mismatch, rfl, rfl, trivial⟩
  | advance =>
    cases holding with
    | handle handle =>
      simp only [owner] at stale
      exact ⟨.advance (.Err .Stale), by simp [step, advance_refused stale, Holding.ofAdvance], rfl, trivial⟩
    | suspended _ => exact ⟨.mismatch, rfl, rfl, trivial⟩
  | suspend program env =>
    cases holding with
    | handle handle =>
      simp only [owner] at stale
      by_cases fit : env.val.length = program.arity.val
      · exact ⟨.suspend (.Err .Stale),
          by simp [step, suspend_refused fit stale, Holding.ofSuspend], rfl, trivial⟩
      · exact ⟨.suspend (.Err (.Run (.Scope .Environment))),
          by simp [step, suspend_env fit, Holding.ofSuspend], rfl, trivial⟩
    | suspended _ => exact ⟨.mismatch, rfl, rfl, trivial⟩
  | force =>
    cases holding with
    | handle _ => exact ⟨.mismatch, rfl, rfl, trivial⟩
    | suspended once => exact ⟨.force (.Err (.Stale, once)),
        by simp [step, force_refused stale, Holding.ofForce], rfl, rfl⟩
  | discard =>
    cases holding with
    | handle _ => exact ⟨.mismatch, rfl, rfl, trivial⟩
    | suspended once => exact ⟨.discard (.Err (.Stale, once)),
        by simp [step, discard_refused stale, Holding.ofDiscard], rfl, rfl⟩

/-- Admission bounds for live execution; consumed retries need no execution room. -/
def Admissible (store : desc.Store) (command : Command) (holding : Holding) : Status → Prop
  | .live state => Ready store command holding state
  | .consumed => True

def emitted (holding : Holding) : Status → Reply → List desc.Event
  | .live state => events holding state
  | .consumed => fun _ => []

/-- One actual schedule step realizes the new authority status without erasing its
reply or ordered event block. Every ordinary disjoint frame is retained. -/
theorem step_realizes {store : desc.Store} {holding : Holding} {status : Status} {frame : List Claim}
    (owned : Realizes store holding status frame) (command : Command)
    (ready : Admissible store command holding status) :
    ∃ reply output after, step command holding store = ok ((reply, output), after) ∧
      Realizes after output (nextStatus status reply) frame ∧
      after.trace.val = store.trace.val ++ emitted holding status reply ∧ Saved holding reply ∧
      (StartupRefusal reply → after = store ∧ output = holding) := by
  cases status with
  | live state => exact step_live owned command ready
  | consumed =>
    obtain ⟨reply, call, same, saved⟩ := step_consumed owned command
    exact ⟨reply, holding, store, call, by simpa [same] using owned, by simp [emitted], saved,
      fun _ => ⟨rfl, rfl⟩⟩

theorem owner_key (holding : Holding) : (owner holding).key = holding.key := by
  cases holding <;> rfl

/-- A step with live authority on both sides keeps the resource identity, including
when its generation or handle/suspension representation changes. -/
theorem step_same_resource {store after : desc.Store} {input output : Holding}
    {state endpoint : desc.State} {frame : List Claim} {command : Command} {reply : Reply}
    (before : Realizes store input (.live state) frame)
    (afterOwned : Realizes after output (.live endpoint) frame)
    (executed : step command input store = ok ((reply, output), after)) :
    resourceId (owner output) = resourceId (owner input) := by
  obtain ⟨delta, _, edit, _⟩ := step_local command input store (reply, output) after
    before.invariant.shape executed
  have sourceIdentity := (view_ok before.invariant.shape before.head).1.identity
  have targetIdentity := (view_ok afterOwned.invariant.shape afterOwned.head).1.identity
  change (owner input).store = store.identity at sourceIdentity
  change (owner output).store = after.identity at targetIdentity
  have keys : (owner output).key = (owner input).key :=
    by simpa [owner_key] using step_key before.invariant.shape executed
  simp only [resourceId, targetIdentity, sourceIdentity, edit.identity, keys]

/-- This preservation lemma has an actual subsequent generated step as a premise.
It reuses schedule locality, rather than asserting lineage from view equality alone. -/
theorem consumed_frame_step {store after : desc.Store} {holding other output : Holding}
    {command : Command} {reply : Reply} (consumed : Consumed store holding)
    (hwf : Wf store) (different : other.key.val ≠ holding.key.val)
    (executed : step command other store = ok ((reply, output), after)) :
    Consumed after holding := by
  obtain ⟨delta, key, edit, _⟩ := step_local command other store (reply, output) after hwf executed
  have agree : Agree store after (owner holding).key :=
    edit.agree (by simpa [key, owner_key] using different)
  exact .transport consumed (view_congr hwf (edit.wf hwf) agree)

/-- A Boolean return can retain the same realized nonempty owner. Any abstraction
identifying the two returns cannot decode the observable datum correctly. -/
theorem retained_boolean_separates {store : desc.Store} {holding : Holding} {state : desc.State}
    {frame : List Claim} (owned : Realizes store holding (.live state) frame)
    {X : Type} (erase : Bool × Holding → X)
    (collapse : erase (false, holding) = erase (true, holding)) :
    Realizes store (false, holding).2 (.live state) frame ∧
      Realizes store (true, holding).2 (.live state) frame ∧
      (footprint [{ handle := owner holding, state }]).Nonempty ∧
      ¬ ∃ observe : X → Bool, ∀ bit, observe (erase (bit, holding)) = bit := by
  refine ⟨owned, owned, ?_, ?_⟩
  · exact ⟨resourceId (owner holding), by simp [footprint]⟩
  · rintro ⟨observe, reads⟩
    have false_read := reads false
    rw [collapse, reads true] at false_read
    cases false_read

end Minerva.Verification.Desc.ResourceRealization

/-- info: 'Minerva.Verification.Desc.ResourceRealization.owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.owner

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Status' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Status

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Terminal

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Consumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Consumed

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Consumed.stale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Consumed.stale

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Realizes.frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Realizes.frame

/-- info: 'Minerva.Verification.Desc.ResourceRealization.refused_not_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.refused_not_live

/-- info: 'Minerva.Verification.Desc.ResourceRealization.consumed_not_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.consumed_not_live

/-- info: 'Minerva.Verification.Desc.ResourceRealization.nextStatus' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.nextStatus

/-- info: 'Minerva.Verification.Desc.ResourceRealization.events' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.events

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Saved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Saved

/-- info: 'Minerva.Verification.Desc.ResourceRealization.StartupRefusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.StartupRefusal

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Ready

/-- info: 'Minerva.Verification.Desc.ResourceRealization.run_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.run_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.force_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.force_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.close_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.close_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.discard_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.discard_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.advance_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.advance_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.suspend_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.suspend_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.step_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.step_live

/-- info: 'Minerva.Verification.Desc.ResourceRealization.step_consumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.step_consumed

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Admissible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Admissible

/-- info: 'Minerva.Verification.Desc.ResourceRealization.emitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.emitted

/-- info: 'Minerva.Verification.Desc.ResourceRealization.step_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.step_realizes

/-- info: 'Minerva.Verification.Desc.ResourceRealization.owner_key' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.owner_key

/-- info: 'Minerva.Verification.Desc.ResourceRealization.step_same_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.step_same_resource

/-- info: 'Minerva.Verification.Desc.ResourceRealization.consumed_frame_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.consumed_frame_step

/-- info: 'Minerva.Verification.Desc.ResourceRealization.retained_boolean_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.retained_boolean_separates
