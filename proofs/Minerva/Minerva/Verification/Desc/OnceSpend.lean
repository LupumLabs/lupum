import Minerva.Verification.Desc.ResourceRealization
import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Spend on returning suspension calls

The charged unit is entry into the suspended evaluator. A startup refusal
returns the suspension. An entered run consumes it, including an evaluator
refusal or fault. A discard can close a resource and emit an event at zero
spend. The generated return tag can expose the entry distinction.
-/

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.OnceSpend

open _root_.Desc _root_.Desc.FrameSchedule

private abbrev ForceReply :=
  core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once)

private abbrev DiscardReply :=
  core.result.Result Unit (desc.Refusal × desc.Once)

/-- The actual result, writeback, transferred holding and spend of one returning
force. A renewed handle is a different kind of authority from a suspension. -/
inductive ForceRow (once : desc.Once) (store : desc.Store) :
    ForceReply → desc.Store → Option Holding → Nat → Prop where
  | entered {outcome : desc.Outcome} {next : Option desc.Handle} {after : desc.Store}
      (run : desc.Store.run store once.program once.handle once.env.deref =
        ok (.Ok (outcome, next), after)) :
      ForceRow once store (.Ok (outcome, next)) after (next.map Holding.handle) 1
  | startupRefusal {refusal : desc.Refusal} {after : desc.Store}
      (run : desc.Store.run store once.program once.handle once.env.deref =
        ok (.Err refusal, after)) :
      ForceRow once store (.Err (refusal, once)) after (some (.suspended once)) 0

/-- Successful discard exports no owner. A returning refusal exports the
original suspension. Both carry the actual close writeback. -/
inductive DiscardRow (once : desc.Once) (store : desc.Store) :
    DiscardReply → desc.Store → Option Holding → Nat → Prop where
  | closed {after : desc.Store}
      (close : desc.Store.close store once.handle = ok (.Ok (), after)) :
      DiscardRow once store (.Ok ()) after none 0
  | startupRefusal {refusal : desc.Refusal} {after : desc.Store}
      (close : desc.Store.close store once.handle = ok (.Err refusal, after)) :
      DiscardRow once store (.Err (refusal, once)) after (some (.suspended once)) 0

/-- Exact projection to returning calls of the pinned extraction root. -/
theorem force_root_iff {once : desc.Once} {store after : desc.Store} {reply : ForceReply} :
    desc.desc_once_force_extraction_root once store = ok (reply, after) ↔
      ∃ owned spend, ForceRow once store reply after owned spend := by
  change desc.Once.force once store = ok (reply, after) ↔ _
  constructor
  · intro executed
    cases call : desc.Store.run store once.program once.handle once.env.deref with
    | ok returned =>
      rcases returned with ⟨result, written⟩
      cases result with
      | Ok pair =>
        rcases pair with ⟨outcome, next⟩
        simp only [desc.Once.force, call, bind_tc_ok] at executed
        cases executed
        exact ⟨_, _, .entered call⟩
      | Err reason =>
        simp only [desc.Once.force, call, bind_tc_ok] at executed
        cases executed
        exact ⟨_, _, .startupRefusal call⟩
    | fail _ => simp [desc.Once.force, call] at executed
    | div => simp [desc.Once.force, call] at executed
  · rintro ⟨_, _, row⟩
    cases row with
    | entered call => simp [desc.Once.force, call]
    | startupRefusal call => simp [desc.Once.force, call]

/-- Exact projection to returning calls of the pinned extraction root. -/
theorem discard_root_iff {once : desc.Once} {store after : desc.Store}
    {reply : DiscardReply} :
    desc.desc_once_discard_extraction_root once store = ok (reply, after) ↔
      ∃ owned spend, DiscardRow once store reply after owned spend := by
  change desc.Once.discard once store = ok (reply, after) ↔ _
  constructor
  · intro executed
    cases call : desc.Store.close store once.handle with
    | ok returned =>
      rcases returned with ⟨result, written⟩
      cases result with
      | Ok value =>
        cases value
        simp only [desc.Once.discard, call, bind_tc_ok] at executed
        cases executed
        exact ⟨_, _, .closed call⟩
      | Err reason =>
        simp only [desc.Once.discard, call, bind_tc_ok] at executed
        cases executed
        exact ⟨_, _, .startupRefusal call⟩
    | fail _ => simp [desc.Once.discard, call] at executed
    | div => simp [desc.Once.discard, call] at executed
  · rintro ⟨_, _, row⟩
    cases row with
    | closed call => simp [desc.Once.discard, call]
    | startupRefusal call => simp [desc.Once.discard, call]

private theorem run_phase {once : desc.Once} {store after : desc.Store}
    {result : core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal}
    (wf : Wf store)
    (run : desc.Store.run store once.program once.handle once.env.deref = ok (result, after)) :
    (∃ reason, result = .Err reason ∧ after = store) ∨
    (∃ state, desc.Store.view store once.handle = ok (.Ok state) ∧
      once.env.val.length = once.program.arity.val ∧ once.handle.lease.val < U64.max) := by
  have unchanged {reason : desc.Refusal}
      (refused : desc.Store.run store once.program once.handle once.env.deref =
        ok (.Err reason, store)) : ∃ r, result = .Err r ∧ after = store :=
    ⟨reason, Prod.mk.inj (Result.ok.inj (run.symm.trans refused))⟩
  obtain ⟨view, looked⟩ := view_total once.handle wf
  cases view with
  | Err reason => exact .inl (unchanged (run_refused once.program once.env.deref looked))
  | Ok state =>
    by_cases fit : once.env.val.length = once.program.arity.val
    · by_cases room : once.handle.lease.val < U64.max
      · exact .inr ⟨state, looked, fit, room⟩
      · have max : once.handle.lease.val = U64.max := by
          have : once.handle.lease.val ≤ U64.max := by scalar_tac
          omega
        exact .inl (unchanged (run_exhausted looked fit max))
    · exact .inl (unchanged (run_env looked fit))

/-- A returning force refusal preserves the suspension. Store shape suffices
to prove unchanged writeback through all startup refusal paths. -/
theorem force_startup_preserves {once saved : desc.Once} {store after : desc.Store}
    {reason : desc.Refusal} {owned : Option Holding} {spend : Nat} (wf : Wf store)
    (row : ForceRow once store (.Err (reason, saved)) after owned spend) :
    saved = once ∧ after = store ∧ owned = some (.suspended once) ∧ spend = 0 := by
  cases row with
  | startupRefusal run =>
    refine ⟨rfl, ?_, rfl, rfl⟩
    rcases run_phase (once := once) wf run with ⟨_, _, same⟩ | ⟨_, looked, fit, room⟩
    · exact same
    · obtain ⟨_, _, _, _, _, _, _, _, impossible, _⟩ := run_accepted wf looked fit room run
      cases impossible

/-- Entry runs the evaluator and advances the suspension's exact generation.
The outcome and paired writeback retain the trace and the fault replay, when
present. The charge is independent of the evaluator's outcome tag. -/
theorem force_entered_effects {once : desc.Once} {store after : desc.Store}
    {outcome : desc.Outcome} {renewed : Option desc.Handle} {owned : Option Holding}
    {spend : Nat} (wf : Wf store)
    (row : ForceRow once store (.Ok (outcome, renewed)) after owned spend) :
    owned = renewed.map Holding.handle ∧ spend = 1 ∧
      ∃ (state : desc.State) (next : U64) (stored : desc.State) (trace : alloc.vec.Vec desc.Event),
        desc.Store.view store once.handle = ok (.Ok state) ∧
        desc.run_admitted once.program once.env.deref state = ok outcome ∧
        next.val = once.handle.lease.val + 1 ∧
        (outcome.resource = some stored ∨
          (outcome.resource = none ∧ desc.private_after_fault outcome state = ok stored)) ∧
        renewed = outcome.resource.map
          (fun _ => { store := store.identity, key := once.handle.key, lease := next }) ∧
        after = { store with
          resources := store.resources.set once.handle.key stored
          leases := store.leases.set once.handle.key next
          trace := trace } ∧
        after.trace.val = store.trace.val ++ outcome.trace.val ∧
        desc.Store.view after once.handle = ok (.Err .Stale) := by
  cases row with
  | entered run =>
    refine ⟨rfl, rfl, ?_⟩
    rcases run_phase (once := once) wf run with ⟨_, impossible, _⟩ | ⟨state, looked, fit, room⟩
    · cases impossible
    obtain ⟨o, trace, stored, next, advanced, evaluated, appended, stateStored, reply, written⟩ :=
      run_accepted wf looked fit room run
    obtain ⟨rfl, sameHandle⟩ := Prod.mk.inj (core.result.Result.Ok.inj reply)
    obtain ⟨current, _, _⟩ := view_ok wf looked
    refine ⟨state, next, stored, trace, looked, evaluated, advanced, stateStored, sameHandle,
      written, ?_, ?_⟩
    · rw [written]
      exact append_all_ok appended
    · rw [written]
      exact stale_of_set current.identity rfl current.key advanced

private theorem close_refusal_store {store after : desc.Store} {handle : desc.Handle}
    {reason : desc.Refusal} (wf : Wf store)
    (close : desc.Store.close store handle = ok (.Err reason, after)) : after = store := by
  obtain ⟨view, looked⟩ := view_total handle wf
  cases view with
  | Err _ =>
    rw [close_refused looked] at close
    exact congrArg Prod.snd (Result.ok.inj close.symm)
  | Ok state =>
    by_cases room : handle.lease.val < U64.max
    · obtain ⟨current, _, _⟩ := view_ok wf looked
      obtain ⟨next, _, advanced⟩ := advance_ok looked current.key room
      simp only [desc.Store.close, advanced, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        uncurry_apply_pair, vec_index_mut _ _ (current.slot_lt wf)] at close
      let slot := store.resources.val[handle.key.val]'(current.slot_lt wf)
      cases pushed : alloc.vec.Vec.push store.trace (.Close slot.key (alloc.vec.Vec.len slot.prefix)) <;>
        simp [slot, pushed] at close
    · have max : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      rw [close_exhausted looked max] at close
      exact congrArg Prod.snd (Result.ok.inj close.symm)

/-- Returning discard refusals retain the suspension and the same store. -/
theorem discard_startup_preserves {once saved : desc.Once} {store after : desc.Store}
    {reason : desc.Refusal} {owned : Option Holding} {spend : Nat} (wf : Wf store)
    (row : DiscardRow once store (.Err (reason, saved)) after owned spend) :
    saved = once ∧ after = store ∧ owned = some (.suspended once) ∧ spend = 0 := by
  cases row with
  | startupRefusal close => exact ⟨rfl, close_refusal_store wf close, rfl, rfl⟩

/-- Free discard is a real close. Under the live admission premises it leaves
the exact close event and preserves the disjoint frame of claims. -/
theorem discard_closes_free {once : desc.Once} {store after : desc.Store} {state : desc.State}
    {frame : List Claim} {owned : Option Holding} {spend : Nat}
    (live : ResourceRealization.Realizes store (.suspended once) (.live state) frame)
    (room : store.trace.val.length < Usize.max)
    (row : DiscardRow once store (.Ok ()) after owned spend) :
    owned = none ∧ spend = 0 ∧
      ResourceRealization.Realizes after (.handle once.handle) .consumed frame ∧
      after.trace.val = store.trace.val ++
        [.Close once.handle.key (alloc.vec.Vec.len state.prefix)] := by
  cases row with
  | closed close =>
    have executed : desc.Once.discard once store = ok (.Ok (), after) := by
      simp [desc.Once.discard, close]
    have post := ResourceRealization.discard_realizes live room executed
    exact ⟨rfl, rfl, post.1, post.2.1⟩

/-- Prepare one suspension in the two-cell store. The same suspension enters
on its own store and returns unchanged on the well-formed foreign store. The
live force writes one event and leaves the other cell's claim live. -/
theorem prepared_force_live_and_foreign :
    ∃ once live foreign outcome renewed after,
      desc.desc_once_suspend_extraction_root
        (Frame.pairStore 0#u64) (Frame.write true) (Frame.first 0#u64).handle noEnv =
        ok (.Ok once, live) ∧
      StoreInvariant live ∧ StoreInvariant foreign ∧
      live.resources = foreign.resources ∧ live.leases = foreign.leases ∧
      desc.Store.view live once.handle = ok (.Ok (Frame.cell 0#usize)) ∧
      ForceRow once live (.Ok (outcome, some renewed)) after (some (.handle renewed)) 1 ∧
      after.trace.val = [.Write 0#usize true] ∧
      desc.Store.view after Frame.second.handle = ok (.Ok Frame.second.state) ∧
      ForceRow once foreign (.Err (.Foreign, once)) foreign (some (.suspended once)) 0 := by
  let once := suspendedWrite 1#u64
  let live := Frame.pairStore 1#u64
  let foreign := { live with identity := 8#u32 }
  have original := (Frame.pair_owns 0#u64).invariant
  have initial : Current (Frame.pairStore 0#u64) (Frame.first 0#u64).handle := ⟨rfl, rfl⟩
  obtain ⟨lease, next, prepared⟩ :=
    suspend_ok (program := Frame.write true) (env := noEnv) original.shape initial rfl
      (by simp [Frame.first]; scalar_tac) rfl
  have generation : lease = 1#u64 := UScalar.eq_of_val_eq (by simpa [Frame.first] using next)
  subst lease
  have owned : Owns live [Frame.first 1#u64, Frame.second] := Frame.pair_owns _
  obtain ⟨outcome, _, _, _, _, _, _, trace, executed, kept⟩ :=
    Frame.write_accepted owned true noEnv.deref rfl (by decide) (by decide)
      (by simp [Frame.first, Frame.cell]; scalar_tac)
      (by simp [Frame.first]; scalar_tac)
      (by simp [live, Frame.pairStore]; scalar_tac)
  have looked : desc.Store.view foreign once.handle = ok (.Err .Foreign) :=
    view_foreign (by decide)
  have wellFormed : StoreInvariant foreign := ⟨owned.invariant.shape, owned.invariant.keys⟩
  refine ⟨once, live, foreign, outcome, _, _, prepared, owned.invariant, wellFormed,
    rfl, rfl, owned.head, .entered executed, ?_, kept.tail.head,
    .startupRefusal (run_refused once.program once.env.deref looked)⟩
  simpa [live, Frame.pairStore, Frame.first] using trace

open Minerva.Transition.TypedExitTesting (Interface Client)
open Minerva.Transition.PairedRowSpend (Pricing Runs)

/-- An offered suspension and store with a witnessed returning force. The
return witness supplies totality for this one-call interface. -/
structure ReturningForce where
  once : desc.Once
  store : desc.Store
  returns : ∃ reply after, desc.desc_once_force_extraction_root once store = ok (reply, after)

/-- The exact reply and private writeback annotate the returned endpoint.
An observation convention can project the fields it is permitted to inspect. -/
def forceInterface : Interface where
  View := Unit
  State _ := ReturningForce
  Command _ := Unit
  Response _ := Empty
  next response := nomatch response
  Terminal := ForceReply × desc.Store
  row start _
    | .inl ⟨response, _⟩ => nomatch response
    | .inr (reply, after) =>
        desc.desc_once_force_extraction_root start.once start.store = ok (reply, after)
  total start _ := by
    obtain ⟨reply, after, executed⟩ := start.returns
    exact ⟨.inr (reply, after), executed⟩

/-- Erasure of the priced rows is exactly the pinned returning force. -/
def forcePricing : Pricing forceInterface where
  priced start _ result spend :=
    match result with
    | .inl ⟨response, _⟩ => nomatch response
    | .inr (reply, after) => ∃ owned, ForceRow start.once start.store reply after owned spend
  project := by
    intro view start command result
    cases result with
    | inl delivery => exact delivery.1.elim
    | inr terminal =>
      rcases terminal with ⟨reply, after⟩
      change desc.desc_once_force_extraction_root start.once start.store = ok (reply, after) ↔
        ∃ spend owned, ForceRow start.once start.store reply after owned spend
      rw [force_root_iff]
      exact ⟨fun ⟨owned, spend, row⟩ => ⟨spend, owned, row⟩,
        fun ⟨spend, owned, row⟩ => ⟨owned, spend, row⟩⟩

/-- The one-call client uses the spend and endpoint of the same actual return. -/
theorem force_priced_run_iff (start : ReturningForce) (reply : ForceReply)
    (after : desc.Store) (spend : Nat) :
    Runs forcePricing
      (Client.act (interface := forceInterface) (view := ()) (depth := 0) ()
        (fun response => response.elim))
      start (.source (reply, after)) spend ↔
      ∃ owned, ForceRow start.once start.store reply after owned spend := by
  constructor
  · rintro (⟨endpoint, row, same⟩ | ⟨response, _, _, _, _, _, _⟩)
    · cases same
      exact row
    · exact response.elim
  · exact fun row => Or.inl ⟨(reply, after), row, rfl⟩

end Minerva.Verification.Desc.OnceSpend

/-- info: 'Minerva.Verification.Desc.OnceSpend.ForceRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.ForceRow

/-- info: 'Minerva.Verification.Desc.OnceSpend.DiscardRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.DiscardRow

/-- info: 'Minerva.Verification.Desc.OnceSpend.force_root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.force_root_iff

/-- info: 'Minerva.Verification.Desc.OnceSpend.discard_root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.discard_root_iff

/-- info: 'Minerva.Verification.Desc.OnceSpend.force_startup_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.force_startup_preserves

/-- info: 'Minerva.Verification.Desc.OnceSpend.force_entered_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.force_entered_effects

/-- info: 'Minerva.Verification.Desc.OnceSpend.discard_startup_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.discard_startup_preserves

/-- info: 'Minerva.Verification.Desc.OnceSpend.discard_closes_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.discard_closes_free

/-- info: 'Minerva.Verification.Desc.OnceSpend.prepared_force_live_and_foreign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.prepared_force_live_and_foreign

/-- info: 'Minerva.Verification.Desc.OnceSpend.ReturningForce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.ReturningForce

/-- info: 'Minerva.Verification.Desc.OnceSpend.forceInterface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.forceInterface

/-- info: 'Minerva.Verification.Desc.OnceSpend.forcePricing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.forcePricing

/-- info: 'Minerva.Verification.Desc.OnceSpend.force_priced_run_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceSpend.force_priced_run_iff
