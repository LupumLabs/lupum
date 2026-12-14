/- One accepted entry and sealed events at generated code.
   Program laws are postconditions of generated execution. `Desc.Accounting` proves the first
   law, no silent drop (`NoAbandon`). This module proves the two other laws that the store
   enforces for every root, and bundles the three as `Lawful`.
   Refusals at home. For a suspension that `Owns` places on its own store, a refused force is an
   exhausted lease or an environment mismatch, and a refused discard is an exhausted lease
   (`home_refusal`). A suspension that `suspend` built has a fitting environment
   (`suspend_env_fits`), so only `Exhausted` remains, and then discard refuses too
   (`exhausted_both`, `home_no_recovery`). "Refuse, then discard" is reachable only through a
   foreign store (`foreign_pin`).
   One accepted entry. An accepted force or discard moves the lease of its key past the
   suspension (`Consumed`). No command moves a lease back (`step_lease`, `exec_lease`), so at
   every later prefix both ports refuse the same suspension with `Stale` and append nothing
   (`exec_entry_once`, by its own induction on the prefix).
   Sealed events. While a claim holds a live suspension, no command of the schedule appends to
   its key. The first events of the key are the entry events: the body's run trace on the
   state at suspension, or one close (`exec_sealed`). `Sealed` states this on the keyed log and
   the final store, at every split (`exec_sealed_at`).
   Ghost log. A suspend appends no event, so the keyed log cannot show where a generation
   starts. `execG` is `exec` with a ghost block per command that also records the holding before
   and after, the slot before, and the reply (`execG_of_exec`: same replies, holdings, store, and
   the keyed log is its projection). `Stream` reads the blocks of one key: every generation, held
   at entry or created by a suspend, appends nothing until its accepted entry, which is one block
   with the entry events of its reply kind; a handle step has a handle-port reply with the events
   and the holding that the reply fixes, a creation is
   the accepted suspend that returns a suspension of its slot, a wait has a wait reply, and an
   entry leaves the holding its reply fixes. `Lawful` bundles `NoAbandon`, one entry and the
   `Stream` of every entry key, with the returned holding that agrees with its end. It also
   requires distinct returned entry keys, at most one entry per suspension (`AtMostOnce`),
   blocks filed under the slot of their holding, consumed leases after an entry, ghost events
   equal to the appended store events, and no entry of a suspension that the entry store has
   consumed. `exec_lawful` proves it for every schedule. The table below lists the logs that
   each clause and each `Stream` premise excludes.
   The statements quantify over every `desc.Once` value. They do not use opacity of the
   suspension: a client that reads the body gets the same store answers.

   Advertised guarantee, one clause per line, and the clause of `Lawful` that states it:
   - one accepted entry per suspension: `atMostOnce` in the root, `fresh` and `entryOnce`
     across roots;
   - the entry events match the reply kind: `Stream.enter` with `ReplyEvents`;
   - sealed events: `Stream.wait` (`WaitReply`, no events, same suspension and slot),
     `Stream.create` (the accepted suspend that returns a suspension of the same slot, no
     events), `Stream.keep` (`HandleReply`: no accepted suspend or entry, an accepted close
     appends one close, an accepted advance, a refusal or a mismatch appends nothing;
     `KeepAfter`: the holding that the reply fixes), `Stream.enter` (`EnterAfter`);
   - a waiting suspension is returned with its saved state: `sealed` (`Rel` of the returned
     holding at the key);
   - one returned holding per entry key: `returnedKeys`;
   - an entered lease is consumed and stays consumed: `consumed`, `entryOnce`;
   - every block is filed under the slot of its holding and an entry key: `keyed`, `keys`;
   - the ghost events are the appended store events: `trace`;
   - no silent drop: `noAbandon`.

   Excluded shapes and the clause that rejects each:
   | excluded shape | rejecting clause |
   | repeated create and entry of one suspension | `atMostOnce` |
   | an entry of a suspension consumed before the root | `fresh` |
   | an entry disguised as a wait; an accepted suspend inside a wait | `Stream.wait`
     (`WaitReply`) |
   | an accepted force with discard events | `Stream.enter` (`ReplyEvents`) |
   | an entry whose lease the final store does not consume | `consumed` |
   | a hidden creation behind a handle step | `Stream.keep` (`isCreate`) |
   | an entry reply on a handle step; a refusal or mismatch with events | `Stream.keep`
     (`HandleReply`) |
   | a run whose events are not its outcome trace; a run whose outcome is not visible on
     the slot state (a close in its trace, or a fault with a kept resource); an accepted
     advance with events; an accepted close whose events are not the close of the slot
     state | `Stream.keep` (`HandleReply`) |
   | a handle step that leaves another holding than its reply fixes | `Stream.keep`
     (`KeepAfter`) |
   | a creation whose reply is not its suspend; a creation of a suspension of another slot;
     a creation without a slot state | `Stream.create` |
   | a discard that leaves another handle than the suspension's | `Stream.enter`
     (`EnterAfter`) |
   | a creation or a wait with events; a wait that switches suspension or slot; a non-entry
     that leaves a handle; an entry on another slot; another suspension while one waits |
     `Stream` premises |
   | a foreign append at a waiting key | the premise `before = .suspended once` shared by
     `Stream.wait` and `Stream.enter` |
   | a waiting suspension whose final slot changed; a waiting suspension not returned |
     `sealed` (`Rel`, returned holding) |
   | a phantom returned holding; two returned holdings at one key | `returnedKeys` |
   | a block filed under another slot | `keyed` |
   | a block at a key outside the entry keys | `keys` |
   | ghost events other than the appended events | `trace` |
   | a consumed lease made current again; a returned suspension whose lease is consumed |
     `entryOnce` |
   | a dropped suspension | `noAbandon` |
   Negative pins for each row are enrolled by `EntryExamples.lean` in the following slice.

   Fields that no clause constrains, by predicate arm:
   - `HandleReply`: the refusal value of a refused run, close, advance or suspend; the
     outcome of an accepted run beyond its trace, its resource and its visibility on the
     slot state (the reply carries no program or environment); the lease of the handle that
     an accepted run or advance returns.
   - `KeepAfter`: none; every arm fixes the holding from the reply.
   - `WaitReply`: the refusal value of a refused force or discard.
   - `EnterAfter`: none; every arm fixes the holding from the reply.
   - `ReplyEvents`: the lease of the handle that an accepted force returns.
   - `Stream.create`: the program, environment and lease of the created suspension, apart
     from the key of its handle; the saved state (see below).
   - `Stream.keep`: the slot field of a block other than an accepted close.

   Each clause is discharged in `exec_lawful` from an execution lemma:
   | clause | lemma |
   | `noAbandon` | `Accounting.exec_no_abandon` |
   | `entryOnce` | `exec_lease`, `exec_suspended_live` |
   | `keys` | `execG_keys` |
   | `sealed` | `execG_stream` (rules from `step_stream`: `step_handle_not_create`,
     `step_handle_reply`, `step_keep_after`, `step_handle_suspend_reply`, `step_key`,
     `step_handle_suspends`, `step_suspended`, `step_wait_reply`, `step_suspended_events`,
     `step_enter_after`, `entry_leaves_handle`); the returned holding and its `Rel` from
     `execG_stream` and `exec_keys` |
   | `sealed`, run arm of `HandleReply` | `step_handle_reply` from `run_inv`,
     `Accounting.run_admitted_visible` and `slot_of_view` |
   | `returnedKeys` | `exec_keys` and the injective entry keys of `Start` |
   | `atMostOnce` | `execG_entry_count` |
   | `keyed` | `execG_keyed` |
   | `consumed` | `execG_entry_consumed` (`step_entry_consumes`, `execG_lease`) |
   | `trace` | `trace_eq_flatten`, `execG_of_exec` |
   | `fresh` | `execG_no_reentry` |
   Not stated: the saved state of a generation created inside the root is the slot recorded in
   its creation block. `Lawful` sees only the entry and final stores, so it constrains that
   state by the final view while the generation waits and by the appended entry events after
   its entry, not by the store at creation. A forced entry may therefore be read on a state the
   store never held when its body trace agrees, and the close of a discard names the key that
   the recorded state carries. Threading the slot through the stream needs the slot after each
   block, which `GBlock` does not record. -/
import Minerva.Verification.Desc.Accounting

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio
open Desc

namespace Minerva.Verification.Desc.Entry

open Desc.FrameSchedule Desc.Accounting

/-! ## Generated commands from a live lease, with their refusals -/

/-- A run from a live lease: an environment refusal, an exhaustion refusal, or an accepted run
that renews the lease to its successor. -/
theorem run_inv {store : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle : desc.Handle} {state : desc.State} {r} {after : desc.Store} (hwf : Wf store)
    (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Store.run store program handle env = ok (r, after)) :
    (r = .Err (.Run (.Scope .Environment)) ∧ after = store ∧
      env.val.length ≠ program.arity.val) ∨
    (r = .Err .Exhausted ∧ after = store ∧ env.val.length = program.arity.val ∧
      handle.lease.val = U64.max) ∨
    (∃ o v stored next, next.val = handle.lease.val + 1 ∧
      desc.run_admitted program env state = ok o ∧ v.val = store.trace.val ++ o.trace.val ∧
      r = .Ok (o, o.resource.map
        (fun _ => { store := store.identity, key := handle.key, lease := next })) ∧
      after = { store with
        resources := store.resources.set handle.key stored,
        leases := store.leases.set handle.key next, trace := v }) := by
  by_cases hlen : env.val.length = program.arity.val
  · by_cases hlt : handle.lease.val < U64.max
    · obtain ⟨o, v, stored, next, hn, ho, hap, -, hr, ha⟩ := run_accepted hwf hv hlen hlt h
      exact .inr (.inr ⟨o, v, stored, next, hn, ho,
        by simpa [deref_val] using append_all_ok hap, hr, ha⟩)
    · have hmax : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      rw [run_exhausted hv hlen hmax] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      exact .inr (.inl ⟨rfl, rfl, hlen, hmax⟩)
  · rw [run_env hv hlen] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .inl ⟨rfl, rfl, hlen⟩

/-- A close from a live lease: an exhaustion refusal, or one close event and the successor
lease. -/
theorem close_inv {store : desc.Store} {handle : desc.Handle} {state : desc.State} {r}
    {after : desc.Store} (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Store.close store handle = ok (r, after)) :
    (r = .Err .Exhausted ∧ after = store ∧ handle.lease.val = U64.max) ∨
    (∃ next v, next.val = handle.lease.val + 1 ∧
      v.val = store.trace.val ++ [.Close state.key (alloc.vec.Vec.len state.prefix)] ∧
      r = .Ok () ∧
      after = { store with
        resources := store.resources.set handle.key { state with live := false },
        leases := store.leases.set handle.key next, trace := v }) := by
  obtain ⟨hc, hstate, -⟩ := view_ok hwf hv
  by_cases hlt : handle.lease.val < U64.max
  · obtain ⟨next, hn, ha⟩ := advance_ok hv hc.key hlt
    simp only [desc.Store.close, ha, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair, vec_index_mut store.resources handle.key (hc.slot_lt hwf)] at h
    simp only [slot] at hstate
    rw [← hstate] at h
    cases hp : alloc.vec.Vec.push store.trace
        (.Close state.key (alloc.vec.Vec.len state.prefix)) with
    | ok v =>
      rw [hp] at h
      simp only [bind_tc_ok] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      exact .inr ⟨next, v, hn, push_ok hp, rfl, rfl⟩
    | fail _ => rw [hp] at h; cases h
    | div => rw [hp] at h; cases h
  · have hmax : handle.lease.val = U64.max := by
      have : handle.lease.val ≤ U64.max := by scalar_tac
      omega
    rw [close_exhausted hv hmax] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .inl ⟨rfl, rfl, hmax⟩

/-- An advance from a live lease: an exhaustion refusal, or the successor lease. -/
theorem advance_inv {store : desc.Store} {handle : desc.Handle} {state : desc.State} {r}
    {after : desc.Store} (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Store.advance store handle = ok (r, after)) :
    (r = .Err .Exhausted ∧ after = store ∧ handle.lease.val = U64.max) ∨
    (∃ next : Std.U64, next.val = handle.lease.val + 1 ∧
      r = .Ok { store := store.identity, key := handle.key, lease := next } ∧
      after = { store with leases := store.leases.set handle.key next }) := by
  obtain ⟨hc, -, -⟩ := view_ok hwf hv
  by_cases hlt : handle.lease.val < U64.max
  · obtain ⟨next, hn, ha⟩ := advance_ok hv hc.key hlt
    rw [ha] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .inr ⟨next, hn, rfl, rfl⟩
  · have hmax : handle.lease.val = U64.max := by
      have : handle.lease.val ≤ U64.max := by scalar_tac
      omega
    rw [advance_exhausted hv hmax] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .inl ⟨rfl, rfl, hmax⟩

/-- A refused run leaves the store unchanged. -/
theorem run_err {store : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle : desc.Handle} {e : desc.Refusal} {after : desc.Store} (hwf : Wf store)
    (h : desc.Store.run store program handle env = ok (.Err e, after)) : after = store := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err _ =>
    rw [run_refused program env hv] at h
    exact (Prod.mk.inj (Result.ok.inj h)).2.symm
  | Ok state =>
    rcases run_inv hwf hv h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨o, v, stored, next, -, -, -, hr, -⟩
    · rfl
    · rfl
    · cases hr

/-- A refused close leaves the store unchanged. -/
theorem close_err {store : desc.Store} {handle : desc.Handle} {e : desc.Refusal}
    {after : desc.Store} (hwf : Wf store)
    (h : desc.Store.close store handle = ok (.Err e, after)) : after = store := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err _ =>
    rw [close_refused hv] at h
    exact (Prod.mk.inj (Result.ok.inj h)).2.symm
  | Ok state =>
    rcases close_inv hwf hv h with ⟨-, rfl, -⟩ | ⟨next, v, -, -, hr, -⟩
    · rfl
    · cases hr

/-- A refused advance leaves the store unchanged. -/
theorem advance_err {store : desc.Store} {handle : desc.Handle} {e : desc.Refusal}
    {after : desc.Store} (hwf : Wf store)
    (h : desc.Store.advance store handle = ok (.Err e, after)) : after = store := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err _ =>
    rw [advance_refused hv] at h
    exact (Prod.mk.inj (Result.ok.inj h)).2.symm
  | Ok state =>
    rcases advance_live hwf hv h with ⟨e', -, rfl⟩ | ⟨renewed, hr, -, -⟩
    · rfl
    · cases hr

/-- A refused suspend leaves the store unchanged. -/
theorem suspend_err {store : desc.Store} {program : desc.Program} {handle : desc.Handle}
    {env : alloc.vec.Vec Bool} {e : desc.Refusal} {after : desc.Store} (hwf : Wf store)
    (h : desc.Once.suspend store program handle env = ok (.Err e, after)) : after = store := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err _ =>
    by_cases hlen : env.val.length = program.arity.val
    · rw [suspend_refused hlen hv] at h
      exact (Prod.mk.inj (Result.ok.inj h)).2.symm
    · rw [suspend_env hlen] at h
      exact (Prod.mk.inj (Result.ok.inj h)).2.symm
  | Ok state =>
    rcases suspend_live hwf hv h with ⟨e', -, rfl⟩ | ⟨once, hr, -, -⟩
    · rfl
    · cases hr

/-! ## Refusals at home -/

/-- audit lemma: at an exhausted lease both ports of a live suspension refuse with
`Exhausted` and return the suspension and the store unchanged. -/
theorem exhausted_both {store : desc.Store} {once : desc.Once} {state : desc.State}
    (hv : desc.Store.view store once.handle = ok (.Ok state))
    (hlen : once.env.val.length = once.program.arity.val)
    (hmax : once.handle.lease.val = U64.max) :
    desc.Once.force once store = ok (.Err (.Exhausted, once), store) ∧
      desc.Once.discard once store = ok (.Err (.Exhausted, once), store) := by
  have hlen' : (alloc.vec.Vec.deref once.env).val.length = once.program.arity.val := hlen
  refine ⟨?_, ?_⟩
  · simp [desc.Once.force, run_exhausted hv hlen' hmax, uncurry_apply_pair]
  · simp [desc.Once.discard, FrameSchedule.close_exhausted hv hmax, uncurry_apply_pair]

/-- The refusals at home. For a suspension that `Owns` places on the store that minted its
lease, a refused force returns the suspension and the store, and its refusal is `Exhausted` at
the last lease or an environment mismatch. A refused discard is `Exhausted` at the last lease.
`Foreign`, `Stale` and `Closed` do not occur. -/
theorem home_refusal {store : desc.Store} {once : desc.Once} {state : desc.State}
    {frame : List Claim} (h : Owns store ({ handle := once.handle, state } :: frame)) :
    (∀ e saved after, desc.Once.force once store = ok (.Err (e, saved), after) →
      saved = once ∧ after = store ∧
      ((e = .Exhausted ∧ once.env.val.length = once.program.arity.val ∧
          once.handle.lease.val = U64.max) ∨
        (e = .Run (.Scope .Environment) ∧ once.env.val.length ≠ once.program.arity.val))) ∧
    (∀ e saved after, desc.Once.discard once store = ok (.Err (e, saved), after) →
      saved = once ∧ after = store ∧ e = .Exhausted ∧ once.handle.lease.val = U64.max) := by
  have hv := h.head
  have hwf := h.invariant.shape
  refine ⟨fun e saved after hf => ?_, fun e saved after hd => ?_⟩
  · obtain ⟨r', hr, he⟩ := force_run hf
    rcases run_inv hwf hv hr with ⟨rfl, rfl, hlen⟩ | ⟨rfl, rfl, hlen, hmax⟩ |
      ⟨o, v, stored, next, -, -, -, rfl, -⟩
    · simp only [core.result.Result.Err.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl, .inr ⟨rfl, hlen⟩⟩
    · simp only [core.result.Result.Err.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl, .inl ⟨rfl, hlen, hmax⟩⟩
    · cases he
  · obtain ⟨r', hr, he⟩ := discard_close hd
    rcases close_inv hwf hv hr with ⟨rfl, rfl, hmax⟩ | ⟨next, v, -, -, rfl, -⟩
    · simp only [core.result.Result.Err.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl, rfl, hmax⟩
    · cases he

/-- A suspension built by an accepted suspend has an environment that fits its program. -/
theorem suspend_env_fits {store : desc.Store} {program : desc.Program} {handle : desc.Handle}
    {env : alloc.vec.Vec Bool} {once : desc.Once} {after : desc.Store}
    (h : desc.Once.suspend store program handle env = ok (.Ok once, after)) :
    once.env.val.length = once.program.arity.val := by
  by_cases hlen : env.val.length = program.arity.val
  · have heq : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
    cases ha : desc.Store.advance store handle with
    | ok p =>
      obtain ⟨r, a⟩ := p
      cases r with
      | Ok renewed =>
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch] at h
        rw [← h.1]
        exact hlen
      | Err _ =>
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from] at h
    | fail _ => simp [desc.Once.suspend, heq, ha] at h
    | div => simp [desc.Once.suspend, heq, ha] at h
  · rw [suspend_env hlen] at h
    cases h

/-- No recovery at home. With a fitting environment, a refused force is `Exhausted`, and the
discard of the same suspension on the same store refuses too. -/
theorem home_no_recovery {store : desc.Store} {once : desc.Once} {state : desc.State}
    {frame : List Claim} (h : Owns store ({ handle := once.handle, state } :: frame))
    (hlen : once.env.val.length = once.program.arity.val) {e : desc.Refusal}
    {saved : desc.Once} {after : desc.Store}
    (hf : desc.Once.force once store = ok (.Err (e, saved), after)) :
    e = .Exhausted ∧ desc.Once.discard once store = ok (.Err (.Exhausted, once), store) := by
  obtain ⟨-, -, hr⟩ := (home_refusal h).1 e saved after hf
  rcases hr with ⟨rfl, -, hmax⟩ | ⟨-, hne⟩
  · exact ⟨rfl, (exhausted_both h.head hlen hmax).2⟩
  · exact absurd hlen hne

/-- Exhaustion is reachable at home: a suspend from the second-last lease builds a well-owned
suspension at the last lease, and both its ports refuse with `Exhausted`. -/
theorem suspend_exhausts {store : desc.Store} {claim : Claim} {frame : List Claim}
    {program : desc.Program} {env : alloc.vec.Vec Bool} (h : Owns store (claim :: frame))
    (hlast : claim.handle.lease.val + 1 = U64.max) (hlen : env.val.length = program.arity.val) :
    ∃ once after, desc.Once.suspend store program claim.handle env = ok (.Ok once, after) ∧
      Owns after ({ handle := once.handle, state := claim.state } :: frame) ∧
      desc.Once.force once after = ok (.Err (.Exhausted, once), after) ∧
      desc.Once.discard once after = ok (.Err (.Exhausted, once), after) := by
  have hwf := h.invariant.shape
  obtain ⟨hc, hst, hlive⟩ := view_ok hwf h.head
  obtain ⟨next, hn, hs⟩ := suspend_ok hwf hc (hst ▸ hlive) (by omega) hlen
  obtain ⟨result, after, hs', hp⟩ := h.suspend program env
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hs')
  obtain ⟨-, -, ho, -, -⟩ := hp
  refine ⟨_, _, hs, ho, exhausted_both ho.head (suspend_env_fits hs) (by simp; omega)⟩

/-- Pin: on a store of another identity both ports refuse with `Foreign` and return the
suspension, and the discard of the same suspension at home is accepted. So "refuse, then
discard accepted" needs a foreign store. -/
theorem foreign_pin :
    desc.Once.force (suspendedWrite 0#u64) { Frame.pairStore 0#u64 with identity := 8#u32 } =
        ok (.Err (.Foreign, suspendedWrite 0#u64), { Frame.pairStore 0#u64 with identity := 8#u32 }) ∧
      desc.Once.discard (suspendedWrite 0#u64) { Frame.pairStore 0#u64 with identity := 8#u32 } =
        ok (.Err (.Foreign, suspendedWrite 0#u64),
          { Frame.pairStore 0#u64 with identity := 8#u32 }) ∧
      ∃ after, desc.Once.discard (suspendedWrite 0#u64) (Frame.pairStore 0#u64) =
        ok (.Ok (), after) := by
  have hf : (suspendedWrite 0#u64).handle.store ≠
      ({ Frame.pairStore 0#u64 with identity := 8#u32 } : desc.Store).identity := by decide
  refine ⟨force_refused (view_foreign hf), discard_refused (view_foreign hf), ?_⟩
  have hwf : Wf (Frame.pairStore 0#u64) := rfl
  have hc : Current (Frame.pairStore 0#u64) (suspendedWrite 0#u64).handle := ⟨rfl, rfl⟩
  obtain ⟨after, hd, -, -⟩ := discard_ok hwf hc rfl (by simp [suspendedWrite]; scalar_tac)
    (by simp [Frame.pairStore]; scalar_tac)
  exact ⟨after, hd⟩

/-! ## Leases move forward -/

/-- No lease of `before` is ahead of the lease of `after` at the same key, and the identity is
the same. -/
def LeaseLe (before after : desc.Store) : Prop :=
  after.identity = before.identity ∧
    ∀ (k : ℕ) (x : Std.U64), before.leases.val[k]? = some x →
      ∃ y : Std.U64, after.leases.val[k]? = some y ∧ x.val ≤ y.val

theorem LeaseLe.refl (store : desc.Store) : LeaseLe store store :=
  ⟨rfl, fun _ x hx => ⟨x, hx, le_rfl⟩⟩

theorem LeaseLe.trans {a b c : desc.Store} (h : LeaseLe a b) (h' : LeaseLe b c) : LeaseLe a c := by
  refine ⟨h'.1.trans h.1, fun k x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := h.2 k x hx
  obtain ⟨z, hz, hyz⟩ := h'.2 k y hy
  exact ⟨z, hz, hxy.trans hyz⟩

/-- The lease of `handle` is behind the store's lease at its key: the store took a later
generation, so the handle cannot become current again. -/
def Consumed (store : desc.Store) (handle : desc.Handle) : Prop :=
  handle.store = store.identity ∧
    ∃ x : Std.U64, store.leases.val[handle.key.val]? = some x ∧ handle.lease.val < x.val

theorem Consumed.mono {a b : desc.Store} {handle : desc.Handle} (h : Consumed a handle)
    (hle : LeaseLe a b) : Consumed b handle := by
  obtain ⟨hid, x, hx, hlt⟩ := h
  obtain ⟨y, hy, hxy⟩ := hle.2 _ x hx
  exact ⟨hid.trans hle.1.symm, y, hy, by omega⟩

theorem Consumed.stale {store : desc.Store} {handle : desc.Handle} (h : Consumed store handle) :
    desc.Store.view store handle = ok (.Err .Stale) := by
  obtain ⟨hid, x, hx, hlt⟩ := h
  refine view_stale hid ?_
  rw [hx]
  intro e
  have := UScalar.val_eq_of_eq (Option.some.inj e)
  omega

theorem Consumed.not_current {store : desc.Store} {handle : desc.Handle}
    (h : Consumed store handle) : ¬ Current store handle := by
  intro hc
  obtain ⟨-, x, hx, hlt⟩ := h
  rw [hc.lease] at hx
  cases hx
  omega

/-- The store refuses both ports of a consumed suspension with `Stale` and changes nothing. -/
theorem consumed_refuses {store : desc.Store} {once : desc.Once}
    (h : Consumed store once.handle) :
    desc.Once.force once store = ok (.Err (.Stale, once), store) ∧
      desc.Once.discard once store = ok (.Err (.Stale, once), store) :=
  ⟨force_refused h.stale, discard_refused h.stale⟩

/-- Setting the lease of a current handle to its successor moves no lease back. -/
theorem leaseLe_succ {store after : desc.Store} {handle : desc.Handle} {next : Std.U64}
    (hc : Current store handle) (hn : next.val = handle.lease.val + 1)
    (hid : after.identity = store.identity)
    (hl : after.leases = store.leases.set handle.key next) : LeaseLe store after := by
  refine ⟨hid, fun k x hx => ?_⟩
  rw [hl, vec_set_val]
  by_cases hk : k = handle.key.val
  · subst hk
    rw [hc.lease] at hx
    cases hx
    exact ⟨next, List.getElem?_set_self hc.key, by omega⟩
  · exact ⟨x, by rw [List.getElem?_set_ne (Ne.symm hk)]; exact hx, le_rfl⟩

/-- The successor lease consumes the handle it replaced. -/
theorem consumed_succ {store after : desc.Store} {handle : desc.Handle} {next : Std.U64}
    (hc : Current store handle) (hn : next.val = handle.lease.val + 1)
    (hid : after.identity = store.identity)
    (hl : after.leases = store.leases.set handle.key next) : Consumed after handle :=
  ⟨hc.identity.trans hid.symm, next, by rw [hl, vec_set_val, List.getElem?_set_self hc.key],
    by omega⟩

theorem advance_lease {store : desc.Store} {handle : desc.Handle} {r} {after : desc.Store}
    (hwf : Wf store) (h : desc.Store.advance store handle = ok (r, after)) : LeaseLe store after := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err _ =>
    rw [advance_refused hv] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .refl _
  | Ok state =>
    rcases advance_inv hwf hv h with ⟨-, rfl, -⟩ | ⟨next, hn, -, rfl⟩
    · exact .refl _
    · exact leaseLe_succ (view_ok hwf hv).1 hn rfl rfl

theorem run_lease {store : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle : desc.Handle} {r} {after : desc.Store} (hwf : Wf store)
    (h : desc.Store.run store program handle env = ok (r, after)) : LeaseLe store after := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err _ =>
    rw [run_refused program env hv] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .refl _
  | Ok state =>
    rcases run_inv hwf hv h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨o, v, stored, next, hn, -, -, -, rfl⟩
    · exact .refl _
    · exact .refl _
    · exact leaseLe_succ (view_ok hwf hv).1 hn rfl rfl

theorem close_lease {store : desc.Store} {handle : desc.Handle} {r} {after : desc.Store}
    (hwf : Wf store) (h : desc.Store.close store handle = ok (r, after)) : LeaseLe store after := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err _ =>
    rw [close_refused hv] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .refl _
  | Ok state =>
    rcases close_inv hwf hv h with ⟨-, rfl, -⟩ | ⟨next, v, hn, -, -, rfl⟩
    · exact .refl _
    · exact leaseLe_succ (view_ok hwf hv).1 hn rfl rfl

theorem suspend_lease {store : desc.Store} {program : desc.Program} {handle : desc.Handle}
    {env : alloc.vec.Vec Bool} {r} {after : desc.Store} (hwf : Wf store)
    (h : desc.Once.suspend store program handle env = ok (r, after)) : LeaseLe store after := by
  by_cases hlen : env.val.length = program.arity.val
  · have heq : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
    cases ha : desc.Store.advance store handle with
    | ok p =>
      obtain ⟨ra, a⟩ := p
      have hle := advance_lease hwf ha
      cases ra with
      | Ok renewed =>
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch] at h
        obtain ⟨-, rfl⟩ := h
        exact hle
      | Err _ =>
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from] at h
        obtain ⟨-, rfl⟩ := h
        exact hle
    | fail _ => simp [desc.Once.suspend, heq, ha] at h
    | div => simp [desc.Once.suspend, heq, ha] at h
  · rw [suspend_env hlen] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact .refl _

/-- No command moves a lease back. -/
theorem step_lease {command : Command} {holding holding' : Holding} {reply : Reply}
    {store after : desc.Store} (hwf : Wf store)
    (h : step command holding store = ok ((reply, holding'), after)) : LeaseLe store after := by
  cases command <;> cases holding <;> simp only [step] at h
  case run.handle program env held =>
    obtain ⟨r, hr, -⟩ := post_ok h
    exact run_lease hwf hr
  case close.handle held =>
    obtain ⟨r, hr, -⟩ := post_ok h
    exact close_lease hwf hr
  case advance.handle held =>
    obtain ⟨r, hr, -⟩ := post_ok h
    exact advance_lease hwf hr
  case suspend.handle program env held =>
    obtain ⟨r, hr, -⟩ := post_ok h
    exact suspend_lease hwf hr
  case force.suspended once =>
    obtain ⟨r, hr, -⟩ := post_ok h
    obtain ⟨r', hr', -⟩ := force_run hr
    exact run_lease hwf hr'
  case discard.suspended once =>
    obtain ⟨r, hr, -⟩ := post_ok h
    obtain ⟨r', hr', -⟩ := discard_close hr
    exact close_lease hwf hr'
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .refl _

/-- No schedule moves a lease back. -/
theorem exec_lease {n : ℕ} :
    ∀ (s : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block), Wf store →
      exec s holdings store = ok ((replies, log, final), after) → LeaseLe store after
  | [], _, _, _, _, _, _, _, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .refl _
  | (i, command) :: rest, holdings, final, store, after, replies, log, hwf, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, -, -⟩ := exec_cons_ok h
    obtain ⟨δ, -, hr, -⟩ := step_local command (holdings i) store _ _ hwf h1
    exact (step_lease hwf h1).trans
      (exec_lease rest _ final middle after replies' log' (hr.wf hwf) h2)

/-! ## One accepted entry -/

/-- An accepted entry reply: an accepted force or an accepted discard. -/
def isEntry : Reply → Bool
  | .force (.Ok _) => true
  | .discard (.Ok _) => true
  | _ => false

/-- An accepted suspend reply: it creates a generation. -/
def isCreate : Reply → Bool
  | .suspend (.Ok _) => true
  | _ => false

/-- A reply of a handle port that leaves a handle, with its events on the slot `slot`: an
accepted run appends the trace of its outcome, returns a handle exactly when the outcome keeps
a resource, and its outcome is visible on the slot state (no close, and a fault exactly when
no resource returns); an accepted close appends the close of the slot state; an accepted
advance, a refusal or a mismatch appends nothing. -/
def HandleReply (slot : Option desc.State) : Reply → List desc.Event → Prop
  | .run (.Ok entered), events =>
    events = entered.1.trace.val ∧ entered.2.isSome = entered.1.resource.isSome ∧
      ∃ state, slot = some state ∧ Visible state.live entered.1
  | .close (.Ok _), events =>
    ∃ state, slot = some state ∧ events = [.Close state.key (alloc.vec.Vec.len state.prefix)]
  | .advance (.Ok _), events => events = []
  | .run (.Err _), events => events = []
  | .close (.Err _), events => events = []
  | .advance (.Err _), events => events = []
  | .suspend (.Err _), events => events = []
  | .mismatch, events => events = []
  | _, _ => False

/-- A reply of a command that keeps the suspension `once`: a mismatch, or a refused force or
discard that returns `once`. -/
def WaitReply (once : desc.Once) (reply : Reply) : Prop :=
  reply = .mismatch ∨ ∃ e, reply = .force (.Err (e, once)) ∨ reply = .discard (.Err (e, once))

/-- The holding after a handle step from `held`, as the reply fixes it. -/
def KeepAfter (held : desc.Handle) : Reply → Holding → Prop
  | .run r, after => after = Holding.ofRun held r
  | .close _, after => after = .handle held
  | .advance r, after => after = Holding.ofAdvance held r
  | .suspend r, after => after = Holding.ofSuspend held r
  | .mismatch, after => after = .handle held
  | _, _ => False

/-- The holding after an accepted entry of `once`, as the reply fixes it. -/
def EnterAfter (once : desc.Once) : Reply → Holding → Prop
  | .force r, after => after = Holding.ofForce once r
  | .discard r, after => after = Holding.ofDiscard once r
  | _, _ => False

/-- The entry events of a suspension on the state of its slot: the body's run trace for a
force, one close for a discard. -/
def EntryEvents (once : desc.Once) (state : desc.State) (events : List desc.Event) : Prop :=
  (∃ o, desc.run_admitted once.program (alloc.vec.Vec.deref once.env) state = ok o ∧
      events = o.trace.val) ∨
    events = [.Close state.key (alloc.vec.Vec.len state.prefix)]

/-- The entry events of the reply kind: an accepted force appends the body's run trace on the
state of the slot, and its reply carries that run's outcome; an accepted discard appends one
close. -/
def ReplyEvents (once : desc.Once) (state : desc.State) : Reply → List desc.Event → Prop
  | .force (.Ok entered), events => ∃ o, desc.run_admitted once.program
      (alloc.vec.Vec.deref once.env) state = ok o ∧ events = o.trace.val ∧ entered.1 = o ∧
      entered.2.isSome = o.resource.isSome
  | .discard (.Ok _), events => events = [.Close state.key (alloc.vec.Vec.len state.prefix)]
  | _, _ => False

/-- One command on a live suspension: it is not an entry, and it keeps the suspension and the
store; or it is an accepted entry that appends the entry events and consumes the lease. -/
theorem step_suspended {command : Command} {once : desc.Once} {holding : Holding}
    {reply : Reply} {store after : desc.Store} {state : desc.State} (hwf : Wf store)
    (hv : desc.Store.view store once.handle = ok (.Ok state))
    (h : step command (.suspended once) store = ok ((reply, holding), after)) :
    (isEntry reply = false ∧ holding = .suspended once ∧ after = store) ∨
    (isEntry reply = true ∧ EntryEvents once state (appended store after) ∧
      Consumed after once.handle) := by
  have hc := (view_ok hwf hv).1
  cases command <;> simp only [step] at h
  case force =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨r', hr', rfl⟩ := force_run hr
    rcases run_inv hwf hv hr' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨o, v, stored, next, hn, ho, hvv, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, .inl ⟨o, ho, appended_eq hvv⟩, consumed_succ hc hn rfl rfl⟩
  case discard =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨r', hr', rfl⟩ := discard_close hr
    rcases close_inv hwf hv hr' with ⟨rfl, rfl, -⟩ | ⟨next, v, hn, hvv, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨rfl, .inr (appended_eq hvv), consumed_succ hc hn rfl rfl⟩
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact .inl ⟨rfl, rfl, rfl⟩

/-- An accepted entry on a live suspension appends the entry events of its reply kind. -/
theorem step_suspended_events {command : Command} {once : desc.Once} {holding : Holding}
    {reply : Reply} {store after : desc.Store} {state : desc.State} (hwf : Wf store)
    (hv : desc.Store.view store once.handle = ok (.Ok state))
    (h : step command (.suspended once) store = ok ((reply, holding), after))
    (he : isEntry reply = true) : ReplyEvents once state reply (appended store after) := by
  cases command <;> simp only [step] at h
  case force =>
    obtain ⟨r, hr, hy⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    obtain ⟨r', hr', rfl⟩ := force_run hr
    rcases run_inv hwf hv hr' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ |
      ⟨o, v, stored, next, hn, ho, hvv, rfl, rfl⟩
    · cases he
    · cases he
    · exact ⟨o, ho, appended_eq hvv, rfl, by simp⟩
  case discard =>
    obtain ⟨r, hr, hy⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    obtain ⟨r', hr', rfl⟩ := discard_close hr
    rcases close_inv hwf hv hr' with ⟨rfl, rfl, -⟩ | ⟨next, v, hn, hvv, rfl, rfl⟩
    · cases he
    · exact appended_eq hvv
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1] at he
    cases he

/-- A command on a consumed suspension is not an entry and changes nothing. -/
theorem step_consumed {command : Command} {once : desc.Once} {holding : Holding}
    {reply : Reply} {store after : desc.Store} (hc : Consumed store once.handle)
    (h : step command (.suspended once) store = ok ((reply, holding), after)) :
    isEntry reply = false ∧ holding = .suspended once ∧ after = store := by
  cases command <;> simp only [step] at h
  case force =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [(consumed_refuses hc).1] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
    exact ⟨rfl, rfl, rfl⟩
  case discard =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [(consumed_refuses hc).2] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
    exact ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

/-- An accepted entry consumes the suspension. -/
theorem step_entry_consumes {command : Command} {once : desc.Once} {holding : Holding}
    {reply : Reply} {store after : desc.Store} (hwf : Wf store)
    (h : step command (.suspended once) store = ok ((reply, holding), after))
    (he : isEntry reply = true) : Consumed after once.handle := by
  obtain ⟨view, hv⟩ := view_total once.handle hwf
  cases view with
  | Err e =>
    obtain ⟨rfl, -⟩ := step_refused (holding := .suspended once) hv h
    cases command <;> simp only [step] at h
    case force =>
      obtain ⟨r, hr, hy⟩ := post_ok h
      rw [force_refused hv] at hr
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok.inj hr)
      simp only [Prod.mk.injEq] at hy
      rw [hy.1] at he
      cases he
    case discard =>
      obtain ⟨r, hr, hy⟩ := post_ok h
      rw [discard_refused hv] at hr
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok.inj hr)
      simp only [Prod.mk.injEq] at hy
      rw [hy.1] at he
      cases he
    all_goals
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1.1] at he
      cases he
  | Ok state =>
    rcases step_suspended hwf hv h with ⟨hne, -, -⟩ | ⟨-, -, hc⟩
    · rw [hne] at he
      cases he
    · exact hc

/-- After an accepted entry of a suspension, the rest of the schedule never enters it again:
at every later prefix the lease is consumed, both ports refuse with `Stale` and change
nothing, and no command on the suspension is an entry. -/
theorem entry_tail {n : ℕ} {once : desc.Once} {command : Command} {holding : Holding}
    {reply : Reply} {store middle after : desc.Store} {post : Schedule n}
    {holdings final : Fin n → Holding} {replies : List (Fin n × Reply)} {log : List Block}
    (hwf : Wf store) (h1 : step command (.suspended once) store = ok ((reply, holding), middle))
    (he : isEntry reply = true)
    (h2 : exec post holdings middle = ok ((replies, log, final), after)) :
    Consumed middle once.handle ∧ Consumed after once.handle ∧
      ∀ mid rest, post = mid ++ rest →
        ∃ R L H M, exec mid holdings middle = ok ((R, L, H), M) ∧ Consumed M once.handle ∧
          desc.Once.force once M = ok (.Err (.Stale, once), M) ∧
          desc.Once.discard once M = ok (.Err (.Stale, once), M) ∧
          ∀ d r h N, step d (.suspended once) M = ok ((r, h), N) → isEntry r = false := by
  have hc := step_entry_consumes hwf h1 he
  obtain ⟨δ, -, hδ, -⟩ := step_local command (.suspended once) store _ _ hwf h1
  have hwf' := hδ.wf hwf
  refine ⟨hc, hc.mono (exec_lease post holdings final middle after replies log hwf' h2),
    fun mid rest hpost => ?_⟩
  subst hpost
  obtain ⟨R, L, H, M, R2, L2, hm, -, -, -⟩ := exec_append_ok mid rest holdings final middle after
    replies log h2
  have hcM := hc.mono (exec_lease mid holdings H middle M R L hwf' hm)
  exact ⟨R, L, H, M, hm, hcM, (consumed_refuses hcM).1, (consumed_refuses hcM).2,
    fun d r h N hs => (step_consumed hcM hs).1⟩

/-- One accepted entry at every prefix. Split an accepted schedule at a command on claim `i`.
If the claim holds a suspension there and the command is an accepted entry, the entry consumes
the lease. At every later prefix both ports of the same suspension refuse with `Stale` and
change nothing, and no command on it is an entry. The proof is its own induction on the
prefix. -/
theorem exec_entry_once {n : ℕ} :
    ∀ (pre post : Schedule n) (i : Fin n) (command : Command) (initial final : Fin n → Holding)
      (start after : desc.Store) (replies : List (Fin n × Reply)) (log : List Block), Wf start →
      exec (pre ++ (i, command) :: post) initial start = ok ((replies, log, final), after) →
      ∃ R L H M reply holding N, exec pre initial start = ok ((R, L, H), M) ∧
        step command (H i) M = ok ((reply, holding), N) ∧
        ∀ once, H i = .suspended once → isEntry reply = true →
          Consumed N once.handle ∧ Consumed after once.handle ∧
          ∀ mid rest, post = mid ++ rest →
            ∃ R' L' H' M', exec mid (Function.update H i holding) N = ok ((R', L', H'), M') ∧
              Consumed M' once.handle ∧
              desc.Once.force once M' = ok (.Err (.Stale, once), M') ∧
              desc.Once.discard once M' = ok (.Err (.Stale, once), M') ∧
              ∀ d r h N', step d (.suspended once) M' = ok ((r, h), N') → isEntry r = false
  | [], post, i, command, initial, final, start, after, replies, log, hwf, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, -, -⟩ := exec_cons_ok h
    refine ⟨[], [], initial, start, reply, holding, middle, rfl, h1, fun once hi he => ?_⟩
    rw [hi] at h1
    exact entry_tail hwf h1 he h2
  | (j, c) :: pre, post, i, command, initial, final, start, after, replies, log, hwf, h => by
    obtain ⟨r0, h0, m0, replies', log', e1, e2, -, -⟩ := exec_cons_ok h
    obtain ⟨δ, -, hδ, -⟩ := step_local c (initial j) start _ _ hwf e1
    obtain ⟨R, L, H, M, reply, holding, N, hp, hs, hk⟩ :=
      exec_entry_once pre post i command _ final m0 after replies' log' (hδ.wf hwf) e2
    exact ⟨_, _, H, M, reply, holding, N, exec_cons_of e1 hp, hs, hk⟩

/-! ## Sealed events -/

theorem keyEvents_cons_self (log : List Block) (key : Std.Usize) (events : List desc.Event) :
    keyEvents ((key, events) :: log) key = events ++ keyEvents log key := by
  simp [keyEvents, project]

theorem keyEvents_cons_ne (log : List Block) {key key' : Std.Usize} (events : List desc.Event)
    (h : key ≠ key') : keyEvents ((key, events) :: log) key' = keyEvents log key' := by
  simp [keyEvents, project, h]

/-- Sealed events at generated code. Let claim `i` hold a live suspension whose slot holds
`state`, with distinct keys for all claims. Then either the suspension stays held and live with
the same state and nothing is appended at its key, or the schedule splits at an accepted entry
of claim `i`: before it, nothing is appended at the key and the slot keeps `state`; the entry
appends the entry events in a block of its own key. -/
theorem exec_sealed {n : ℕ} {i : Fin n} {once : desc.Once} {state : desc.State} :
    ∀ (post : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block), Wf M →
      Function.Injective (fun j => (H j).key) → H i = .suspended once →
      desc.Store.view M once.handle = ok (.Ok state) →
      exec post H M = ok ((replies, log, final), after) →
      (final i = .suspended once ∧ keyEvents log once.handle.key = [] ∧
        desc.Store.view after once.handle = ok (.Ok state)) ∨
      (∃ mid c rest R1 L1 H1 M1 reply holding N R2 L2,
        post = mid ++ (i, c) :: rest ∧ exec mid H M = ok ((R1, L1, H1), M1) ∧
        H1 i = .suspended once ∧ keyEvents L1 once.handle.key = [] ∧
        desc.Store.view M1 once.handle = ok (.Ok state) ∧
        step c (.suspended once) M1 = ok ((reply, holding), N) ∧ isEntry reply = true ∧
        EntryEvents once state (appended M1 N) ∧
        exec rest (Function.update H1 i holding) N = ok ((R2, L2, final), after) ∧
        log = L1 ++ (once.handle.key, appended M1 N) :: L2)
  | [], H, final, M, after, replies, log, _, _, hi, hv, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := h
    exact .inl ⟨hi, by simp [keyEvents, project], hv⟩
  | (j, c) :: rest, H, final, M, after, replies, log, hwf, hinj, hi, hv, h => by
    obtain ⟨r, hj, N, replies', log', h1, h2, -, rfl⟩ := exec_cons_ok h
    obtain ⟨δ, hδk, hδ, -⟩ := step_local c (H j) M _ _ hwf h1
    have hwf' := hδ.wf hwf
    have hkeys : (fun k => (Function.update H j hj k).key) = fun k => (H k).key := by
      funext k
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self]
        exact step_key hwf h1
      · rw [Function.update_of_ne hk]
    have hinj' : Function.Injective (fun k => (Function.update H j hj k).key) := by
      rw [hkeys]
      exact hinj
    by_cases hji : j = i
    · subst hji
      have hk : (H j).key = once.handle.key := by rw [hi]; rfl
      have h1s : step c (.suspended once) M = ok ((r, hj), N) := by rw [← hi]; exact h1
      rcases step_suspended hwf hv h1s with ⟨-, rfl, hNM⟩ | ⟨he, hev, -⟩
      · subst N
        have hu : Function.update H j (.suspended once) = H := by
          rw [← hi]
          exact Function.update_eq_self j H
        rw [hu] at h2
        rcases exec_sealed rest H final M after replies' log' hwf hinj hi hv h2 with
          ⟨hf, hl, hv'⟩ |
          ⟨mid, c', rest', R1, L1, H1, M1, reply, holding, N', R2, L2, rfl, hm, hi1, hl1, hv1,
            hs, he', hev', hr, rfl⟩
        · refine .inl ⟨hf, ?_, hv'⟩
          rw [hk, keyEvents_cons_self, appended_self, hl]
          rfl
        · have hm' : exec mid (Function.update H j (.suspended once)) M = ok ((R1, L1, H1), M1) := by
            rw [hu]
            exact hm
          refine .inr ⟨(j, c) :: mid, c', rest', _, _, H1, M1, reply, holding, N', R2, L2, rfl,
            exec_cons_of h1 hm', hi1, ?_, hv1, hs, he', hev', hr, rfl⟩
          rw [hk, keyEvents_cons_self, appended_self, hl1]
          rfl
      · refine .inr ⟨[], c, rest, [], [], H, M, r, hj, N, replies', log', rfl, rfl, hi,
          by simp [keyEvents, project], hv, h1s, he, hev, h2, by rw [hk]; rfl⟩
    · have hne : (H j).key ≠ once.handle.key := fun e =>
        hji (hinj (show (H j).key = (H i).key by rw [e, hi]; rfl))
      have hag : Agree M N once.handle.key := hδ.agree (by rw [hδk]; exact usize_val_ne hne)
      have hv' : desc.Store.view N once.handle = ok (.Ok state) :=
        (view_congr hwf hwf' hag).trans hv
      have hi' : Function.update H j hj i = .suspended once := by
        rw [Function.update_of_ne (Ne.symm hji)]
        exact hi
      rcases exec_sealed rest _ final N after replies' log' hwf' hinj' hi' hv' h2 with
        ⟨hf, hl, hv''⟩ |
        ⟨mid, c', rest', R1, L1, H1, M1, reply, holding, N', R2, L2, rfl, hm, hi1, hl1, hv1,
          hs, he', hev', hr, rfl⟩
      · exact .inl ⟨hf, by rw [keyEvents_cons_ne _ _ hne, hl], hv''⟩
      · exact .inr ⟨(j, c) :: mid, c', rest', _, _, H1, M1, reply, holding, N', R2, L2, rfl,
          exec_cons_of h1 hm, hi1, by rw [keyEvents_cons_ne _ _ hne, hl1], hv1, hs, he', hev',
          hr, rfl⟩

/-- Sealed, on a keyed log and its final store: for a live suspension whose slot holds
`state` at the start of the log, either its key has no events and it is still live with the
same state, or the events of its key begin with its entry events and its lease is consumed. -/
def Sealed (once : desc.Once) (state : desc.State) (log : List Block) (after : desc.Store) :
    Prop :=
  (keyEvents log once.handle.key = [] ∧ desc.Store.view after once.handle = ok (.Ok state)) ∨
  (∃ events rest, EntryEvents once state events ∧
    keyEvents log once.handle.key = events ++ rest ∧ Consumed after once.handle)

/-- Every live suspension that a schedule holds at its start is sealed in the schedule's
keyed log. -/
theorem exec_sealed_log {n : ℕ} {post : Schedule n} {H final : Fin n → Holding}
    {M after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block} {i : Fin n}
    {once : desc.Once} {state : desc.State} (hwf : Wf M)
    (hinj : Function.Injective (fun j => (H j).key)) (hi : H i = .suspended once)
    (hv : desc.Store.view M once.handle = ok (.Ok state))
    (h : exec post H M = ok ((replies, log, final), after)) : Sealed once state log after := by
  rcases exec_sealed post H final M after replies log hwf hinj hi hv h with ⟨-, hl, hv'⟩ |
    ⟨mid, c, rest, R1, L1, H1, M1, reply, holding, N, R2, L2, -, hm, -, hl1, hv1, hs, he, hev,
      hr, rfl⟩
  · exact .inl ⟨hl, hv'⟩
  · have hwf1 := (trace_eq_flatten mid H H1 M M1 R1 L1 hwf hm).1
    obtain ⟨δ, -, hδ, -⟩ := step_local c (.suspended once) M1 _ _ hwf1 hs
    have hc := step_entry_consumes hwf1 hs he
    have hcA := hc.mono (exec_lease rest _ final N after R2 L2 (hδ.wf hwf1) hr)
    refine .inr ⟨appended M1 N, keyEvents L2 once.handle.key, hev, ?_, hcA⟩
    rw [keyEvents_append, hl1, keyEvents_cons_self]
    rfl

/-- Sealed events at every split of an accepted schedule: every live suspension held after a
prefix, including one that the prefix built, is sealed in the rest of the keyed log. -/
theorem exec_sealed_at {n : ℕ} {pre post : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hwf : Wf start) (hinj : Function.Injective fun i => (initial i).key)
    (h : exec (pre ++ post) initial start = ok ((replies, log, final), after)) :
    ∃ R L1 H M L2, exec pre initial start = ok ((R, L1, H), M) ∧ log = L1 ++ L2 ∧
      ∀ i once state, H i = .suspended once →
        desc.Store.view M once.handle = ok (.Ok state) → Sealed once state L2 after := by
  obtain ⟨R1, L1, H, M, R2, L2, h1, h2, -, rfl⟩ :=
    exec_append_ok pre post initial final start after replies log h
  have hwfM := (trace_eq_flatten pre initial H start M R1 L1 hwf h1).1
  have hk := exec_keys pre initial H start M R1 L1 hwf h1
  have hinjH : Function.Injective fun i => (H i).key := by
    intro a b e
    apply hinj
    simp only at e ⊢
    rw [← hk a, ← hk b]
    exact e
  exact ⟨R1, L1, H, M, L2, h1, rfl, fun i once state hi hv => exec_sealed_log hwfM hinjH hi hv h2⟩

/-! ## Live suspensions -/

/-- Every suspension that a family of holdings keeps views live. -/
def SuspensionsLive {n : ℕ} (store : desc.Store) (holdings : Fin n → Holding) : Prop :=
  ∀ i once, holdings i = .suspended once →
    ∃ state, desc.Store.view store once.handle = ok (.Ok state)

theorem force_err {once : desc.Once} {x : desc.Refusal × desc.Once} {store after : desc.Store}
    (hwf : Wf store) (h : desc.Once.force once store = ok (.Err x, after)) : after = store := by
  obtain ⟨r', hr', he⟩ := force_run h
  cases r' with
  | Ok _ => cases he
  | Err _ => exact run_err hwf hr'

theorem discard_err {once : desc.Once} {x : desc.Refusal × desc.Once} {store after : desc.Store}
    (hwf : Wf store) (h : desc.Once.discard once store = ok (.Err x, after)) : after = store := by
  obtain ⟨r', hr', he⟩ := discard_close h
  cases r' with
  | Ok _ => cases he
  | Err _ => exact close_err hwf hr'

/-- A command that leaves a suspension in the holding leaves it live: a suspend builds a live
one, a refused force or discard keeps the live one and the store. -/
theorem step_keeps_suspended {command : Command} {holding : Holding} {once : desc.Once}
    {reply : Reply} {store after : desc.Store} (hwf : Wf store)
    (h : step command holding store = ok ((reply, .suspended once), after))
    (hold : ∀ once', holding = .suspended once' →
      ∃ state, desc.Store.view store once'.handle = ok (.Ok state)) :
    ∃ state, desc.Store.view after once.handle = ok (.Ok state) := by
  cases command <;> cases holding <;> simp only [step] at h
  case run.handle program env held =>
    obtain ⟨r, -, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    unfold Holding.ofRun at e
    split at e <;> cases e
  case close.handle held =>
    obtain ⟨r, -, he⟩ := post_ok h
    cases (Prod.mk.inj he).2
  case advance.handle held =>
    obtain ⟨r, -, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    unfold Holding.ofAdvance at e
    split at e <;> cases e
  case suspend.handle program env held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    cases r with
    | Err _ => cases e
    | Ok once' =>
      cases e
      obtain ⟨view, hv⟩ := view_total held hwf
      cases view with
      | Err _ =>
        by_cases hlen : env.val.length = program.arity.val
        · rw [suspend_refused hlen hv] at hr
          cases hr
        · rw [suspend_env hlen] at hr
          cases hr
      | Ok state =>
        rcases suspend_live hwf hv hr with ⟨_, he', -⟩ | ⟨o, he', hv', -⟩
        · cases he'
        · cases he'
          exact ⟨state, hv'⟩
  case force.suspended once0 =>
    obtain ⟨r, hr, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    cases r with
    | Ok p =>
      obtain ⟨o, (_ | renewed)⟩ := p <;> cases e
    | Err x =>
      cases e
      rw [force_err hwf hr]
      exact hold _ rfl
  case discard.suspended once0 =>
    obtain ⟨r, hr, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    cases r with
    | Ok _ => cases e
    | Err x =>
      cases e
      rw [discard_err hwf hr]
      exact hold _ rfl
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, e⟩, rfl⟩ := h
    cases e <;> exact hold _ rfl

/-- Every accepted schedule keeps its suspensions live. -/
theorem exec_suspended_live {n : ℕ} :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block), Wf M →
      Function.Injective (fun j => (H j).key) → SuspensionsLive M H →
      exec s H M = ok ((replies, log, final), after) → SuspensionsLive after final
  | [], _, _, _, _, _, _, _, _, hl, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, -, rfl⟩, rfl⟩ := h
    exact hl
  | (j, c) :: rest, H, final, M, after, replies, log, hwf, hinj, hl, h => by
    obtain ⟨r, hj, N, replies', log', h1, h2, -, -⟩ := exec_cons_ok h
    obtain ⟨δ, hδk, hδ, -⟩ := step_local c (H j) M _ _ hwf h1
    have hwf' := hδ.wf hwf
    have hkeys : (fun k => (Function.update H j hj k).key) = fun k => (H k).key := by
      funext k
      by_cases hk : k = j
      · subst hk
        rw [Function.update_self]
        exact step_key hwf h1
      · rw [Function.update_of_ne hk]
    have hinj' : Function.Injective (fun k => (Function.update H j hj k).key) := by
      rw [hkeys]
      exact hinj
    refine exec_suspended_live rest _ final N after replies' log' hwf' hinj' ?_ h2
    intro k once hk
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self] at hk
      subst hk
      exact step_keeps_suspended hwf h1 (fun once' e => hl _ once' e)
    · rw [Function.update_of_ne hkj] at hk
      obtain ⟨st, hv⟩ := hl k once hk
      have hne : (H j).key ≠ once.handle.key := fun e =>
        hkj (hinj (show (H k).key = (H j).key by rw [e, hk]; rfl))
      exact ⟨st, (view_congr hwf hwf' (hδ.agree (by rw [hδk]; exact usize_val_ne hne))).trans hv⟩

/-! ## Ghost log with holdings -/

/-- One ghost block: the key, the holding before and after the command, the slot before it,
the reply, and the appended events. It extends the keyed `Block` of `exec`. -/
structure GBlock where
  key : Std.Usize
  before : Holding
  after : Holding
  slot : Option desc.State
  reply : Reply
  events : List desc.Event

/-- The keyed block of a ghost block. -/
def GBlock.block (b : GBlock) : Block := (b.key, b.events)

/-- `exec` with the ghost log. -/
def execG {n : ℕ} : Schedule n → (Fin n → Holding) → desc.Store →
    Result ((List (Fin n × Reply) × List GBlock × (Fin n → Holding)) × desc.Store)
  | [], holdings, store => ok (([], [], holdings), store)
  | (i, command) :: rest, holdings, store =>
    step command (holdings i) store >>= fun first =>
    execG rest (Function.update holdings i first.1.2) first.2 >>= fun later =>
    ok (((i, first.1.1) :: later.1.1,
      ⟨(holdings i).key, holdings i, first.1.2, store.resources.val[(holdings i).key.val]?,
        first.1.1, appended store first.2⟩ :: later.1.2.1, later.1.2.2), later.2)

theorem execG_cons_ok {n : ℕ} {i : Fin n} {command : Command} {rest : Schedule n}
    {holdings final : Fin n → Holding} {store after : desc.Store} {replies : List (Fin n × Reply)}
    {ghost : List GBlock}
    (h : execG ((i, command) :: rest) holdings store = ok ((replies, ghost, final), after)) :
    ∃ reply holding middle replies' ghost',
      step command (holdings i) store = ok ((reply, holding), middle) ∧
      execG rest (Function.update holdings i holding) middle =
        ok ((replies', ghost', final), after) ∧
      replies = (i, reply) :: replies' ∧
      ghost = ⟨(holdings i).key, holdings i, holding, store.resources.val[(holdings i).key.val]?,
        reply, appended store middle⟩ :: ghost' := by
  simp only [execG] at h
  cases hs : step command (holdings i) store with
  | ok p =>
    obtain ⟨⟨reply, holding⟩, middle⟩ := p
    rw [hs] at h
    simp only [bind_tc_ok] at h
    cases he : execG rest (Function.update holdings i holding) middle with
    | ok q =>
      obtain ⟨⟨replies', ghost', final'⟩, after'⟩ := q
      rw [he] at h
      simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨reply, holding, middle, replies', ghost', rfl, he, rfl, rfl⟩
    | fail _ => rw [he] at h; cases h
    | div => rw [he] at h; cases h
  | fail _ => rw [hs] at h; cases h
  | div => rw [hs] at h; cases h

theorem execG_cons_of {n : ℕ} {i : Fin n} {command : Command} {rest : Schedule n}
    {holdings final : Fin n → Holding} {store middle after : desc.Store} {reply : Reply}
    {holding : Holding} {replies : List (Fin n × Reply)} {ghost : List GBlock}
    (h1 : step command (holdings i) store = ok ((reply, holding), middle))
    (h2 : execG rest (Function.update holdings i holding) middle =
      ok ((replies, ghost, final), after)) :
    execG ((i, command) :: rest) holdings store =
      ok (((i, reply) :: replies,
        ⟨(holdings i).key, holdings i, holding, store.resources.val[(holdings i).key.val]?,
          reply, appended store middle⟩ :: ghost, final), after) := by
  simp only [execG, h1, h2, bind_tc_ok]

/-- Every accepted `exec` has the ghost log of `execG`, with the same replies, holdings and
store, and the keyed log is its projection. -/
theorem execG_of_exec {n : ℕ} :
    ∀ (s : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block),
      exec s holdings store = ok ((replies, log, final), after) →
      ∃ ghost, execG s holdings store = ok ((replies, ghost, final), after) ∧
        ghost.map GBlock.block = log
  | [], _, _, _, _, _, _, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨[], rfl, rfl⟩
  | (i, command) :: rest, holdings, final, store, after, replies, log, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, rfl, rfl⟩ := exec_cons_ok h
    obtain ⟨ghost, hg, rfl⟩ := execG_of_exec rest _ final middle after replies' log' h2
    refine ⟨⟨(holdings i).key, holdings i, holding, store.resources.val[(holdings i).key.val]?,
      reply, appended store middle⟩ :: ghost, ?_, rfl⟩
    simp only [execG, h1, hg, bind_tc_ok]

/-- The blocks of one key. -/
def projG (key : Std.Usize) (ghost : List GBlock) : List GBlock :=
  ghost.filter (fun b => decide (b.key = key))

theorem projG_snoc_self {ghost : List GBlock} {b : GBlock} {key : Std.Usize} (h : b.key = key) :
    projG key (ghost ++ [b]) = projG key ghost ++ [b] := by
  simp [projG, List.filter_append, h]

theorem projG_snoc_ne {ghost : List GBlock} {b : GBlock} {key : Std.Usize} (h : b.key ≠ key) :
    projG key (ghost ++ [b]) = projG key ghost := by
  simp [projG, List.filter_append, h]

/-! ## The life of a key -/

/-- The life of one key in a ghost log, from a mode to a mode. Mode `none`: the claim holds a
handle. Mode `some (once, state)`: the claim holds the live suspension `once`, and its slot
holds `state`. A suspend that creates a generation appends nothing. While the suspension
waits, every block of the key comes from that suspension, is no entry, appends nothing, and
sees `state`. A block from a handle to a handle is no accepted suspend, and a block that
creates a generation is the accepted suspend that returns it.
Its accepted entry is one block with the entry events on `state`, and the claim then holds a
handle. -/
inductive Stream : Option (desc.Once × desc.State) → List GBlock →
    Option (desc.Once × desc.State) → Prop
  | nil (m : Option (desc.Once × desc.State)) : Stream m [] m
  | keep {h h' : desc.Handle} {b : GBlock} {bs : List GBlock} {m : Option (desc.Once × desc.State)} :
      b.before = .handle h → b.after = .handle h' → isCreate b.reply = false →
      HandleReply b.slot b.reply b.events → KeepAfter h b.reply b.after → Stream none bs m →
      Stream none (b :: bs) m
  | create {h : desc.Handle} {once : desc.Once} {state : desc.State} {b : GBlock}
      {bs : List GBlock} {m : Option (desc.Once × desc.State)} :
      b.before = .handle h → b.after = .suspended once → b.slot = some state → b.events = [] →
      b.reply = .suspend (.Ok once) → once.handle.key = h.key → Stream (some (once, state)) bs m →
      Stream none (b :: bs) m
  | wait {once : desc.Once} {state : desc.State} {b : GBlock} {bs : List GBlock}
      {m : Option (desc.Once × desc.State)} :
      b.before = .suspended once → b.after = .suspended once → b.slot = some state →
      b.events = [] → WaitReply once b.reply → Stream (some (once, state)) bs m →
      Stream (some (once, state)) (b :: bs) m
  | enter {once : desc.Once} {state : desc.State} {h : desc.Handle} {b : GBlock}
      {bs : List GBlock} {m : Option (desc.Once × desc.State)} :
      b.before = .suspended once → b.after = .handle h → b.slot = some state →
      isEntry b.reply = true → ReplyEvents once state b.reply b.events →
      EnterAfter once b.reply b.after → Stream none bs m → Stream (some (once, state)) (b :: bs) m

theorem Stream.append {m0 m m' : Option (desc.Once × desc.State)} {l l' : List GBlock}
    (h : Stream m0 l m) (h' : Stream m l' m') : Stream m0 (l ++ l') m' := by
  induction h with
  | nil => exact h'
  | keep a b c d e _ ih => exact .keep a b c d e (ih h')
  | create a b c d e f _ ih => exact .create a b c d e f (ih h')
  | wait a b c d e _ ih => exact .wait a b c d e (ih h')
  | enter a b c d e f _ ih => exact .enter a b c d e f (ih h')

/-- The mode of an entry holding at the entry store. -/
def modeOf (start : desc.Store) : Holding → Option (desc.Once × desc.State)
  | .handle _ => none
  | .suspended once =>
    match desc.Store.view start once.handle with
    | ok (.Ok state) => some (once, state)
    | _ => none

/-- A holding agrees with a mode at a store. -/
def Rel (store : desc.Store) : Holding → Option (desc.Once × desc.State) → Prop
  | .handle _, m => m = none
  | .suspended once, m =>
    ∃ state, m = some (once, state) ∧ desc.Store.view store once.handle = ok (.Ok state)

theorem slot_of_view {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state)) :
    store.resources.val[handle.key.val]? = some state := by
  obtain ⟨hc, rfl, -⟩ := view_ok hwf hv
  simp only [slot]
  exact List.getElem?_eq_getElem (hc.slot_lt hwf)

theorem Rel.transport {store other : desc.Store} {holding : Holding}
    {m : Option (desc.Once × desc.State)} (hwf : Wf store) (hwf' : Wf other)
    (hag : Agree store other holding.key) (h : Rel store holding m) : Rel other holding m := by
  cases holding with
  | handle _ => exact h
  | suspended once =>
    obtain ⟨state, rfl, hv⟩ := h
    exact ⟨state, rfl, (view_congr hwf hwf' hag).trans hv⟩

/-- A command on a handle that leaves a suspension is an accepted suspend: it appends nothing,
the suspension is live, and the slot is unchanged. -/
theorem step_handle_suspends {command : Command} {held : desc.Handle} {once : desc.Once}
    {reply : Reply} {store after : desc.Store} (hwf : Wf store)
    (h : step command (.handle held) store = ok ((reply, .suspended once), after)) :
    ∃ state, desc.Store.view after once.handle = ok (.Ok state) ∧
      store.resources.val[held.key.val]? = some state ∧ appended store after = [] := by
  cases command <;> simp only [step] at h
  case run program env =>
    obtain ⟨r, -, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    unfold Holding.ofRun at e
    split at e <;> cases e
  case close =>
    obtain ⟨r, -, he⟩ := post_ok h
    cases (Prod.mk.inj he).2
  case advance =>
    obtain ⟨r, -, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    unfold Holding.ofAdvance at e
    split at e <;> cases e
  case suspend program env =>
    obtain ⟨r, hr, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    cases r with
    | Err _ => cases e
    | Ok once' =>
      cases e
      obtain ⟨view, hv⟩ := view_total held hwf
      cases view with
      | Err _ =>
        by_cases hlen : env.val.length = program.arity.val
        · rw [suspend_refused hlen hv] at hr
          cases hr
        · rw [suspend_env hlen] at hr
          cases hr
      | Ok state =>
        rcases suspend_live hwf hv hr with ⟨_, he', -⟩ | ⟨o, he', hv', happ⟩
        · cases he'
        · cases he'
          exact ⟨state, hv', slot_of_view hwf hv, happ⟩
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    cases h.1.2

/-- An accepted entry leaves a handle. -/
theorem entry_leaves_handle {command : Command} {once once' : desc.Once} {reply : Reply}
    {store after : desc.Store}
    (h : step command (.suspended once) store = ok ((reply, .suspended once'), after)) :
    isEntry reply = false := by
  cases command <;> simp only [step] at h
  case force =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    cases r with
    | Ok p =>
      obtain ⟨o, (_ | renewed)⟩ := p <;> cases e
    | Err _ => rfl
  case discard =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    cases r with
    | Ok _ => cases e
    | Err _ => rfl
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1]
    rfl

/-- A command on a handle that leaves a handle is no accepted suspend. -/
theorem step_handle_not_create {command : Command} {held h' : desc.Handle} {reply : Reply}
    {store after : desc.Store}
    (h : step command (.handle held) store = ok ((reply, .handle h'), after)) :
    isCreate reply = false := by
  cases command <;> simp only [step] at h
  case suspend program env =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    cases r with
    | Ok _ => cases e
    | Err _ => rfl
  case run program env =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    rfl
  case close =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    rfl
  case advance =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    rfl
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1]
    rfl

/-- A command on a handle that leaves a suspension is the accepted suspend that returns it. -/
theorem step_handle_suspend_reply {command : Command} {held : desc.Handle} {once : desc.Once}
    {reply : Reply} {store after : desc.Store}
    (h : step command (.handle held) store = ok ((reply, .suspended once), after)) :
    reply = .suspend (.Ok once) := by
  cases command <;> simp only [step] at h
  case run program env =>
    obtain ⟨r, -, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    unfold Holding.ofRun at e
    split at e <;> cases e
  case close =>
    obtain ⟨r, -, he⟩ := post_ok h
    cases (Prod.mk.inj he).2
  case advance =>
    obtain ⟨r, -, he⟩ := post_ok h
    have e := (Prod.mk.inj he).2
    unfold Holding.ofAdvance at e
    split at e <;> cases e
  case suspend program env =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    cases r with
    | Err _ => cases e
    | Ok _ => cases e; rfl
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    cases h.1.2

/-- A command on a handle that leaves a handle has a handle-port reply with its events. -/
theorem step_handle_reply {command : Command} {held h' : desc.Handle} {reply : Reply}
    {store after : desc.Store} (hwf : Wf store)
    (h : step command (.handle held) store = ok ((reply, .handle h'), after)) :
    HandleReply store.resources.val[held.key.val]? reply (appended store after) := by
  cases command <;> simp only [step] at h
  case run program env =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    cases r with
    | Ok _ =>
      obtain ⟨view, hv⟩ := view_total held hwf
      cases view with
      | Err _ => rw [run_refused program env hv] at hr; cases hr
      | Ok state =>
        rcases run_inv hwf hv hr with ⟨he', -, -⟩ | ⟨he', -, -⟩ |
          ⟨o, v, stored, next, -, ho, hvv, he', rfl⟩
        · cases he'
        · cases he'
        · cases he'
          exact ⟨appended_eq hvv, by simp, state, slot_of_view hwf hv, run_admitted_visible ho⟩
    | Err e => rw [run_err hwf hr]; exact appended_self store
  case close =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    cases r with
    | Ok _ =>
      obtain ⟨view, hv⟩ := view_total held hwf
      cases view with
      | Err _ => rw [close_refused hv] at hr; cases hr
      | Ok state =>
        rcases close_inv hwf hv hr with ⟨he', -, -⟩ | ⟨next, v, -, hvv, -, rfl⟩
        · cases he'
        · exact ⟨state, slot_of_view hwf hv, appended_eq hvv⟩
    | Err e => rw [close_err hwf hr]; exact appended_self store
  case advance =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    cases r with
    | Ok _ =>
      obtain ⟨view, hv⟩ := view_total held hwf
      cases view with
      | Err _ => rw [advance_refused hv] at hr; cases hr
      | Ok state =>
        rcases advance_live hwf hv hr with ⟨e', he', -⟩ | ⟨renewed, -, -, happ⟩
        · cases he'
        · exact happ
    | Err e => rw [advance_err hwf hr]; exact appended_self store
  case suspend program env =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    cases r with
    | Ok _ => cases e
    | Err e' => rw [suspend_err hwf hr]; exact appended_self store
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h
    exact appended_self _

/-- A command on a handle leaves the holding that its reply fixes. -/
theorem step_keep_after {command : Command} {held : desc.Handle} {reply : Reply}
    {holding : Holding} {store after : desc.Store}
    (h : step command (.handle held) store = ok ((reply, holding), after)) :
    KeepAfter held reply holding := by
  cases command <;> simp only [step] at h
  case run program env =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl
  case close =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl
  case advance =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl
  case suspend program env =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rfl
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    rfl

/-- A command that keeps a suspension has a wait reply: a mismatch, or a refused force or
discard that returns the suspension. -/
theorem step_wait_reply {command : Command} {once once' : desc.Once} {reply : Reply}
    {store after : desc.Store}
    (h : step command (.suspended once) store = ok ((reply, .suspended once'), after)) :
    WaitReply once reply := by
  cases command <;> simp only [step] at h
  case force =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    cases r with
    | Ok p => obtain ⟨o, (_ | renewed)⟩ := p <;> cases e
    | Err x =>
      obtain ⟨err, saved⟩ := x
      rw [force_saved hr]
      exact .inr ⟨err, .inl rfl⟩
  case discard =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨rfl, e⟩ := Prod.mk.inj he
    cases r with
    | Ok _ => cases e
    | Err x =>
      obtain ⟨err, saved⟩ := x
      rw [discard_saved hr]
      exact .inr ⟨err, .inr rfl⟩
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact .inl h.1.1.symm

/-- An accepted entry leaves the holding that its reply fixes. -/
theorem step_enter_after {command : Command} {once : desc.Once} {holding : Holding}
    {reply : Reply} {store after : desc.Store}
    (h : step command (.suspended once) store = ok ((reply, holding), after))
    (he : isEntry reply = true) : EnterAfter once reply holding := by
  cases command <;> simp only [step] at h
  case force =>
    obtain ⟨r, -, hy⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    rfl
  case discard =>
    obtain ⟨r, -, hy⟩ := post_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
    rfl
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1.1] at he
    cases he

/-- One command extends the life of its key by one block. -/
theorem step_stream {command : Command} {holding holding' : Holding} {reply : Reply}
    {store after : desc.Store} {m : Option (desc.Once × desc.State)} (key : Std.Usize)
    (hwf : Wf store) (hrel : Rel store holding m)
    (h : step command holding store = ok ((reply, holding'), after)) :
    ∃ m', Stream m [⟨key, holding, holding', store.resources.val[holding.key.val]?, reply,
      appended store after⟩] m' ∧ Rel after holding' m' := by
  cases holding with
  | handle held =>
    have hm : m = none := hrel
    subst hm
    cases holding' with
    | handle h' => exact ⟨none, .keep rfl rfl (step_handle_not_create h)
        (step_handle_reply hwf h) (step_keep_after h) (.nil none), rfl⟩
    | suspended once =>
      obtain ⟨state, hv, hs, happ⟩ := step_handle_suspends hwf h
      exact ⟨some (once, state), .create rfl rfl hs happ (step_handle_suspend_reply h)
        (step_key hwf h) (.nil _), state, rfl, hv⟩
  | suspended once =>
    obtain ⟨state, rfl, hv⟩ := hrel
    have hs : store.resources.val[(Holding.suspended once).key.val]? = some state :=
      slot_of_view hwf hv
    rcases step_suspended hwf hv h with ⟨-, rfl, hN⟩ | ⟨he, hev, -⟩
    · subst after
      exact ⟨some (once, state), .wait rfl rfl hs (appended_self store) (step_wait_reply h)
        (.nil _), state, rfl, hv⟩
    · cases holding' with
      | handle h' =>
        exact ⟨none, .enter rfl rfl hs he (step_suspended_events hwf hv h he)
          (step_enter_after h he) (.nil none), rfl⟩
      | suspended once' =>
        rw [entry_leaves_handle h] at he
        cases he

/-- The ghost invariant: every claim's key has a life from its entry mode to a mode that agrees
with its current holding. -/
theorem execG_stream {n : ℕ} {start : desc.Store} {initial : Fin n → Holding}
    (hinj : Function.Injective fun j => (initial j).key) :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (ghost acc : List GBlock), Wf M →
      (∀ j, (H j).key = (initial j).key) →
      (∀ j, ∃ m, Stream (modeOf start (initial j)) (projG (initial j).key acc) m ∧
        Rel M (H j) m) →
      execG s H M = ok ((replies, ghost, final), after) →
      ∀ j, ∃ m, Stream (modeOf start (initial j)) (projG (initial j).key (acc ++ ghost)) m ∧
        Rel after (final j) m
  | [], H, final, M, after, replies, ghost, acc, _, _, hinv, h => by
    simp only [execG, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := h
    simpa using hinv
  | (i, c) :: rest, H, final, M, after, replies, ghost, acc, hwf, hk, hinv, h => by
    obtain ⟨r, hi, N, replies', ghost', h1, h2, -, rfl⟩ := execG_cons_ok h
    obtain ⟨δ, hδk, hδ, -⟩ := step_local c (H i) M _ _ hwf h1
    have hwf' := hδ.wf hwf
    have hk' : ∀ j, (Function.update H i hi j).key = (initial j).key := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, step_key hwf h1, hk]
      · rw [Function.update_of_ne hj, hk]
    have hinv' : ∀ j, ∃ m, Stream (modeOf start (initial j)) (projG (initial j).key
        (acc ++ [⟨(H i).key, H i, hi, M.resources.val[(H i).key.val]?, r, appended M N⟩])) m ∧
        Rel N (Function.update H i hi j) m := by
      intro j
      by_cases hj : j = i
      · subst hj
        obtain ⟨m, hst, hrel⟩ := hinv j
        obtain ⟨m', hst', hrel'⟩ := step_stream (H j).key hwf hrel h1
        refine ⟨m', ?_, by rw [Function.update_self]; exact hrel'⟩
        rw [projG_snoc_self (hk j)]
        exact hst.append hst'
      · obtain ⟨m, hst, hrel⟩ := hinv j
        have hne : (H i).key ≠ (initial j).key := by
          rw [hk i]
          exact fun e => hj (hinj e).symm
        refine ⟨m, by rw [projG_snoc_ne hne]; exact hst, ?_⟩
        rw [Function.update_of_ne hj]
        refine hrel.transport hwf hwf' (hδ.agree ?_)
        rw [hδk, hk j]
        exact usize_val_ne hne
    have := execG_stream (start := start) hinj rest _ final N after replies' ghost' _ hwf' hk'
      hinv' h2
    simpa using this

/-- Every ghost block names the key of a claim. -/
theorem execG_keys {n : ℕ} :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (ghost : List GBlock), Wf M →
      execG s H M = ok ((replies, ghost, final), after) → ∀ b ∈ ghost, ∃ j, b.key = (H j).key
  | [], _, _, _, _, _, _, _, h => by
    simp only [execG, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    simp
  | (i, c) :: rest, H, final, M, after, replies, ghost, hwf, h => by
    obtain ⟨r, hi, N, replies', ghost', h1, h2, -, rfl⟩ := execG_cons_ok h
    obtain ⟨δ, -, hδ, -⟩ := step_local c (H i) M _ _ hwf h1
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨i, rfl⟩
    · obtain ⟨j, hj⟩ := execG_keys rest _ final N after replies' ghost' (hδ.wf hwf) h2 b hb
      refine ⟨j, hj.trans ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact step_key hwf h1
      · rw [Function.update_of_ne hji]

/-! ## Count of entries -/

/-- On a consumed suspension no later block is an entry. -/
theorem execG_no_reentry {n : ℕ} {once : desc.Once} :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (ghost : List GBlock), Wf M → Consumed M once.handle →
      execG s H M = ok ((replies, ghost, final), after) →
      ∀ b ∈ ghost, b.before = .suspended once → isEntry b.reply = false
  | [], _, _, _, _, _, _, _, _, h => by
    simp only [execG, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    simp
  | (i, c) :: rest, H, final, M, after, replies, ghost, hwf, hc, h => by
    obtain ⟨r, hi, N, replies', ghost', h1, h2, -, rfl⟩ := execG_cons_ok h
    obtain ⟨δ, -, hδ, -⟩ := step_local c (H i) M _ _ hwf h1
    intro b hb hbe
    rcases List.mem_cons.1 hb with rfl | hb
    · have hHi : H i = .suspended once := hbe
      rw [hHi] at h1
      exact (step_consumed hc h1).1
    · exact execG_no_reentry rest _ final N after replies' ghost' (hδ.wf hwf)
        (hc.mono (step_lease hwf h1)) h2 b hb hbe

/-- Count form of one entry: after an entry block of a suspension, no later block of the ghost
log is an entry of the same suspension. -/
theorem execG_entry_count {n : ℕ} {once : desc.Once} :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (ghost : List GBlock), Wf M →
      execG s H M = ok ((replies, ghost, final), after) →
      ∀ g1 b g2, ghost = g1 ++ b :: g2 → b.before = .suspended once → isEntry b.reply = true →
        ∀ b' ∈ g2, b'.before = .suspended once → isEntry b'.reply = false
  | [], _, _, _, _, _, _, _, h => by
    simp only [execG, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    intro g1 b g2 he
    simp at he
  | (i, c) :: rest, H, final, M, after, replies, ghost, hwf, h => by
    obtain ⟨r, hi, N, replies', ghost', h1, h2, -, rfl⟩ := execG_cons_ok h
    obtain ⟨δ, -, hδ, -⟩ := step_local c (H i) M _ _ hwf h1
    intro g1 b g2 hsplit hbe hent
    cases g1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      have hHi : H i = .suspended once := hbe
      rw [hHi] at h1
      exact execG_no_reentry rest _ final N after replies' _ (hδ.wf hwf)
        (step_entry_consumes hwf h1 hent) h2
    | cons x g1' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      exact execG_entry_count rest _ final N after replies' ghost' (hδ.wf hwf) h2 g1' b g2
        hsplit.2 hbe hent

/-- No ghost schedule moves a lease back. -/
theorem execG_lease {n : ℕ} :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (ghost : List GBlock), Wf M →
      execG s H M = ok ((replies, ghost, final), after) → LeaseLe M after
  | [], _, _, _, _, _, _, _, h => by
    simp only [execG, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .refl _
  | (i, c) :: rest, H, final, M, after, replies, ghost, hwf, h => by
    obtain ⟨r, hi, N, replies', ghost', h1, h2, -, -⟩ := execG_cons_ok h
    obtain ⟨δ, -, hδ, -⟩ := step_local c (H i) M _ _ hwf h1
    exact (step_lease hwf h1).trans (execG_lease rest _ final N after replies' ghost' (hδ.wf hwf) h2)

/-- Every ghost block names the slot of the holding it ran on. -/
theorem execG_keyed {n : ℕ} :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (ghost : List GBlock),
      execG s H M = ok ((replies, ghost, final), after) → ∀ b ∈ ghost, b.key = b.before.key
  | [], _, _, _, _, _, _, h => by
    simp only [execG, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    simp
  | (i, c) :: rest, H, final, M, after, replies, ghost, h => by
    obtain ⟨r, hi, N, replies', ghost', h1, h2, -, rfl⟩ := execG_cons_ok h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · exact execG_keyed rest _ final N after replies' ghost' h2 b hb

/-- Every accepted entry of a suspension in the ghost log leaves its lease consumed in the
final store. -/
theorem execG_entry_consumed {n : ℕ} :
    ∀ (s : Schedule n) (H final : Fin n → Holding) (M after : desc.Store)
      (replies : List (Fin n × Reply)) (ghost : List GBlock), Wf M →
      execG s H M = ok ((replies, ghost, final), after) →
      ∀ b ∈ ghost, ∀ once, b.before = .suspended once → isEntry b.reply = true →
        Consumed after once.handle
  | [], _, _, _, _, _, _, _, h => by
    simp only [execG, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    simp
  | (i, c) :: rest, H, final, M, after, replies, ghost, hwf, h => by
    obtain ⟨r, hi, N, replies', ghost', h1, h2, -, rfl⟩ := execG_cons_ok h
    obtain ⟨δ, -, hδ, -⟩ := step_local c (H i) M _ _ hwf h1
    intro b hb once hbe hent
    rcases List.mem_cons.1 hb with rfl | hb
    · have hHi : H i = .suspended once := hbe
      rw [hHi] at h1
      exact (step_entry_consumes hwf h1 hent).mono
        (execG_lease rest _ final N after replies' ghost' (hδ.wf hwf) h2)
    · exact execG_entry_consumed rest _ final N after replies' ghost' (hδ.wf hwf) h2 b hb once
        hbe hent

/-! ## Lawful roots -/

/-- No consumed lease becomes current again. -/
def NoRollback (before after : desc.Store) : Prop :=
  ∀ handle, Consumed before handle → Consumed after handle

/-- One accepted entry at a root boundary: no consumed lease returns, and no returned
suspension is consumed. With `consumed_refuses`, a suspension entered before or inside the root
is refused by both ports at every later store. -/
def EntryOnce (start after : desc.Store) (returned : List Holding) : Prop :=
  NoRollback start after ∧ ∀ once, Holding.suspended once ∈ returned → ¬ Consumed after once.handle

/-- At most one accepted entry per suspension on a ghost log: after an entry block of a
suspension, no later block is an entry of the same suspension. -/
def AtMostOnce (ghost : List GBlock) : Prop :=
  ∀ once g1 b g2, ghost = g1 ++ b :: g2 → b.before = .suspended once → isEntry b.reply = true →
    ∀ b' ∈ g2, b'.before = .suspended once → isEntry b'.reply = false

/-- A ghost log without an entry block meets `AtMostOnce`. -/
theorem AtMostOnce.of_no_entry {ghost : List GBlock} (h : ∀ b ∈ ghost, isEntry b.reply = false) :
    AtMostOnce ghost := by
  intro once g1 b g2 hs _ hent
  have hb := h b (by rw [hs]; simp)
  rw [hb] at hent
  cases hent

/-- The program laws that the store enforces, as one postcondition of a root over its entry
store, final store, ghost log, entry holdings and returned holdings:
- no silent drop: `NoAbandon` on the keyed log for the entry keys;
- one accepted entry: `EntryOnce`;
- every block names an entry key;
- sealed events: the blocks of each entry key form a `Stream` from its entry mode. Every
  generation, held at entry or created by a suspend, appends nothing until its accepted entry,
  which is one block with the entry events on the slot state. A generation that is still
  waiting at the end is returned, and the final store views it with its saved state; each entry
  key returns one holding that agrees with the end of its life;
- the returned holdings have distinct entry keys;
- at most one accepted entry per suspension on the ghost log: `AtMostOnce`;
- every block names the slot of the holding it ran on;
- every accepted entry of a suspension in the ghost log leaves its lease consumed in the
  final store;
- the events of the ghost log are exactly the events that the final store appended;
- no entry in the ghost log enters a suspension whose lease the entry store has consumed. -/
structure Lawful (start after : desc.Store) (ghost : List GBlock) (entry returned : List Holding) :
    Prop where
  noAbandon : NoAbandon after (ghost.map GBlock.block) returned (entry.map Holding.key)
  entryOnce : EntryOnce start after returned
  keys : ∀ b ∈ ghost, b.key ∈ entry.map Holding.key
  sealed : ∀ x ∈ entry, ∃ m, Stream (modeOf start x) (projG x.key ghost) m ∧
    ∃ y ∈ returned, y.key = x.key ∧ Rel after y m
  returnedKeys : (returned.map Holding.key).Nodup ∧ ∀ y ∈ returned, y.key ∈ entry.map Holding.key
  atMostOnce : AtMostOnce ghost
  keyed : ∀ b ∈ ghost, b.key = b.before.key
  consumed : ∀ b ∈ ghost, ∀ once, b.before = .suspended once → isEntry b.reply = true →
    Consumed after once.handle
  trace : after.trace.val = start.trace.val ++ flatten (ghost.map GBlock.block)
  fresh : ∀ b ∈ ghost, ∀ once, b.before = .suspended once → isEntry b.reply = true →
    ¬ Consumed start once.handle

/-- Every accepted schedule from a live entry is lawful, on the ghost log of `execG`. -/
theorem exec_lawful {n : ℕ} {s : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial) (h : exec s initial start = ok ((replies, log, final), after)) :
    ∃ ghost, execG s initial start = ok ((replies, ghost, final), after) ∧
      ghost.map GBlock.block = log ∧
      Lawful start after ghost (List.ofFn initial) (List.ofFn final) := by
  obtain ⟨ghost, hg, hlog⟩ := execG_of_exec s initial final start after replies log h
  have hle := exec_lease s initial final start after replies log hs.wf h
  have hwfA := (trace_eq_flatten s initial final start after replies log hs.wf h).1
  have hlive : SuspensionsLive start initial := fun i once hi => by
    obtain ⟨st, hv⟩ := hs.live i
    rw [hi] at hv
    exact ⟨st, hv⟩
  have hlive' := exec_suspended_live s initial final start after replies log hs.wf hs.injective
    hlive h
  have hrel0 : ∀ j, ∃ m, Stream (modeOf start (initial j)) (projG (initial j).key []) m ∧
      Rel start (initial j) m := by
    intro j
    refine ⟨modeOf start (initial j), .nil _, ?_⟩
    cases hj : initial j with
    | handle _ => rfl
    | suspended once =>
      obtain ⟨st, hv⟩ := hlive j once hj
      exact ⟨st, by simp [modeOf, hv], hv⟩
  have hst := execG_stream hs.injective s initial final start after replies ghost [] hs.wf
    (fun _ => rfl) hrel0 hg
  have hkeys := exec_keys s initial final start after replies log hs.wf h
  refine ⟨ghost, hg, hlog, ?_, ⟨fun handle hc => hc.mono hle, fun once hm hc => ?_⟩, ?_, ?_, ?_,
    fun once => execG_entry_count s initial final start after replies ghost hs.wf hg,
    execG_keyed s initial final start after replies ghost hg,
    execG_entry_consumed s initial final start after replies ghost hs.wf hg,
    by rw [hlog]; exact (trace_eq_flatten s initial final start after replies log hs.wf h).2,
    fun b hb once hbe hent hc => by
      rw [execG_no_reentry (once := once) s initial final start after replies ghost hs.wf hc hg b hb
        hbe] at hent
      cases hent⟩
  · rw [List.map_ofFn, hlog]
    exact exec_no_abandon hs h
  · obtain ⟨i, hi⟩ := List.mem_ofFn.1 hm
    obtain ⟨st, hv⟩ := hlive' i once hi
    exact hc.not_current (view_ok hwfA hv).1
  · intro b hb
    obtain ⟨j, hj⟩ := execG_keys s initial final start after replies ghost hs.wf hg b hb
    exact List.mem_map.2 ⟨initial j, List.mem_ofFn.2 ⟨j, rfl⟩, hj.symm⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨m, hm, hrel⟩ := hst i
    exact ⟨m, by simpa using hm, final i, List.mem_ofFn.2 ⟨i, rfl⟩, hkeys i, hrel⟩
  · refine ⟨?_, fun y hy => ?_⟩
    · rw [List.map_ofFn]
      refine List.nodup_ofFn.2 fun a b he => hs.injective ?_
      simpa [Function.comp, hkeys] using he
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact List.mem_map.2 ⟨initial i, List.mem_ofFn.2 ⟨i, rfl⟩, (hkeys i).symm⟩

/-- The single claim on the first cell of the two-cell fixture. -/
def soloToken (_ : Fin 1) : Holding := .handle (Frame.first 0#u64).handle

def solo : Fin 1 := ⟨0, by decide⟩

/-- Build a suspension of the constant write on the first cell, then enter it. -/
def buildEnter : Schedule 1 := [(solo, .suspend (Frame.write true) noEnv), (solo, .force)]

theorem solo_start : Start (Frame.pairStore 0#u64) soloToken :=
  ⟨rfl, fun a b _ => Subsingleton.elim a b,
    fun _ => ⟨_, view_live (store := Frame.pairStore 0#u64) rfl ⟨rfl, rfl⟩ rfl⟩⟩

/-- Pin: a root that builds a suspension and enters it is lawful, and its sealing clause is not
vacuous: the key's ghost blocks are the suspend that creates the generation, with no events,
and the accepted force, whose one block is the body's write. -/
theorem build_enter_pin :
    ∃ replies ghost final after once b1 b2,
      execG buildEnter soloToken (Frame.pairStore 0#u64) = ok ((replies, ghost, final), after) ∧
      ghost = [b1, b2] ∧
      Lawful (Frame.pairStore 0#u64) after ghost (List.ofFn soloToken) (List.ofFn final) ∧
      projG 0#usize ghost = [b1, b2] ∧
      b1.before = soloToken solo ∧ b1.after = .suspended once ∧ b1.events = [] ∧
      b2.before = .suspended once ∧ isEntry b2.reply = true ∧
      b2.events = [.Write 0#usize true] ∧
      Stream none [b1, b2] none := by
  have hwf0 : Wf (Frame.pairStore 0#u64) := rfl
  have hc0 : Current (Frame.pairStore 0#u64) (Frame.first 0#u64).handle := ⟨rfl, rfl⟩
  obtain ⟨n1, hn1, hsus⟩ := suspend_ok (program := Frame.write true) (env := noEnv) hwf0 hc0 rfl
    (by simp [Frame.first]; scalar_tac) rfl
  have e1 : step (.suspend (Frame.write true) noEnv) (soloToken solo) (Frame.pairStore 0#u64) =
      ok ((Reply.suspend (.Ok (suspendedWrite n1)), Holding.suspended (suspendedWrite n1)),
        { Frame.pairStore 0#u64 with
          leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 }) := by
    simp only [soloToken, step, hsus, bind_tc_ok, Holding.ofSuspend]
    rfl
  have hwf1 : Wf { Frame.pairStore 0#u64 with
      leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 } :=
    wf_set_lease _ _ hwf0
  have hc1 : Current { Frame.pairStore 0#u64 with
      leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 }
      (suspendedWrite n1).handle := advance_current (store := Frame.pairStore 0#u64)
        (handle := (Frame.first 0#u64).handle) (by decide) n1
  obtain ⟨o, a, ho, hres, htr, -⟩ := Frame.write_returns true (alloc.vec.Vec.deref noEnv)
    (Frame.cell 0#usize) (by decide) (by decide) (by simp [Frame.cell]; scalar_tac)
  obtain ⟨n3, -, t3, ht3, hsome, -⟩ := run_ok hwf1 hc1 rfl
    (by rfl : (alloc.vec.Vec.deref noEnv).val.length = (Frame.write true).arity.val)
    (by simp only [suspendedWrite]; rw [hn1]; simp [Frame.first]; scalar_tac)
    ho (by rw [htr]; simp [Frame.pairStore]; scalar_tac)
  obtain ⟨S2, reply2, tok2, e2, hent, htok, htr2⟩ : ∃ S2 reply2 tok2,
      step .force (Function.update soloToken solo (Holding.suspended (suspendedWrite n1)) solo)
        { Frame.pairStore 0#u64 with
          leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 } =
        ok ((reply2, tok2), S2) ∧ isEntry reply2 = true ∧ (∃ h, tok2 = .handle h) ∧
      appended { Frame.pairStore 0#u64 with
          leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 } S2 =
        [.Write 0#usize true] := by
    rw [Function.update_self]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    rotate_left 3
    · simp only [step, desc.Once.force, suspendedWrite] at hsome ⊢
      rw [hsome a hres]
      rfl
    · rfl
    · exact ⟨_, rfl⟩
    · exact (appended_eq ht3).trans htr
  have hexec := exec_cons_of e1 (exec_cons_of (rest := []) e2 rfl)
  have hx := execG_cons_of e1 (execG_cons_of (rest := []) e2 rfl)
  obtain ⟨ghost, hg, -, hl⟩ := exec_lawful solo_start hexec
  rw [hx] at hg
  simp only [Result.ok.injEq, Prod.mk.injEq] at hg
  obtain ⟨⟨-, rfl, -⟩, -⟩ := hg
  obtain ⟨h2, rfl⟩ := htok
  have hb2 : Function.update soloToken solo (Holding.suspended (suspendedWrite n1)) solo =
      .suspended (suspendedWrite n1) := Function.update_self _ _ _
  refine ⟨_, _, _, _, suspendedWrite n1, _, _, hx, rfl, hl, ?_, rfl,
    rfl, by simp [appended], hb2, hent, htr2, ?_⟩
  · simp [projG, soloToken, suspendedWrite, Frame.first]
    exact ⟨rfl, rfl⟩
  · have hv1 : desc.Store.view { Frame.pairStore 0#u64 with
        leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 }
        (suspendedWrite n1).handle = ok (.Ok (Frame.cell 0#usize)) := by
      rw [view_live hwf1 hc1 rfl]
      rfl
    have e2' := e2
    rw [hb2] at e2'
    exact .create (h := (Frame.first 0#u64).handle) (state := Frame.cell 0#usize) rfl rfl rfl
      (by simp [appended]) rfl rfl (.enter hb2 rfl (by simp only [hb2]; rfl) hent
        (step_suspended_events hwf1 hv1 e2' hent) (step_enter_after e2' hent) (.nil none))

end Minerva.Verification.Desc.Entry

/-- info: 'Minerva.Verification.Desc.Entry.run_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.run_inv

/-- info: 'Minerva.Verification.Desc.Entry.close_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.close_inv

/-- info: 'Minerva.Verification.Desc.Entry.advance_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.advance_inv

/-- info: 'Minerva.Verification.Desc.Entry.run_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.run_err

/-- info: 'Minerva.Verification.Desc.Entry.close_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.close_err

/-- info: 'Minerva.Verification.Desc.Entry.advance_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.advance_err

/-- info: 'Minerva.Verification.Desc.Entry.suspend_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.suspend_err

/-- info: 'Minerva.Verification.Desc.Entry.exhausted_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exhausted_both

/-- info: 'Minerva.Verification.Desc.Entry.home_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.home_refusal

/-- info: 'Minerva.Verification.Desc.Entry.suspend_env_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.suspend_env_fits

/-- info: 'Minerva.Verification.Desc.Entry.home_no_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.home_no_recovery

/-- info: 'Minerva.Verification.Desc.Entry.suspend_exhausts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.suspend_exhausts

/-- info: 'Minerva.Verification.Desc.Entry.foreign_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.foreign_pin

/-- info: 'Minerva.Verification.Desc.Entry.LeaseLe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.LeaseLe

/-- info: 'Minerva.Verification.Desc.Entry.LeaseLe.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.LeaseLe.refl

/-- info: 'Minerva.Verification.Desc.Entry.LeaseLe.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.LeaseLe.trans

/-- info: 'Minerva.Verification.Desc.Entry.Consumed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Consumed

/-- info: 'Minerva.Verification.Desc.Entry.Consumed.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Consumed.mono

/-- info: 'Minerva.Verification.Desc.Entry.Consumed.stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Consumed.stale

/-- info: 'Minerva.Verification.Desc.Entry.Consumed.not_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Consumed.not_current

/-- info: 'Minerva.Verification.Desc.Entry.consumed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.consumed_refuses

/-- info: 'Minerva.Verification.Desc.Entry.leaseLe_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.leaseLe_succ

/-- info: 'Minerva.Verification.Desc.Entry.consumed_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.consumed_succ

/-- info: 'Minerva.Verification.Desc.Entry.advance_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.advance_lease

/-- info: 'Minerva.Verification.Desc.Entry.run_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.run_lease

/-- info: 'Minerva.Verification.Desc.Entry.close_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.close_lease

/-- info: 'Minerva.Verification.Desc.Entry.suspend_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.suspend_lease

/-- info: 'Minerva.Verification.Desc.Entry.step_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_lease

/-- info: 'Minerva.Verification.Desc.Entry.exec_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exec_lease

/-- info: 'Minerva.Verification.Desc.Entry.isEntry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.isEntry

/-- info: 'Minerva.Verification.Desc.Entry.isCreate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.isCreate

/-- info: 'Minerva.Verification.Desc.Entry.HandleReply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.HandleReply

/-- info: 'Minerva.Verification.Desc.Entry.WaitReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.WaitReply

/-- info: 'Minerva.Verification.Desc.Entry.KeepAfter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.KeepAfter

/-- info: 'Minerva.Verification.Desc.Entry.EnterAfter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.EnterAfter

/-- info: 'Minerva.Verification.Desc.Entry.EntryEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.EntryEvents

/-- info: 'Minerva.Verification.Desc.Entry.ReplyEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.ReplyEvents

/-- info: 'Minerva.Verification.Desc.Entry.step_suspended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_suspended

/-- info: 'Minerva.Verification.Desc.Entry.step_suspended_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_suspended_events

/-- info: 'Minerva.Verification.Desc.Entry.step_consumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_consumed

/-- info: 'Minerva.Verification.Desc.Entry.step_entry_consumes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_entry_consumes

/-- info: 'Minerva.Verification.Desc.Entry.entry_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.entry_tail

/-- info: 'Minerva.Verification.Desc.Entry.exec_entry_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exec_entry_once

/-- info: 'Minerva.Verification.Desc.Entry.keyEvents_cons_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.keyEvents_cons_self

/-- info: 'Minerva.Verification.Desc.Entry.keyEvents_cons_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.keyEvents_cons_ne

/-- info: 'Minerva.Verification.Desc.Entry.exec_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exec_sealed

/-- info: 'Minerva.Verification.Desc.Entry.Sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Sealed

/-- info: 'Minerva.Verification.Desc.Entry.exec_sealed_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exec_sealed_log

/-- info: 'Minerva.Verification.Desc.Entry.exec_sealed_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exec_sealed_at

/-- info: 'Minerva.Verification.Desc.Entry.SuspensionsLive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.SuspensionsLive

/-- info: 'Minerva.Verification.Desc.Entry.force_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.force_err

/-- info: 'Minerva.Verification.Desc.Entry.discard_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.discard_err

/-- info: 'Minerva.Verification.Desc.Entry.step_keeps_suspended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_keeps_suspended

/-- info: 'Minerva.Verification.Desc.Entry.exec_suspended_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exec_suspended_live

/-- info: 'Minerva.Verification.Desc.Entry.GBlock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.GBlock

/-- info: 'Minerva.Verification.Desc.Entry.GBlock.block' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.GBlock.block

/-- info: 'Minerva.Verification.Desc.Entry.execG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG

/-- info: 'Minerva.Verification.Desc.Entry.execG_cons_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_cons_ok

/-- info: 'Minerva.Verification.Desc.Entry.execG_cons_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_cons_of

/-- info: 'Minerva.Verification.Desc.Entry.execG_of_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_of_exec

/-- info: 'Minerva.Verification.Desc.Entry.projG' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.projG

/-- info: 'Minerva.Verification.Desc.Entry.projG_snoc_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.projG_snoc_self

/-- info: 'Minerva.Verification.Desc.Entry.projG_snoc_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.projG_snoc_ne

/-- info: 'Minerva.Verification.Desc.Entry.Stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Stream

/-- info: 'Minerva.Verification.Desc.Entry.Stream.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Stream.append

/-- info: 'Minerva.Verification.Desc.Entry.modeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.modeOf

/-- info: 'Minerva.Verification.Desc.Entry.Rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Rel

/-- info: 'Minerva.Verification.Desc.Entry.slot_of_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.slot_of_view

/-- info: 'Minerva.Verification.Desc.Entry.Rel.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Rel.transport

/-- info: 'Minerva.Verification.Desc.Entry.step_handle_suspends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_handle_suspends

/-- info: 'Minerva.Verification.Desc.Entry.entry_leaves_handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.entry_leaves_handle

/-- info: 'Minerva.Verification.Desc.Entry.step_handle_not_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_handle_not_create

/-- info: 'Minerva.Verification.Desc.Entry.step_handle_suspend_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_handle_suspend_reply

/-- info: 'Minerva.Verification.Desc.Entry.step_handle_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_handle_reply

/-- info: 'Minerva.Verification.Desc.Entry.step_keep_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_keep_after

/-- info: 'Minerva.Verification.Desc.Entry.step_wait_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_wait_reply

/-- info: 'Minerva.Verification.Desc.Entry.step_enter_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_enter_after

/-- info: 'Minerva.Verification.Desc.Entry.step_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.step_stream

/-- info: 'Minerva.Verification.Desc.Entry.execG_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_stream

/-- info: 'Minerva.Verification.Desc.Entry.execG_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_keys

/-- info: 'Minerva.Verification.Desc.Entry.execG_no_reentry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_no_reentry

/-- info: 'Minerva.Verification.Desc.Entry.execG_entry_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_entry_count

/-- info: 'Minerva.Verification.Desc.Entry.execG_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_lease

/-- info: 'Minerva.Verification.Desc.Entry.execG_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_keyed

/-- info: 'Minerva.Verification.Desc.Entry.execG_entry_consumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.execG_entry_consumed

/-- info: 'Minerva.Verification.Desc.Entry.NoRollback' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.NoRollback

/-- info: 'Minerva.Verification.Desc.Entry.EntryOnce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.EntryOnce

/-- info: 'Minerva.Verification.Desc.Entry.AtMostOnce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.AtMostOnce

/-- info: 'Minerva.Verification.Desc.Entry.AtMostOnce.of_no_entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.AtMostOnce.of_no_entry

/-- info: 'Minerva.Verification.Desc.Entry.Lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.Lawful

/-- info: 'Minerva.Verification.Desc.Entry.exec_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.exec_lawful

/-- info: 'Minerva.Verification.Desc.Entry.soloToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.soloToken

/-- info: 'Minerva.Verification.Desc.Entry.solo' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.solo

/-- info: 'Minerva.Verification.Desc.Entry.buildEnter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.buildEnter

/-- info: 'Minerva.Verification.Desc.Entry.solo_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.solo_start

/-- info: 'Minerva.Verification.Desc.Entry.build_enter_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Entry.build_enter_pin
