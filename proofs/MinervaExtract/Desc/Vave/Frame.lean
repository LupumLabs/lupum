/- Frame commutation for vave runs on disjoint owners.
   A prepared vave run (`vave.Prepared.run`) and a prepared continuation run
   (`continuation::Prepared.run`) make at most two generated store calls: one on the owner and
   one on its renewed handle. Each run is local at the owner's slot (`prepared_local`,
   `continuation_local`), so two runs on owners with distinct slots commute. The exchanged order
   is accepted with the same executions; identity, resources and leases agree; and the two keyed
   blocks are exchanged (`prepared_comm`, `continuation_comm`). Under the shipped readiness
   premises the first order exists and carries a generated derivation for each run
   (`ready_comm`, `continuation_ready_comm`). These are Lean theorems over the generated
   definitions; native adequacy is not claimed. -/
import Desc.FrameSchedule
import Desc.Vave.Execution
import Desc.Vave.Continuation

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio vav_core

namespace Desc.Vave.Frame

open Desc.FrameSchedule

/-! ## Sequential composition at one slot -/

theorem setOpt_setOpt {α : Type} (v : alloc.vec.Vec α) (key : Std.Usize) (x y : Option α) :
    setOpt (setOpt v key x) key y = setOpt v key (y.or x) := by
  cases x <;> cases y <;> simp [setOpt, Option.or]
  apply Subtype.ext
  simp

/-- Two edits at one slot compose into one edit; the later write wins. -/
def Delta.seq (first second : Delta) : Delta :=
  ⟨first.key, second.state.or first.state, second.lease.or first.lease,
    first.events ++ second.events⟩

theorem realizes_seq {first second : Delta} {a b c : desc.Store}
    (h1 : first.Realizes a b) (h2 : second.Realizes b c) (hk : second.key = first.key) :
    (Delta.seq first second).Realizes a c :=
  ⟨h2.identity.trans h1.identity,
    by rw [h2.resources, h1.resources, hk, setOpt_setOpt]; rfl,
    by rw [h2.leases, h1.leases, hk, setOpt_setOpt]; rfl,
    by rw [h2.trace, h1.trace, List.append_assoc]; rfl⟩

/-- The same edit applied to stores that agree at its slot keeps them in agreement. -/
theorem realizes_agree {δ : Delta} {a b a' b' : desc.Store}
    (h : δ.Realizes a b) (h' : δ.Realizes a' b') (hag : Agree a a' δ.key) : Agree b b' δ.key :=
  ⟨by rw [h'.identity, h.identity, hag.identity],
    by rw [h'.resources, h.resources]; exact setOpt_getElem?_congr _ hag.resource,
    by rw [h'.leases, h.leases]; exact setOpt_getElem?_congr _ hag.lease⟩

/-- Locality is closed under sequencing at one slot, when every continuation of an accepted
first call is local at that slot. -/
theorem Local.bind {α β : Type} {f : desc.Store → Result (α × desc.Store)}
    {g : α → desc.Store → Result (β × desc.Store)} {key : Std.Usize} (hf : Local f key)
    (hg : ∀ store r middle, Wf store → f store = ok (r, middle) → Local (g r) key) :
    Local (fun store => f store >>= fun p => g p.1 p.2) key := by
  intro store r after hwf h
  dsimp only at h ⊢
  cases hfs : f store with
  | ok p =>
    obtain ⟨r1, middle⟩ := p
    rw [hfs, bind_tc_ok] at h
    obtain ⟨δ1, hk1, hr1, ht1⟩ := hf store r1 middle hwf hfs
    obtain ⟨δ2, hk2, hr2, ht2⟩ := hg store r1 middle hwf hfs middle r after (hr1.wf hwf) h
    refine ⟨Delta.seq δ1 δ2, hk1, realizes_seq hr1 hr2 (hk2.trans hk1.symm), ?_⟩
    intro other hwf' hag hroom
    simp only [Delta.seq, List.length_append] at hroom
    obtain ⟨middle', hf', hr1'⟩ := ht1 other hwf' hag (by omega)
    have hag' : Agree middle middle' key := by
      have := realizes_agree hr1 hr1' (by rw [hk1]; exact hag)
      rwa [hk1] at this
    obtain ⟨after', hg', hr2'⟩ := ht2 middle' (hr1'.wf hwf') hag'
      (by rw [hr1'.trace, List.length_append]; omega)
    exact ⟨after', by rw [hf', bind_tc_ok]; exact hg', realizes_seq hr1' hr2' (hk2.trans hk1.symm)⟩
  | fail _ => rw [hfs] at h; cases h
  | div => rw [hfs] at h; cases h

/-- Extensionally equal store functions share locality. -/
theorem Local.congr {α : Type} {f g : desc.Store → Result (α × desc.Store)} {key : Std.Usize}
    (hf : Local f key) (h : ∀ store, g store = f store) : Local g key := by
  have : g = f := funext h
  rw [this]
  exact hf

/-- A store function that always fails is local at every slot. -/
theorem local_fail {α : Type} (e : Error) (key : Std.Usize) :
    Local (fun _ => (fail e : Result (α × desc.Store))) key := by
  intro store r after _ h
  cases h

/-! ## Invocations -/

private theorem empty_slice :
    Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty Bool) = Slice.new Bool := rfl

/-- An accepted invocation is an accepted run whose classification it records. -/
theorem invoke_raw {store after : desc.Store} {program : desc.Program} {owner : desc.Handle}
    {res : core.result.Result vave.Invocation desc.Refusal}
    (h : vave.invoke store program owner = ok (res, after)) :
    desc.Store.run store program owner (Slice.new Bool) = ok (invocationResultRaw res, after) := by
  cases hr : desc.Store.run store program owner (Slice.new Bool) with
  | ok p =>
    obtain ⟨r, a⟩ := p
    cases r with
    | Err reason =>
      rw [invoke_startup hr] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      rfl
    | Ok pair =>
      obtain ⟨o, renewed⟩ := pair
      simp only [vave.invoke, lift, empty_slice, hr, bind_tc_ok, uncurry,
        core.result.Result.Insts.CoreOpsTry.branch] at h
      rcases o with ⟨tag, history, resource, trace⟩
      cases tag <;> cases resource <;> cases renewed <;> simp at h <;>
        obtain ⟨rfl, rfl⟩ := h <;> rfl
  | fail _ => simp [vave.invoke, hr, lift, empty_slice] at h
  | div => simp [vave.invoke, hr, lift, empty_slice] at h

/-- An accepted run with a well-shaped classification is an accepted invocation. -/
theorem invoke_of_raw {store after : desc.Store} {program : desc.Program} {owner : desc.Handle}
    {res : core.result.Result vave.Invocation desc.Refusal}
    (h : desc.Store.run store program owner (Slice.new Bool) = ok (invocationResultRaw res, after)) :
    vave.invoke store program owner = ok (res, after) := by
  cases res with
  | Err reason => exact invoke_startup h
  | Ok invocation =>
    cases invocation with
    | Returned endpoint => exact invoke_returned endpoint h
    | Refused endpoint => exact invoke_refused endpoint h
    | Faulted observation => exact invoke_faulted observation h

theorem invoke_local (program : desc.Program) (owner : desc.Handle) :
    Local (fun store => vave.invoke store program owner) owner.key := by
  intro store res after hwf h
  obtain ⟨δ, hk, hr, ht⟩ := run_local program (Slice.new Bool) owner store _ after hwf (invoke_raw h)
  refine ⟨δ, hk, hr, fun other hwf' hag hroom => ?_⟩
  obtain ⟨after', h', hr'⟩ := ht other hwf' hag hroom
  exact ⟨after', invoke_of_raw h', hr'⟩

/-- An endpoint returned or refused by an accepted invocation names the owner's slot. -/
theorem invoke_endpoint {store after : desc.Store} {program : desc.Program} {owner : desc.Handle}
    {endpoint : vave.Endpoint} (hwf : Wf store)
    (h : vave.invoke store program owner = ok (.Ok (.Returned endpoint), after) ∨
      vave.invoke store program owner = ok (.Ok (.Refused endpoint), after)) :
    endpoint.owner.key = owner.key := by
  rcases h with h | h <;> exact run_renewed hwf (invoke_raw h)

/-! ## Prepared runs -/

/-- The generated tail of `vave.Prepared.run` after its first invocation. -/
def preparedTail (prepared : vave.Prepared) (owner : desc.Handle) :
    core.result.Result vave.Invocation desc.Refusal → desc.Store →
      Result (vave.Execution × desc.Store)
  | .Ok (.Returned endpoint), store => do
    let program ← vave.Continuation.select prepared.«then» endpoint
    let (result, after) ← vave.invoke store program endpoint.owner
    match result with
    | .Ok (.Returned last) => ok (.Returned last, after)
    | .Ok (.Refused last) => ok (.Refused .Then last, after)
    | .Ok (.Faulted observation) => ok (.Faulted .Then observation, after)
    | .Err reason => ok (.Interrupted reason endpoint, after)
  | .Ok (.Refused endpoint), store => ok (.Refused .First endpoint, store)
  | .Ok (.Faulted observation), store => ok (.Faulted .First observation, store)
  | .Err reason, store => ok (.NotStarted reason owner, store)

theorem prepared_run_eq (prepared : vave.Prepared) (store : desc.Store) (owner : desc.Handle) :
    vave.Prepared.run prepared store owner =
      (vave.invoke store prepared.first owner >>= fun p => preparedTail prepared owner p.1 p.2) := by
  unfold vave.Prepared.run
  apply congrArg (vave.invoke store prepared.first owner >>= ·)
  funext p
  obtain ⟨r, middle⟩ := p
  simp only [uncurry_apply_pair]
  cases r with
  | Ok invocation =>
    cases invocation with
    | Returned endpoint =>
      simp only [preparedTail]
      cases vave.Continuation.select prepared.«then» endpoint with
      | ok program =>
        simp only [bind_tc_ok]
        cases vave.invoke middle program endpoint.owner with
        | ok q =>
          obtain ⟨result, after⟩ := q
          simp only [bind_tc_ok]
          cases result with
          | Ok last => cases last <;> rfl
          | Err reason => rfl
        | fail _ => rfl
        | div => rfl
      | fail _ => rfl
      | div => rfl
    | Refused endpoint => rfl
    | Faulted observation => rfl
  | Err reason => rfl

/-- A prepared vave run acts at its owner's slot only. -/
theorem prepared_local (prepared : vave.Prepared) (owner : desc.Handle) :
    Local (fun store => vave.Prepared.run prepared store owner) owner.key := by
  refine Local.congr (Local.bind (invoke_local prepared.first owner) ?_)
    (prepared_run_eq prepared · owner)
  intro store r middle hwf h
  cases r with
  | Err reason => exact local_pure _ _
  | Ok invocation =>
    cases invocation with
    | Refused endpoint => exact local_pure _ _
    | Faulted observation => exact local_pure _ _
    | Returned endpoint =>
      have hkey := invoke_endpoint hwf (.inl h)
      cases hsel : vave.Continuation.select prepared.«then» endpoint with
      | ok program =>
        rw [← hkey]
        refine (invoke_local program endpoint.owner).post (fun result => match result with
          | .Ok (.Returned last) => vave.Execution.Returned last
          | .Ok (.Refused last) => .Refused .Then last
          | .Ok (.Faulted observation) => .Faulted .Then observation
          | .Err reason => .Interrupted reason endpoint) ?_
        intro s
        simp only [preparedTail, hsel, bind_tc_ok]
        cases vave.invoke s program endpoint.owner with
        | ok q =>
          obtain ⟨result, after⟩ := q
          simp only [bind_tc_ok]
          cases result with
          | Ok last => cases last <;> rfl
          | Err reason => rfl
        | fail _ => rfl
        | div => rfl
      | fail e =>
        refine Local.congr (local_fail e owner.key) ?_
        intro s
        simp [preparedTail, hsel]
      | div =>
        intro s r after _ h'
        simp [preparedTail, hsel] at h'

/-! ## Continuation runs -/

/-- The generated tail of `continuation::Prepared::run_state` after its first invocation. -/
def continuationTail (prepared : vave.continuation.Prepared) (owner : desc.Handle) :
    core.result.Result vave.Invocation desc.Refusal → desc.Store →
      Result (vave.continuation.State × desc.Store)
  | .Ok (.Returned endpoint), store => do
    let odd ← vave.Endpoint.cursor_is_odd endpoint
    let selected ← vav.owned.continuation.Captured.select prepared.source endpoint odd
    let program ← if selected then ok prepared.when_true else ok prepared.when_false
    let (tail, after) ← vave.invoke store program endpoint.owner
    ok (.Continued endpoint tail, after)
  | .Ok (.Refused endpoint), store => ok (.Refused endpoint, store)
  | .Ok (.Faulted observation), store => ok (.Faulted observation, store)
  | .Err reason, store => ok (.NotStarted reason owner, store)

theorem continuation_run_eq (prepared : vave.continuation.Prepared) (store : desc.Store)
    (owner : desc.Handle) :
    vave.continuation.Prepared.run prepared store owner =
      ((vave.invoke store prepared.first owner >>= fun p => continuationTail prepared owner p.1 p.2)
        >>= fun q => ok ({ source := prepared.source, state := q.1 }, q.2)) := by
  unfold vave.continuation.Prepared.run vave.continuation.Prepared.run_state
  congr 1
  apply congrArg (vave.invoke store prepared.first owner >>= ·)
  funext p
  obtain ⟨r, middle⟩ := p
  simp only [uncurry_apply_pair]
  cases r with
  | Ok invocation =>
    cases invocation with
    | Returned endpoint =>
      simp only [continuationTail, vave.Endpoint.impl.owner, bind_tc_ok]
    | Refused endpoint => rfl
    | Faulted observation => rfl
  | Err reason => rfl

/-- A prepared continuation run acts at its owner's slot only. -/
theorem continuation_local (prepared : vave.continuation.Prepared) (owner : desc.Handle) :
    Local (fun store => vave.continuation.Prepared.run prepared store owner) owner.key := by
  refine Local.congr (Local.post (Local.bind (invoke_local prepared.first owner) ?_)
    (fun state => ({ source := prepared.source, state } : vave.continuation.Execution))
    (fun _ => rfl)) (continuation_run_eq prepared · owner)
  intro store r middle hwf h
  cases r with
  | Err reason => exact local_pure _ _
  | Ok invocation =>
    cases invocation with
    | Refused endpoint => exact local_pure _ _
    | Faulted observation => exact local_pure _ _
    | Returned endpoint =>
      have hkey := invoke_endpoint hwf (.inl h)
      cases hodd : vave.Endpoint.cursor_is_odd endpoint with
      | ok odd =>
        cases hsel : vav.owned.continuation.Captured.select prepared.source endpoint odd with
        | ok selected =>
          rw [← hkey]
          refine (invoke_local (if selected then prepared.when_true else prepared.when_false)
            endpoint.owner).post (fun tail => vave.continuation.State.Continued endpoint tail) ?_
          intro s
          simp only [continuationTail, hodd, hsel, bind_tc_ok]
          cases selected <;> rfl
        | fail e =>
          refine Local.congr (local_fail e owner.key) ?_
          intro s
          simp [continuationTail, hodd, hsel]
        | div =>
          intro s r after _ h'
          simp [continuationTail, hodd, hsel] at h'
      | fail e =>
        refine Local.congr (local_fail e owner.key) ?_
        intro s
        simp [continuationTail, hodd]
      | div =>
        intro s r after _ h'
        simp [continuationTail, hodd] at h'

/-! ## Commutation -/

/-- Two prepared vave runs on owners with distinct slots commute up to `Equiv`: the exchanged
order is accepted with the same executions, identity, resources and leases agree, and each
trace is the old trace followed by the two runs' blocks in execution order. -/
theorem prepared_comm (pa pb : vave.Prepared) {ha hb : desc.Handle}
    (hkey : ha.key.val ≠ hb.key.val) {store s1 s2 : desc.Store} {ea eb : vave.Execution}
    (hwf : Wf store) (h1 : vave.Prepared.run pa store ha = ok (ea, s1))
    (h2 : vave.Prepared.run pb s1 hb = ok (eb, s2)) :
    ∃ (s1' s2' : desc.Store) (la lb : List desc.Event),
      vave.Prepared.run pb store hb = ok (eb, s1') ∧ vave.Prepared.run pa s1' ha = ok (ea, s2') ∧
      s2'.identity = s2.identity ∧ s2'.resources = s2.resources ∧ s2'.leases = s2.leases ∧
      s1.trace.val = store.trace.val ++ la ∧ s1'.trace.val = store.trace.val ++ lb ∧
      s2.trace.val = store.trace.val ++ flatten [(ha.key, la), (hb.key, lb)] ∧
      s2'.trace.val = store.trace.val ++ flatten [(hb.key, lb), (ha.key, la)] ∧
      Equiv [(ha.key, la), (hb.key, lb)] [(hb.key, lb), (ha.key, la)] := by
  obtain ⟨δa, δb, s1', s2', -, -, h3, h4, hra, -, hrb', -, hid, hres, hlea, ht, ht'⟩ :=
    Local.comm (prepared_local pa ha) (prepared_local pb hb) hkey hwf h1 h2
  refine ⟨s1', s2', δa.events, δb.events, h3, h4, hid, hres, hlea, hra.trace, hrb'.trace, ?_, ?_, ?_⟩
  · simp [ht, flatten]
  · simp [ht', flatten]
  · exact Relation.ReflTransGen.single
      (Swap.swap [] [] _ _ (fun e => hkey (congrArg (fun k : Std.Usize => k.val) e)))

/-- Two prepared continuation runs on owners with distinct slots commute up to `Equiv`. -/
theorem continuation_comm (pa pb : vave.continuation.Prepared) {ha hb : desc.Handle}
    (hkey : ha.key.val ≠ hb.key.val) {store s1 s2 : desc.Store}
    {ea eb : vave.continuation.Execution} (hwf : Wf store)
    (h1 : vave.continuation.Prepared.run pa store ha = ok (ea, s1))
    (h2 : vave.continuation.Prepared.run pb s1 hb = ok (eb, s2)) :
    ∃ (s1' s2' : desc.Store) (la lb : List desc.Event),
      vave.continuation.Prepared.run pb store hb = ok (eb, s1') ∧
      vave.continuation.Prepared.run pa s1' ha = ok (ea, s2') ∧
      s2'.identity = s2.identity ∧ s2'.resources = s2.resources ∧ s2'.leases = s2.leases ∧
      s1.trace.val = store.trace.val ++ la ∧ s1'.trace.val = store.trace.val ++ lb ∧
      s2.trace.val = store.trace.val ++ flatten [(ha.key, la), (hb.key, lb)] ∧
      s2'.trace.val = store.trace.val ++ flatten [(hb.key, lb), (ha.key, la)] ∧
      Equiv [(ha.key, la), (hb.key, lb)] [(hb.key, lb), (ha.key, la)] := by
  obtain ⟨δa, δb, s1', s2', -, -, h3, h4, hra, -, hrb', -, hid, hres, hlea, ht, ht'⟩ :=
    Local.comm (continuation_local pa ha) (continuation_local pb hb) hkey hwf h1 h2
  refine ⟨s1', s2', δa.events, δb.events, h3, h4, hid, hres, hlea, hra.trace, hrb'.trace, ?_, ?_, ?_⟩
  · simp [ht, flatten]
  · simp [ht', flatten]
  · exact Relation.ReflTransGen.single
      (Swap.swap [] [] _ _ (fun e => hkey (congrArg (fun k : Std.Usize => k.val) e)))

/-- Under the shipped readiness premises, the first order produces a generated
`ExecutionDerivation` for each run, and the exchanged order is accepted with the same
executions. -/
theorem ready_comm {sa sb : owned.Source} {ca : Desc.Source.Checked sa}
    {cb : Desc.Source.Checked sb} {va : Desc.Source.Inputs ca.program}
    {vb : Desc.Source.Inputs cb.program} {store : desc.Store} {oa ob : Claim} {fa fb : List Claim}
    (readyA : Desc.Source.Ready ca va store oa fa) (hkey : oa.handle.key.val ≠ ob.handle.key.val)
    (readyB : ∀ ea s1, vave.Prepared.run (Desc.Vave.prepare ca va) store oa.handle = ok (ea, s1) →
      Desc.Source.Ready cb vb s1 ob fb) :
    ∃ ea eb s1 s2 s1' s2',
      Desc.Vave.ExecutionDerivation ca va store oa fa ea s1 ∧
      Desc.Vave.ExecutionDerivation cb vb s1 ob fb eb s2 ∧
      vave.Prepared.run (Desc.Vave.prepare cb vb) store ob.handle = ok (eb, s1') ∧
      vave.Prepared.run (Desc.Vave.prepare ca va) s1' oa.handle = ok (ea, s2') ∧
      s2'.identity = s2.identity ∧ s2'.resources = s2.resources ∧ s2'.leases = s2.leases := by
  obtain ⟨ea, s1, hA, dA⟩ := Desc.Vave.run_spec readyA
  obtain ⟨eb, s2, hB, dB⟩ := Desc.Vave.run_spec (readyB ea s1 hA)
  obtain ⟨s1', s2', -, -, h3, h4, hid, hres, hlea, -⟩ :=
    prepared_comm _ _ hkey readyA.owns.invariant.shape hA hB
  exact ⟨ea, eb, s1, s2, s1', s2', dA, dB, h3, h4, hid, hres, hlea⟩

/-- Under the shipped readiness premises for captured continuations, the first order produces
a generated `Derivation` for each run, and the exchanged order is accepted with the same
executions. -/
theorem continuation_ready_comm {sa sb : owned.continuation.Captured}
    {ca : Desc.Vave.Continuation.Checked sa} {cb : Desc.Vave.Continuation.Checked sb}
    {ba bb : Bool} {store : desc.Store} {oa ob : Claim} {fa fb : List Claim}
    (readyA : Desc.Vave.Continuation.Ready ca ba store oa fa)
    (hkey : oa.handle.key.val ≠ ob.handle.key.val)
    (readyB : ∀ ea s1, vave.continuation.Prepared.run (Desc.Vave.Continuation.prepare sa ba)
      store oa.handle = ok (ea, s1) → Desc.Vave.Continuation.Ready cb bb s1 ob fb) :
    ∃ ea eb s1 s2 s1' s2',
      Desc.Vave.Continuation.Derivation ca ba store oa fa ea s1 ∧
      Desc.Vave.Continuation.Derivation cb bb s1 ob fb eb s2 ∧
      vave.continuation.Prepared.run (Desc.Vave.Continuation.prepare sb bb) store ob.handle =
        ok (eb, s1') ∧
      vave.continuation.Prepared.run (Desc.Vave.Continuation.prepare sa ba) s1' oa.handle =
        ok (ea, s2') ∧
      s2'.identity = s2.identity ∧ s2'.resources = s2.resources ∧ s2'.leases = s2.leases := by
  obtain ⟨ea, s1, hA, dA⟩ := Desc.Vave.Continuation.run_spec ca ba readyA
  obtain ⟨eb, s2, hB, dB⟩ := Desc.Vave.Continuation.run_spec cb bb (readyB ea s1 hA)
  obtain ⟨s1', s2', -, -, h3, h4, hid, hres, hlea, -⟩ :=
    continuation_comm _ _ hkey readyA.owns.invariant.shape hA hB
  exact ⟨ea, eb, s1, s2, s1', s2', dA, dB, h3, h4, hid, hres, hlea⟩

/-! ## Pins -/

/-- An owned constant write invoked through vave returns the appended state, renewed. -/
theorem invoke_write {store : desc.Store} {c : Claim} {frame : List Claim}
    (h : Owns store (c :: frame)) (bit : Bool) (ha : c.state.allowance ≠ 0#u64)
    (he : c.state.epoch ≠ core.num.U64.MAX) (hprefix : c.state.prefix.val.length + 1 ≤ Usize.max)
    (hlt : c.handle.lease.val < U64.max) (hroom : store.trace.val.length + 2 ≤ Usize.max) :
    ∃ endpoint after,
      vave.invoke store (Desc.Frame.write bit) c.handle = ok (.Ok (.Returned endpoint), after) ∧
      endpoint.owner.key = c.handle.key ∧ endpoint.owner.lease.val = c.handle.lease.val + 1 ∧
      after.trace.val = store.trace.val ++ [.Write c.handle.key bit] ∧
      AppendTransition c.state bit endpoint.state ∧
      Owns after ({ handle := endpoint.owner, state := endpoint.state } :: frame) := by
  obtain ⟨outcome, stored, next, trace, ho, hs, hk, hn, ht, -, -, hrun⟩ :=
    Desc.Frame.accepted h (Desc.Frame.write bit) (Slice.new Bool) (Desc.Frame.write_scoped bit) rfl
      hlt ⟨by simpa [Desc.Frame.write] using hprefix, by simpa [Desc.Frame.write] using hroom⟩
  obtain ⟨result, hp, -, htrace⟩ := primitive_total
    { kind := .Append, term := .Constant bit, tag := false } (Slice.new Bool) (initialPacket c.state)
    c.state (by simp [ScopedTerm]) (by omega)
  obtain ⟨read, hread, hpt⟩ := htrace
  obtain rfl : read = bit := by simpa [desc.read] using hread.symm
  simp only [ha, he, ↓reduceIte] at hpt
  obtain ⟨after, hta, rfl⟩ := hpt
  obtain ⟨o, ho', htag, hhist, hres, htr⟩ :=
    run_single_returned (Desc.Frame.write read) (Slice.new Bool) c.state _ _ after rfl hp
  rw [ho] at ho'
  cases ho'
  have hstored : stored = after := by simpa [StoredOutcome, hres] using hs
  subst hstored
  have hkey : c.state.key = c.handle.key := (h.invariant.view_ok h.head).1
  let endpoint : vave.Endpoint :=
    ⟨{ store := store.identity, key := c.handle.key, lease := next }, stored,
      ⟨outcome.history, outcome.trace⟩⟩
  have hout : endpointOutcome endpoint .Ok = outcome := by
    rcases outcome with ⟨tag, history, resource, trace'⟩
    simp only at htag hres
    subst htag hres
    rfl
  refine ⟨endpoint, _, invoke_returned endpoint ?_, rfl, hn, ?_, hta,
    h.replace_commit stored next trace hk (by rw [hta.2.1]; exact (h.invariant.view_ok h.head).2)⟩
  · rw [hout, hrun, hres]
    rfl
  · rw [ht, htr, hta.1, hkey]
    rfl

/-- A nullary owned program: append `true`, then append `false`. -/
def pinProgram : owned.Program :=
  { arity := 0#u8, first := .Append, argument := .Constant true, «then» := .Append,
    body := .Pure (.Constant false) }

/-- The prepared value the public constructor builds from `pinProgram`. -/
def pinPrepared : vave.Prepared := ⟨Desc.Frame.write true, .Pure (Desc.Frame.write false)⟩

theorem pin_prepares : vave.Prepared.new pinProgram (Slice.new Bool) = ok (.Ok pinPrepared) :=
  Desc.Vave.prepare_eq (source := Vav.Owned.quote pinProgram)
    ⟨pinProgram, Vav.Owned.admit_quote _ (by simp [pinProgram, Vav.Owned.Scoped,
      Vav.Owned.PureScoped, Vav.Owned.BodyScoped])⟩ (Slice.new Bool) rfl

/-- `pinPrepared` on a fresh owned cell writes `true` then `false` and returns. -/
theorem pin_run {store : desc.Store} {c : Claim} {frame : List Claim}
    (h : Owns store (c :: frame)) (ha : c.state.allowance.val = 2) (he : c.state.epoch.val = 0)
    (hprefix : c.state.prefix.val = []) (hlt : c.handle.lease.val = 0)
    (hroom : store.trace.val.length + 4 ≤ Usize.max) :
    ∃ execution after,
      vave.Prepared.run pinPrepared store c.handle = ok (execution, after) ∧
      after.trace.val = store.trace.val ++ [.Write c.handle.key true, .Write c.handle.key false] ∧
      ∃ claim, Owns after (claim :: frame) := by
  obtain ⟨e1, s1, h1, hk1, hn1, ht1, hta1, ho1⟩ := invoke_write h true
    (by intro e; rw [e] at ha; simp at ha) (by intro e; rw [e] at he; simp [core.num.U64.MAX, U64.rMax] at he)
    (by rw [hprefix]; scalar_tac) (by rw [hlt]; scalar_tac) (by omega)
  obtain ⟨e2, s2, h2, -, -, ht2, -, ho2⟩ := invoke_write ho1 false
    (by have := hta1.2.2.2.2; intro e; rw [e] at this; simp at this; omega)
    (by have := hta1.2.2.2.1; intro e; rw [e] at this; simp [core.num.U64.MAX, U64.rMax] at this; omega)
    (by rw [hta1.2.2.1, hprefix]; scalar_tac) (by rw [hn1, hlt]; scalar_tac)
    (by rw [ht1]; simp; omega)
  refine ⟨.Returned e2, s2, ?_, ?_, _, ho2⟩
  · rw [prepared_run_eq]
    simp only [pinPrepared]
    rw [h1, bind_tc_ok]
    simp only [preparedTail, vave.Continuation.select, bind_tc_ok]
    rw [h2]
    rfl
  · rw [ht2, ht1, hk1]
    simp

/-- Pin: two prepared runs of `pinPrepared`, built by the public constructor, on the two cells
of the frame fixture commute; the flat traces exchange two nonempty blocks. -/
theorem prepared_pin :
    vave.Prepared.new pinProgram (Slice.new Bool) = ok (.Ok pinPrepared) ∧
    ∃ ea eb s1 s2 s1' s2',
      vave.Prepared.run pinPrepared (Desc.Frame.pairStore 0#u64) (Desc.Frame.first 0#u64).handle =
        ok (ea, s1) ∧
      vave.Prepared.run pinPrepared s1 Desc.Frame.second.handle = ok (eb, s2) ∧
      vave.Prepared.run pinPrepared (Desc.Frame.pairStore 0#u64) Desc.Frame.second.handle =
        ok (eb, s1') ∧
      vave.Prepared.run pinPrepared s1' (Desc.Frame.first 0#u64).handle = ok (ea, s2') ∧
      s2'.resources = s2.resources ∧ s2'.leases = s2.leases ∧
      s2.trace.val = [.Write 0#usize true, .Write 0#usize false,
        .Write 1#usize true, .Write 1#usize false] ∧
      s2'.trace.val = [.Write 1#usize true, .Write 1#usize false,
        .Write 0#usize true, .Write 0#usize false] := by
  refine ⟨pin_prepares, ?_⟩
  have h := Desc.Frame.pair_owns 0#u64
  obtain ⟨ea, s1, h1, ht1, claim, ho1⟩ := pin_run h rfl rfl rfl rfl
    (by simp [Desc.Frame.pairStore]; scalar_tac)
  obtain ⟨eb, s2, h2, ht2, -, -⟩ := pin_run (ho1.perm (List.Perm.swap _ _ [])) rfl rfl rfl rfl
    (by rw [ht1]; simp [Desc.Frame.pairStore]; scalar_tac)
  obtain ⟨s1', s2', la, lb, h3, h4, -, hres, hlea, hla, hlb, hab, hba, -⟩ :=
    prepared_comm pinPrepared pinPrepared (by decide) h.invariant.shape h1 h2
  have ela : la = [.Write 0#usize true, .Write 0#usize false] := by
    rw [ht1] at hla
    simpa [Desc.Frame.pairStore, Desc.Frame.first] using hla.symm
  have elb : lb = [.Write 1#usize true, .Write 1#usize false] := by
    rw [ht2, ht1] at hab
    simp [Desc.Frame.pairStore, Desc.Frame.first, Desc.Frame.second, flatten, ela] at hab
    exact hab.symm
  refine ⟨ea, eb, s1, s2, s1', s2', h1, h2, h3, h4, hres, hlea, ?_, ?_⟩
  · rw [ht2, ht1]
    simp [Desc.Frame.pairStore, Desc.Frame.first, Desc.Frame.second]
  · rw [hba, ela, elb]
    simp [Desc.Frame.pairStore, flatten]

/-- On a cell without allowance, an owned write invoked through vave is refused after the
store accepts the call: the store appends one keyless `RefuseAllowance` event. -/
theorem invoke_spent {store : desc.Store} {c : Claim} {frame : List Claim}
    (h : Owns store (c :: frame)) (bit : Bool) (ha : c.state.allowance = 0#u64)
    (hprefix : c.state.prefix.val.length + 1 ≤ Usize.max)
    (hlt : c.handle.lease.val < U64.max) (hroom : store.trace.val.length + 2 ≤ Usize.max) :
    ∃ endpoint after,
      vave.invoke store (Desc.Frame.write bit) c.handle = ok (.Ok (.Refused endpoint), after) ∧
      after.trace.val = store.trace.val ++ [.RefuseAllowance] ∧
      Owns after ({ handle := endpoint.owner, state := endpoint.state } :: frame) := by
  obtain ⟨outcome, stored, next, trace, ho, hs, hk, -, ht, -, -, hrun⟩ :=
    Desc.Frame.accepted h (Desc.Frame.write bit) (Slice.new Bool) (Desc.Frame.write_scoped bit) rfl
      hlt ⟨by simpa [Desc.Frame.write] using hprefix, by simpa [Desc.Frame.write] using hroom⟩
  obtain ⟨result, hp, -, htrace⟩ := primitive_total
    { kind := .Append, term := .Constant bit, tag := false } (Slice.new Bool) (initialPacket c.state)
    c.state (by simp [ScopedTerm]) (by omega)
  obtain ⟨read, -, hpt⟩ := htrace
  simp only [ha, ↓reduceIte] at hpt
  obtain ⟨stop, rfl, htag, hhist, hres, htr⟩ := hpt
  have ho' := run_single_stopped (Desc.Frame.write bit) (Slice.new Bool) c.state _ stop rfl hp
  rw [ho] at ho'
  cases ho'
  have hstored : stored = c.state := by simpa [StoredOutcome, hres] using hs
  subst hstored
  let endpoint : vave.Endpoint :=
    ⟨{ store := store.identity, key := c.handle.key, lease := next }, c.state,
      ⟨outcome.history, outcome.trace⟩⟩
  have hout : endpointOutcome endpoint .Refusal = outcome := by
    rcases outcome with ⟨tag, history, resource, trace'⟩
    simp only at htag hres
    subst htag hres
    rfl
  have hlive : c.state.live = true := (h.invariant.view_ok h.head).2
  refine ⟨endpoint, _, invoke_refused endpoint ?_, by rw [ht, htr],
    h.replace_commit c.state next trace hk hlive⟩
  rw [hout, hrun, hres]
  rfl

/-- A live cell without allowance. -/
def spentCell (key : Std.Usize) : desc.State :=
  { key, epoch := 0#u64, «prefix» := alloc.vec.Vec.new Bool, allowance := 0#u64, live := true }

/-- Two live cells without allowance. -/
def spentStore : desc.Store :=
  { identity := 9#u32, resources := ⟨[spentCell 0#usize, spentCell 1#usize], by scalar_tac⟩,
    leases := ⟨[0#u64, 0#u64], by scalar_tac⟩, trace := alloc.vec.Vec.new desc.Event }

def spentFirst : Claim := ⟨⟨9#u32, 0#usize, 0#u64⟩, spentCell 0#usize⟩

def spentSecond : Claim := ⟨⟨9#u32, 1#usize, 0#u64⟩, spentCell 1#usize⟩

theorem spent_owns : Owns spentStore [spentFirst, spentSecond] := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [spentStore, List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · simp [resourceId, spentFirst, spentSecond]
  · intro claim hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact view_live (store := spentStore) rfl ⟨rfl, rfl⟩ rfl
    · exact view_live (store := spentStore) rfl ⟨rfl, rfl⟩ rfl

/-- A continuation whose first call writes `true`; the source and tails are arbitrary. -/
def spentPrepared (source : vav.owned.continuation.Captured) (whenFalse whenTrue : desc.Program) :
    vave.continuation.Prepared :=
  ⟨source, Desc.Frame.write true, whenFalse, whenTrue⟩

theorem spent_run (source : vav.owned.continuation.Captured) (whenFalse whenTrue : desc.Program)
    {store : desc.Store} {c : Claim} {frame : List Claim} (h : Owns store (c :: frame))
    (ha : c.state.allowance = 0#u64) (hprefix : c.state.prefix.val = []) (hlt : c.handle.lease.val = 0)
    (hroom : store.trace.val.length + 2 ≤ Usize.max) :
    ∃ endpoint after,
      vave.continuation.Prepared.run (spentPrepared source whenFalse whenTrue) store c.handle =
        ok ({ source, state := .Refused endpoint }, after) ∧
      after.trace.val = store.trace.val ++ [.RefuseAllowance] ∧
      ∃ claim, Owns after (claim :: frame) := by
  obtain ⟨endpoint, after, hinv, ht, ho⟩ := invoke_spent h true ha (by rw [hprefix]; scalar_tac)
    (by rw [hlt]; scalar_tac) hroom
  refine ⟨endpoint, after, ?_, ht, _, ho⟩
  rw [continuation_run_eq]
  simp only [spentPrepared]
  rw [hinv, bind_tc_ok]
  rfl

/-- Pin: two refused continuation runs on distinct cells commute. Each appends one keyless
`RefuseAllowance` event, so both orders have the same flat trace while their keyed logs differ;
the logs are related by one exchange. -/
theorem continuation_pin (source : vav.owned.continuation.Captured)
    (whenFalse whenTrue : desc.Program) :
    ∃ (ea eb : vave.continuation.Execution) (s1 s2 s1' s2' : desc.Store) (la lb : List desc.Event),
      vave.continuation.Prepared.run (spentPrepared source whenFalse whenTrue) spentStore
        spentFirst.handle = ok (ea, s1) ∧
      vave.continuation.Prepared.run (spentPrepared source whenFalse whenTrue) s1
        spentSecond.handle = ok (eb, s2) ∧
      vave.continuation.Prepared.run (spentPrepared source whenFalse whenTrue) spentStore
        spentSecond.handle = ok (eb, s1') ∧
      vave.continuation.Prepared.run (spentPrepared source whenFalse whenTrue) s1'
        spentFirst.handle = ok (ea, s2') ∧
      s2'.resources = s2.resources ∧ s2'.leases = s2.leases ∧
      s2.trace.val = [.RefuseAllowance, .RefuseAllowance] ∧ s2'.trace.val = s2.trace.val ∧
      Equiv [(0#usize, la), (1#usize, lb)] [(1#usize, lb), (0#usize, la)] ∧
      [(0#usize, la), (1#usize, lb)] ≠ [(1#usize, lb), (0#usize, la)] := by
  obtain ⟨_, s1, h1, ht1, claim, ho1⟩ := spent_run source whenFalse whenTrue spent_owns rfl rfl rfl
    (by simp [spentStore]; scalar_tac)
  obtain ⟨_, s2, h2, ht2, -, -⟩ := spent_run source whenFalse whenTrue
    (ho1.perm (List.Perm.swap _ _ [])) rfl rfl rfl (by rw [ht1]; simp [spentStore]; scalar_tac)
  obtain ⟨s1', s2', la, lb, h3, h4, -, hres, hlea, hla, -, hab, hba, heq⟩ :=
    continuation_comm _ _ (by decide) spent_owns.invariant.shape h1 h2
  have ela : la = [.RefuseAllowance] := by
    rw [ht1] at hla
    exact (List.append_cancel_left hla).symm
  have elb : lb = [.RefuseAllowance] := by
    rw [ht2, ht1, ela] at hab
    simpa [flatten] using hab.symm
  refine ⟨_, _, s1, s2, s1', s2', la, lb, h1, h2, h3, h4, hres, hlea, ?_, ?_, heq, ?_⟩
  · rw [ht2, ht1]
    simp [spentStore]
  · rw [hba, hab, ela, elb]
    rfl
  · intro e
    have := congrArg (fun l => l.head?.map Prod.fst) e
    simp at this

end Desc.Vave.Frame

/-- info: 'Desc.Vave.Frame.setOpt_setOpt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.setOpt_setOpt

/-- info: 'Desc.Vave.Frame.Delta.seq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.Delta.seq

/-- info: 'Desc.Vave.Frame.realizes_seq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.realizes_seq

/-- info: 'Desc.Vave.Frame.realizes_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.realizes_agree

/-- info: 'Desc.Vave.Frame.Local.bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.Local.bind

/-- info: 'Desc.Vave.Frame.Local.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.Local.congr

/-- info: 'Desc.Vave.Frame.local_fail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.local_fail

/-- info: 'Desc.Vave.Frame.invoke_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.invoke_raw

/-- info: 'Desc.Vave.Frame.invoke_of_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.invoke_of_raw

/-- info: 'Desc.Vave.Frame.invoke_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.invoke_local

/-- info: 'Desc.Vave.Frame.invoke_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.invoke_endpoint

/-- info: 'Desc.Vave.Frame.preparedTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.preparedTail

/-- info: 'Desc.Vave.Frame.prepared_run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.prepared_run_eq

/-- info: 'Desc.Vave.Frame.prepared_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.prepared_local

/-- info: 'Desc.Vave.Frame.continuationTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.continuationTail

/-- info: 'Desc.Vave.Frame.continuation_run_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.continuation_run_eq

/-- info: 'Desc.Vave.Frame.continuation_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.continuation_local

/-- info: 'Desc.Vave.Frame.prepared_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.prepared_comm

/-- info: 'Desc.Vave.Frame.continuation_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.continuation_comm

/-- info: 'Desc.Vave.Frame.ready_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.ready_comm

/-- info: 'Desc.Vave.Frame.continuation_ready_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.continuation_ready_comm

/-- info: 'Desc.Vave.Frame.invoke_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.invoke_write

/-- info: 'Desc.Vave.Frame.pinProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.pinProgram

/-- info: 'Desc.Vave.Frame.pinPrepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.pinPrepared

/-- info: 'Desc.Vave.Frame.pin_prepares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.pin_prepares

/-- info: 'Desc.Vave.Frame.pin_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.pin_run

/-- info: 'Desc.Vave.Frame.prepared_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.prepared_pin

/-- info: 'Desc.Vave.Frame.invoke_spent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.invoke_spent

/-- info: 'Desc.Vave.Frame.spentCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.spentCell

/-- info: 'Desc.Vave.Frame.spentStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.spentStore

/-- info: 'Desc.Vave.Frame.spentFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.spentFirst

/-- info: 'Desc.Vave.Frame.spentSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.spentSecond

/-- info: 'Desc.Vave.Frame.spent_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.spent_owns

/-- info: 'Desc.Vave.Frame.spentPrepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.spentPrepared

/-- info: 'Desc.Vave.Frame.spent_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.spent_run

/-- info: 'Desc.Vave.Frame.continuation_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Frame.continuation_pin
