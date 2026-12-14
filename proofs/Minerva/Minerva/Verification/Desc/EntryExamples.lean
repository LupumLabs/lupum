/- Negative pins of the entry postcondition.
   Each pin builds a ghost log or a store pair that the advertised guarantee of `Entry`
   excludes, and shows that `Lawful` rejects it: by a `Stream` premise, or by a named clause.
   The header of `Entry` lists the excluded shapes and their rejecting clauses; this table adds
   the pin for each row.
   | excluded shape | rejecting clause | pin |
   | repeated create and entry of one suspension | `atMostOnce` | `reentry_rejected` |
   | an entry of a suspension consumed before the root | `fresh` | `stale_entry_rejected` |
   | an entry disguised as a wait | `Stream.wait` (`WaitReply`) | `disguised_wait_rejected` |
   | an accepted suspend inside a wait | `Stream.wait` (`WaitReply`) |
     `hidden_create_in_wait_rejected` |
   | an accepted force with discard events | `Stream.enter` (`ReplyEvents`) |
     `entry_events_mismatch_rejected` |
   | an entry whose lease the final store does not consume | `consumed` |
     `unconsumed_entry_rejected` |
   | a hidden creation behind a handle step | `Stream.keep` (`isCreate`) |
     `hidden_create_rejected` |
   | an entry reply on a handle step; a refusal or mismatch with events | `Stream.keep`
     (`HandleReply`) | `handle_entry_rejected` |
   | an accepted advance with events; an accepted close without the close of the slot state;
     a run that leaves another handle | `Stream.keep` (`HandleReply`, `KeepAfter`) |
     `keep_payload_rejected` |
   | a run whose events are not its outcome trace; a run whose outcome trace has a close; a
     run that keeps a resource although its trace has a fault | `Stream.keep`
     (`HandleReply`) | `run_trace_rejected` |
   | a creation whose reply is not its suspend | `Stream.create` | `create_reply_rejected` |
   | a creation of a suspension of another slot; a discard that leaves another handle; a
     creation without a slot state | `Stream.create` (key, slot), `Stream.enter`
     (`EnterAfter`) | `payload_shapes_rejected` |
   | a creation or a wait with events; a wait that switches suspension or slot; a non-entry
     that leaves a handle; an entry on another slot; another suspension while one waits |
     `Stream` premises | `stream_shapes_rejected` |
   | a foreign append at a waiting key | the premise `before = .suspended once` shared by
     `Stream.wait` and `Stream.enter` | `foreign_append_rejected` |
   | a waiting suspension whose final slot changed | `sealed` (`Rel`) |
     `waiting_state_changed_rejected` |
   | a waiting suspension not returned | `sealed` (returned holding) |
     `waiting_not_returned_rejected` |
   | a phantom returned holding; two returned holdings at one key | `returnedKeys` |
     `returned_shapes_rejected` |
   | a block filed under another slot | `keyed` | `misfiled_block_rejected` |
   | a block at a key outside the entry keys | `keys` | `foreign_key_rejected` |
   | ghost events other than the appended events | `trace` | `trace_mismatch_rejected` |
   | a consumed lease made current again | `entryOnce` | `rollback_rejected` |
   | a returned suspension whose lease is consumed | `entryOnce` | `consumed_returned_rejected` |
   | a dropped suspension | `noAbandon` | `suspend_drop_unlawful` |
   | NOT rejected: the fields that the header of `Entry` lists as unconstrained, and a
     generation created in the root with a slot state the store never held | none | none |
   These are Lean theorems over the generated definitions; native adequacy is not claimed. -/
import Minerva.Verification.Desc.Entry

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio
open Desc

namespace Minerva.Verification.Desc.EntryExamples

open Desc.FrameSchedule Desc.Accounting Desc.Entry


/-- Pin: a ghost log in which another command appends at the key of a waiting suspension
before its entry is rejected: no life of the key exists, so no root with this log is lawful. -/
theorem foreign_append_rejected (h h' renewed : desc.Handle) (once : desc.Once)
    (state : desc.State) (slot : Option desc.State) (reply reply' reply'' : Reply)
    (e : desc.Event) (events : List desc.Event) (m : Option (desc.Once × desc.State))
    (start after : desc.Store) (returned : List Holding) :
    ¬ Stream none [⟨h.key, .handle h, .suspended once, some state, reply, []⟩,
        ⟨h.key, .handle h', .handle h', slot, reply', [e]⟩,
        ⟨h.key, .suspended once, .handle renewed, some state, reply'', events⟩] m ∧
      ¬ Lawful start after [⟨h.key, .handle h, .suspended once, some state, reply, []⟩,
        ⟨h.key, .handle h', .handle h', slot, reply', [e]⟩,
        ⟨h.key, .suspended once, .handle renewed, some state, reply'', events⟩]
        [.handle h] returned := by
  have hno : ∀ m, ¬ Stream none [⟨h.key, .handle h, .suspended once, some state, reply, []⟩,
      ⟨h.key, .handle h', .handle h', slot, reply', [e]⟩,
      ⟨h.key, .suspended once, .handle renewed, some state, reply'', events⟩] m := by
    intro m hs
    cases hs with
    | keep _ ha _ _ _ _ => cases ha
    | create _ ha _ _ _ _ hs' =>
      cases ha
      cases hs' with
      | wait hb _ _ _ _ _ => cases hb
      | enter hb _ _ _ _ _ _ => cases hb
  refine ⟨hno m, fun hl => ?_⟩
  obtain ⟨m', hm', -⟩ := hl.sealed (.handle h) (List.mem_singleton_self _)
  have hp : projG h.key [⟨h.key, .handle h, .suspended once, some state, reply, []⟩,
      ⟨h.key, .handle h', .handle h', slot, reply', [e]⟩,
      ⟨h.key, .suspended once, .handle renewed, some state, reply'', events⟩] =
      [⟨h.key, .handle h, .suspended once, some state, reply, []⟩,
        ⟨h.key, .handle h', .handle h', slot, reply', [e]⟩,
        ⟨h.key, .suspended once, .handle renewed, some state, reply'', events⟩] := by
    simp [projG]
  exact hno m' (by simpa [modeOf, Holding.key, hp] using hm')

/-- A block that suspends a handle into `once` on the slot state `state`. -/
def createBlock (h : desc.Handle) (once : desc.Once) (state : desc.State) : GBlock :=
  ⟨h.key, .handle h, .suspended once, some state, .suspend (.Ok once), []⟩

/-- A block that enters `once` by an accepted discard on the slot state `state`. -/
def enterBlock (h : desc.Handle) (once : desc.Once) (state : desc.State) : GBlock :=
  ⟨h.key, .suspended once, .handle once.handle, some state, .discard (.Ok ()),
    [.Close state.key (alloc.vec.Vec.len state.prefix)]⟩

/-- Pin: a ghost log that creates and enters the same suspension twice is a `Stream`, so the
sealing clause alone admits it; `AtMostOnce` rejects it, so no root with this log is lawful. -/
theorem reentry_rejected (h : desc.Handle) (once : desc.Once) (state : desc.State)
    (start after : desc.Store) (entry returned : List Holding) (hk : once.handle.key = h.key) :
    Stream none [createBlock h once state, enterBlock h once state,
        createBlock h once state, enterBlock h once state] none ∧
      ¬ AtMostOnce [createBlock h once state, enterBlock h once state,
        createBlock h once state, enterBlock h once state] ∧
      ¬ Lawful start after [createBlock h once state, enterBlock h once state,
        createBlock h once state, enterBlock h once state] entry returned := by
  have hno : ¬ AtMostOnce [createBlock h once state, enterBlock h once state,
      createBlock h once state, enterBlock h once state] := by
    intro hm
    have := hm once [createBlock h once state] (enterBlock h once state)
      [createBlock h once state, enterBlock h once state] rfl rfl rfl
      (enterBlock h once state) (by simp) rfl
    simp [enterBlock, isEntry] at this
  refine ⟨?_, hno, fun hl => hno hl.atMostOnce⟩
  exact .create rfl rfl rfl rfl rfl hk (.enter rfl rfl rfl rfl rfl rfl
    (.create rfl rfl rfl rfl rfl hk (.enter rfl rfl rfl rfl rfl rfl (.nil none))))

/-- Pin: a log that creates and enters a suspension is a `Stream`, but a root whose entry store
has already consumed the lease is not lawful: the suspension was entered before this root. -/
theorem stale_entry_rejected (h : desc.Handle) (once : desc.Once) (state : desc.State)
    (start after : desc.Store) (entry returned : List Holding) (hk : once.handle.key = h.key)
    (hc : Consumed start once.handle) :
    Stream none [createBlock h once state, enterBlock h once state] none ∧
      ¬ Lawful start after [createBlock h once state, enterBlock h once state] entry returned :=
  ⟨.create rfl rfl rfl rfl rfl hk (.enter rfl rfl rfl rfl rfl rfl (.nil none)),
    fun hl => hl.fresh (enterBlock h once state) (by simp) once rfl rfl hc⟩

/-- A block that keeps a waiting suspension, appends nothing and replies with an accepted
discard: an entry disguised as a wait. -/
def disguisedWait (once : desc.Once) (state : desc.State) : GBlock :=
  ⟨once.handle.key, .suspended once, .suspended once, some state, .discard (.Ok ()), []⟩

/-- Pin: the singleton log of a disguised wait is no `Stream` of the waiting suspension, so a
root that holds the suspension at entry and logs this block is not lawful. -/
theorem disguised_wait_rejected (once : desc.Once) (state : desc.State)
    (m : Option (desc.Once × desc.State)) (start after : desc.Store) (returned : List Holding)
    (hv : desc.Store.view start once.handle = ok (.Ok state)) :
    ¬ Stream (some (once, state)) [disguisedWait once state] m ∧
      ¬ Lawful start after [disguisedWait once state] [.suspended once] returned := by
  have hno : ∀ m, ¬ Stream (some (once, state)) [disguisedWait once state] m := by
    intro m hs
    cases hs with
    | wait _ _ _ _ hw _ => rcases hw with hw | ⟨e, hw | hw⟩ <;> cases hw
    | enter _ ha _ _ _ _ _ => cases ha
  refine ⟨hno m, fun hl => ?_⟩
  obtain ⟨m', hm', -⟩ := hl.sealed (.suspended once) (List.mem_singleton_self _)
  have hp : projG (Holding.suspended once).key [disguisedWait once state] =
      [disguisedWait once state] := by
    simp [projG, disguisedWait, Holding.key]
  rw [hp] at hm'
  exact hno m' (by simpa [modeOf, hv] using hm')

/-- Pin: a wait whose reply is an accepted suspend hides a creation; it is no `Stream`, so a
root that holds the suspension at entry and logs this block is not lawful. -/
theorem hidden_create_in_wait_rejected (once once₂ : desc.Once) (state : desc.State)
    (m : Option (desc.Once × desc.State)) (start after : desc.Store) (returned : List Holding)
    (hv : desc.Store.view start once.handle = ok (.Ok state)) :
    ¬ Stream (some (once, state)) [⟨once.handle.key, .suspended once, .suspended once,
        some state, .suspend (.Ok once₂), []⟩] m ∧
      ¬ Lawful start after [⟨once.handle.key, .suspended once, .suspended once, some state,
        .suspend (.Ok once₂), []⟩] [.suspended once] returned := by
  have hno : ∀ m, ¬ Stream (some (once, state)) [⟨once.handle.key, .suspended once,
      .suspended once, some state, .suspend (.Ok once₂), []⟩] m := by
    intro m hs
    cases hs with
    | wait _ _ _ _ hw _ => rcases hw with hw | ⟨e, hw | hw⟩ <;> cases hw
    | enter _ ha _ _ _ _ _ => cases ha
  refine ⟨hno m, fun hl => ?_⟩
  obtain ⟨m', hm', -⟩ := hl.sealed (.suspended once) (List.mem_singleton_self _)
  have hp : projG (Holding.suspended once).key [⟨once.handle.key, .suspended once,
      .suspended once, some state, .suspend (.Ok once₂), []⟩] =
      [⟨once.handle.key, .suspended once, .suspended once, some state, .suspend (.Ok once₂),
        []⟩] := by
    simp [projG, Holding.key]
  rw [hp] at hm'
  exact hno m' (by simpa [modeOf, hv] using hm')

/-- Pin: a log that creates and enters a suspension is a `Stream`, but a root whose final store
does not consume the entered lease is not lawful. -/
theorem unconsumed_entry_rejected (h : desc.Handle) (once : desc.Once) (state : desc.State)
    (start after : desc.Store) (entry returned : List Holding) (hk : once.handle.key = h.key)
    (hnc : ¬ Consumed after once.handle) :
    Stream none [createBlock h once state, enterBlock h once state] none ∧
      ¬ Lawful start after [createBlock h once state, enterBlock h once state] entry
        returned := by
  refine ⟨.create rfl rfl rfl rfl rfl hk (.enter rfl rfl rfl rfl rfl rfl (.nil none)),
    fun hl => hnc ?_⟩
  exact hl.consumed (enterBlock h once state) (by simp) once rfl rfl

/-- A block that runs an accepted suspend from a handle but records a handle after it: a
hidden creation of a generation. -/
def hiddenCreate (h : desc.Handle) (once : desc.Once) (slot : Option desc.State) : GBlock :=
  ⟨h.key, .handle h, .handle once.handle, slot, .suspend (.Ok once), []⟩

/-- Pin: a log that hides the creation of a generation is no `Stream`, so no root that holds
the handle at entry and logs this block is lawful. -/
theorem hidden_create_rejected (h : desc.Handle) (once : desc.Once) (slot : Option desc.State)
    (m : Option (desc.Once × desc.State)) (start after : desc.Store) (returned : List Holding) :
    ¬ Stream none [hiddenCreate h once slot] m ∧
      ¬ Lawful start after [hiddenCreate h once slot] [.handle h] returned := by
  have hno : ∀ m, ¬ Stream none [hiddenCreate h once slot] m := by
    intro m hs
    cases hs with
    | keep _ _ hc _ _ _ => cases hc
    | create _ ha _ _ _ _ _ => cases ha
  refine ⟨hno m, fun hl => ?_⟩
  obtain ⟨m', hm', -⟩ := hl.sealed (.handle h) (List.mem_singleton_self _)
  have hp : projG (Holding.handle h).key [hiddenCreate h once slot] =
      [hiddenCreate h once slot] := by
    simp [projG, hiddenCreate, Holding.key]
  rw [hp] at hm'
  exact hno m' (by simpa [modeOf] using hm')

/-- Pin: a handle step whose reply is an entry, or a refusal or mismatch that carries events,
is no `Stream`; a root that holds the handle at entry and logs the disguised entry is not
lawful. -/
theorem handle_entry_rejected (h : desc.Handle) (entered : desc.Outcome × Option desc.Handle)
    (r : desc.Refusal) (e : desc.Event) (events : List desc.Event)
    (m : Option (desc.Once × desc.State)) (start after : desc.Store) (returned : List Holding) :
    ¬ Stream none [⟨h.key, .handle h, .handle h, none, .discard (.Ok ()), []⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h, none, .force (.Ok entered), e :: events⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h, none, .run (.Err r), e :: events⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h, none, .mismatch, e :: events⟩] m ∧
      ¬ Lawful start after [⟨h.key, .handle h, .handle h, none, .discard (.Ok ()), []⟩]
        [.handle h] returned := by
  have hno : ∀ m, ¬ Stream none [⟨h.key, .handle h, .handle h, none, .discard (.Ok ()), []⟩]
      m := by
    intro m hs
    cases hs with
    | keep _ _ _ hr _ _ => cases hr
    | create _ ha _ _ _ _ _ => cases ha
  refine ⟨hno m, fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hl => ?_⟩
  · cases hs with
    | keep _ _ _ hr _ _ => cases hr
    | create _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | keep _ _ _ hr _ _ => cases hr
    | create _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | keep _ _ _ hr _ _ => cases hr
    | create _ ha _ _ _ _ _ => cases ha
  · obtain ⟨m', hm', -⟩ := hl.sealed (.handle h) (List.mem_singleton_self _)
    have hp : projG (Holding.handle h).key
        [⟨h.key, .handle h, .handle h, none, .discard (.Ok ()), []⟩] =
        [⟨h.key, .handle h, .handle h, none, .discard (.Ok ()), []⟩] := by
      simp [projG, Holding.key]
    rw [hp] at hm'
    exact hno m' (by simpa [modeOf] using hm')

/-- Pin: handle-step payloads tied to the store: an accepted advance that appends events, an
accepted close without a slot state or without the close of that state, and an accepted run
that leaves another handle than `Holding.ofRun` fixes, are no `Stream`. -/
theorem keep_payload_rejected (h h' renewed : desc.Handle) (o : desc.Outcome)
    (state : desc.State) (e : desc.Event) (events : List desc.Event)
    (m : Option (desc.Once × desc.State)) (hh : h' ≠ h) :
    ¬ Stream none [⟨h.key, .handle h, .handle h, none, .advance (.Ok renewed), e :: events⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h, none, .close (.Ok ()),
        [.Write 0#usize true]⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h, some state, .close (.Ok ()), []⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h', none, .run (.Ok (o, none)), events⟩] m := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · cases hs with
    | keep _ _ _ hr _ _ => cases hr
    | create _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | keep _ _ _ hr _ _ =>
      obtain ⟨st, hst, -⟩ := hr
      cases hst
    | create _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | keep _ _ _ hr _ _ =>
      obtain ⟨st, -, hr⟩ := hr
      cases hr
    | create _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | keep hb _ _ _ ha _ =>
      cases hb
      cases ha
      exact hh rfl
    | create _ ha _ _ _ _ _ => cases ha

/-- Pin: a run block whose events are the trace of its outcome, visible on the slot state, is a
`Stream`. The same block with other events is not; a run whose outcome trace has a close is
not either, so a run cannot close its slot; and a run that keeps a resource although its trace
has a fault is not either. A root that holds the handle at entry and logs the first rejected
block is not lawful. -/
theorem run_trace_rejected (h h₂ : desc.Handle) (o o' o'' : desc.Outcome) (state : desc.State)
    (events : List desc.Event) (m : Option (desc.Once × desc.State)) (start after : desc.Store)
    (returned : List Holding) (hres : o.resource = none) (hvis : Visible state.live o)
    (hne : events ≠ o.trace.val) (hclose : o'.trace.val.any isClose = true)
    (hfault : o''.trace.val.any isFault = true) :
    Stream none [⟨h.key, .handle h, .handle h, some state, .run (.Ok (o, none)),
        o.trace.val⟩] none ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h, some state, .run (.Ok (o, none)), events⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h, some state, .run (.Ok (o', none)),
        o'.trace.val⟩] m ∧
      ¬ Stream none [⟨h.key, .handle h, .handle h₂, some state, .run (.Ok (o'', some h₂)),
        o''.trace.val⟩] m ∧
      ¬ Lawful start after [⟨h.key, .handle h, .handle h, some state, .run (.Ok (o, none)),
        events⟩] [.handle h] returned := by
  have hno : ∀ m, ¬ Stream none [⟨h.key, .handle h, .handle h, some state,
      .run (.Ok (o, none)), events⟩] m := by
    intro m hs
    cases hs with
    | keep _ _ _ hr _ _ => exact hne hr.1
    | create _ ha _ _ _ _ _ => cases ha
  refine ⟨.keep rfl rfl rfl ⟨rfl, by simp [hres], state, rfl, hvis⟩ rfl (.nil none), hno m,
    fun hs => ?_, fun hs => ?_, fun hl => ?_⟩
  · cases hs with
    | keep _ _ _ hr _ _ =>
      obtain ⟨-, -, st, hst, hv⟩ := hr
      cases hst
      rw [hv.1] at hclose
      cases hclose
    | create _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | keep _ _ _ hr _ _ =>
      obtain ⟨-, hsome, st, hst, hv⟩ := hr
      cases hst
      rw [hv.2.1.1 hfault] at hsome
      cases hsome
    | create _ ha _ _ _ _ _ => cases ha
  obtain ⟨m', hm', -⟩ := hl.sealed (.handle h) (List.mem_singleton_self _)
  have hp : projG (Holding.handle h).key
      [⟨h.key, .handle h, .handle h, some state, .run (.Ok (o, none)), events⟩] =
      [⟨h.key, .handle h, .handle h, some state, .run (.Ok (o, none)), events⟩] := by
    simp [projG, Holding.key]
  rw [hp] at hm'
  exact hno m' (by simpa [modeOf] using hm')

/-- Pin: a block filed under a key other than the slot of its holding is not lawful, so the
events of a waiting suspension cannot be filed under another key. -/
theorem misfiled_block_rejected (b : GBlock) (start after : desc.Store)
    (entry returned : List Holding) (hk : b.key ≠ b.before.key) :
    ¬ Lawful start after [b] entry returned :=
  fun hl => hk (hl.keyed b (List.mem_singleton_self _))

/-- A block that enters `once` with an accepted force reply but records the close of a
discard. -/
def forceClose (h h' : desc.Handle) (once : desc.Once) (state : desc.State)
    (entered : desc.Outcome × Option desc.Handle) : GBlock :=
  ⟨h.key, .suspended once, .handle h', some state, .force (.Ok entered),
    [.Close state.key (alloc.vec.Vec.len state.prefix)]⟩

/-- Pin: an accepted force whose events are a close is no `Stream`: an accepted body run never
emits a close, so the events do not match the reply kind, and no root with this log is
lawful. -/
theorem entry_events_mismatch_rejected (h h' : desc.Handle) (once : desc.Once)
    (state : desc.State) (entered : desc.Outcome × Option desc.Handle)
    (m : Option (desc.Once × desc.State)) (start after : desc.Store) (returned : List Holding) :
    ¬ Stream none [createBlock h once state, forceClose h h' once state entered] m ∧
      ¬ Lawful start after [createBlock h once state, forceClose h h' once state entered]
        [.handle h] returned := by
  have hno : ∀ m, ¬ Stream none [createBlock h once state, forceClose h h' once state entered]
      m := by
    intro m hs
    simp only [createBlock, forceClose] at hs
    cases hs with
    | keep _ ha _ _ _ _ => cases ha
    | create _ ha hsl _ _ _ hs' =>
      cases ha
      cases hsl
      cases hs' with
      | wait _ ha _ _ _ _ => cases ha
      | enter _ _ _ _ hev _ _ =>
        obtain ⟨o, ho, hev, -, -⟩ := hev
        have hc := (run_admitted_visible ho).1
        rw [← hev] at hc
        simp [isClose] at hc
  refine ⟨hno m, fun hl => ?_⟩
  obtain ⟨m', hm', -⟩ := hl.sealed (.handle h) (List.mem_singleton_self _)
  have hp : projG (Holding.handle h).key
      [createBlock h once state, forceClose h h' once state entered] =
      [createBlock h once state, forceClose h h' once state entered] := by
    simp [projG, createBlock, forceClose, Holding.key]
  rw [hp] at hm'
  exact hno m' (by simpa [modeOf] using hm')

/-- The returned holding at the key of a suspension held at entry, after an empty log, is that
suspension viewed with its saved state. -/
theorem waiting_end {once : desc.Once} {state : desc.State} {start after : desc.Store}
    {returned : List Holding} (hv : desc.Store.view start once.handle = ok (.Ok state))
    (hl : Lawful start after [] [.suspended once] returned) :
    Holding.suspended once ∈ returned ∧ desc.Store.view after once.handle = ok (.Ok state) := by
  obtain ⟨m, hm, y, hy, -, hrel⟩ := hl.sealed (.suspended once) (List.mem_singleton_self _)
  have hmode : modeOf start (.suspended once) = some (once, state) := by simp [modeOf, hv]
  rw [hmode] at hm
  have hp : projG (Holding.suspended once).key [] = [] := rfl
  rw [hp] at hm
  cases hm
  cases y with
  | handle _ => cases hrel
  | suspended once' =>
    obtain ⟨st, he, hv'⟩ := hrel
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hy, hv'⟩

/-- Pin: a suspension held at entry that waits through an empty log is not lawful when the
final store views its slot with another state. -/
theorem waiting_state_changed_rejected (once : desc.Once) (state state' : desc.State)
    (start after : desc.Store) (returned : List Holding)
    (hv : desc.Store.view start once.handle = ok (.Ok state))
    (hv' : desc.Store.view after once.handle = ok (.Ok state')) (hne : state' ≠ state) :
    ¬ Lawful start after [] [.suspended once] returned := by
  intro hl
  have := (waiting_end hv hl).2
  rw [hv'] at this
  exact hne (by simpa using this)

/-- Pin: a suspension held at entry that waits through an empty log is not lawful when the
root does not return it. -/
theorem waiting_not_returned_rejected (once : desc.Once) (state : desc.State)
    (start after : desc.Store) (returned : List Holding)
    (hv : desc.Store.view start once.handle = ok (.Ok state))
    (hr : Holding.suspended once ∉ returned) :
    ¬ Lawful start after [] [.suspended once] returned :=
  fun hl => hr (waiting_end hv hl).1

/-- Pin: the returned holdings of a lawful root have distinct entry keys: a phantom holding at
another key, or a second holding at one key, is rejected. -/
theorem returned_shapes_rejected (start after : desc.Store) (ghost : List GBlock)
    (entry returned : List Holding) :
    ((∃ y ∈ returned, y.key ∉ entry.map Holding.key) → ¬ Lawful start after ghost entry returned) ∧
      (¬ (returned.map Holding.key).Nodup → ¬ Lawful start after ghost entry returned) := by
  refine ⟨fun ⟨y, hy, hk⟩ hl => hk (hl.returnedKeys.2 y hy), fun hn hl => hn hl.returnedKeys.1⟩

/-- Pin: a block from a handle to a suspension whose reply is not the accepted suspend that
returns it is no `Stream`, so no root with this log is lawful. -/
theorem create_reply_rejected (h : desc.Handle) (once : desc.Once) (slot : Option desc.State)
    (reply : Reply) (hr : reply ≠ .suspend (.Ok once)) (m : Option (desc.Once × desc.State))
    (start after : desc.Store) (returned : List Holding) :
    ¬ Stream none [⟨h.key, .handle h, .suspended once, slot, reply, []⟩] m ∧
      ¬ Lawful start after [⟨h.key, .handle h, .suspended once, slot, reply, []⟩] [.handle h]
        returned := by
  have hno : ∀ m, ¬ Stream none [⟨h.key, .handle h, .suspended once, slot, reply, []⟩] m := by
    intro m hs
    cases hs with
    | keep _ ha _ _ _ _ => cases ha
    | create _ ha _ _ hrep _ _ =>
      cases ha
      exact hr hrep
  refine ⟨hno m, fun hl => ?_⟩
  obtain ⟨m', hm', -⟩ := hl.sealed (.handle h) (List.mem_singleton_self _)
  have hp : projG (Holding.handle h).key [⟨h.key, .handle h, .suspended once, slot, reply, []⟩] =
      [⟨h.key, .handle h, .suspended once, slot, reply, []⟩] := by
    simp [projG, Holding.key]
  rw [hp] at hm'
  exact hno m' (by simpa [modeOf] using hm')

/-- Pin: reply payloads tied to their blocks: a creation of a suspension of another slot, an
accepted discard that leaves another handle than the suspension's, and a creation without a
slot state, are no `Stream`. -/
theorem payload_shapes_rejected (h h' : desc.Handle) (once : desc.Once) (state : desc.State)
    (m : Option (desc.Once × desc.State)) (k : Std.Usize) (hk : once.handle.key ≠ h.key)
    (hh : h' ≠ once.handle) :
    ¬ Stream none [⟨k, .handle h, .suspended once, some state, .suspend (.Ok once), []⟩] m ∧
      ¬ Stream (some (once, state)) [⟨k, .suspended once, .handle h', some state,
        .discard (.Ok ()), [.Close state.key (alloc.vec.Vec.len state.prefix)]⟩] m ∧
      ¬ Stream none [⟨k, .handle h, .suspended once, none, .suspend (.Ok once), []⟩] m := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · cases hs with
    | keep _ ha _ _ _ _ => cases ha
    | create hb ha _ _ _ hkey _ =>
      cases hb
      cases ha
      exact hk hkey
  · cases hs with
    | wait _ ha _ _ _ _ => cases ha
    | enter _ _ _ _ _ ha _ =>
      cases ha
      exact hh rfl
  · cases hs with
    | keep _ ha _ _ _ _ => cases ha
    | create _ _ hsl _ _ _ _ => cases hsl

/-- Pin: the remaining excluded shapes of one block, each rejected by a premise of the
`Stream` rules: a creation that appends events, a wait that appends events, a wait that
switches to another suspension, a non-entry that leaves a handle, a wait or an entry on
another slot state, and a block of another suspension while one waits. -/
theorem stream_shapes_rejected (h h' : desc.Handle) (once once' : desc.Once)
    (state : desc.State) (slot : Option desc.State) (reply : Reply) (e : desc.Event)
    (events : List desc.Event) (m : Option (desc.Once × desc.State)) (k : Std.Usize)
    (hne : once' ≠ once) (hslot : slot ≠ some state) (hr : isEntry reply = false) :
    ¬ Stream none [⟨k, .handle h, .suspended once, some state, .suspend (.Ok once),
        e :: events⟩] m ∧
      ¬ Stream (some (once, state)) [⟨k, .suspended once, .suspended once, some state, reply,
        e :: events⟩] m ∧
      ¬ Stream (some (once, state)) [⟨k, .suspended once, .suspended once', some state, reply,
        []⟩] m ∧
      ¬ Stream (some (once, state)) [⟨k, .suspended once, .handle h', some state, reply,
        events⟩] m ∧
      ¬ Stream (some (once, state)) [⟨k, .suspended once, .suspended once, slot, reply, []⟩] m ∧
      ¬ Stream (some (once, state)) [⟨k, .suspended once, .handle h', slot, reply, events⟩] m ∧
      ¬ Stream (some (once, state)) [⟨k, .suspended once', .suspended once', some state, reply,
        []⟩] m := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_,
    fun hs => ?_⟩
  · cases hs with
    | keep _ ha _ _ _ _ => cases ha
    | create _ _ _ hev _ _ _ => cases hev
  · cases hs with
    | wait _ _ _ hev _ _ => cases hev
    | enter _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | wait _ ha _ _ _ _ => cases ha; exact hne rfl
    | enter _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | wait _ ha _ _ _ _ => cases ha
    | enter _ _ _ he _ _ _ => rw [hr] at he; cases he
  · cases hs with
    | wait _ _ hs' _ _ _ => exact hslot hs'
    | enter _ ha _ _ _ _ _ => cases ha
  · cases hs with
    | wait _ ha _ _ _ _ => cases ha
    | enter _ _ hs' _ _ _ _ => exact hslot hs'
  · cases hs with
    | wait hb _ _ _ _ _ => cases hb; exact hne rfl
    | enter hb _ _ _ _ _ _ => cases hb; exact hne rfl

/-- Pin: a root whose ghost log records other events than the final store appended is not
lawful. -/
theorem trace_mismatch_rejected (start after : desc.Store) (ghost : List GBlock)
    (entry returned : List Holding)
    (ht : after.trace.val ≠ start.trace.val ++ flatten (ghost.map GBlock.block)) :
    ¬ Lawful start after ghost entry returned :=
  fun hl => ht hl.trace

/-- Pin: a root whose final store makes a consumed lease current again is not lawful. -/
theorem rollback_rejected (handle : desc.Handle) (start after : desc.Store)
    (ghost : List GBlock) (entry returned : List Holding) (hc : Consumed start handle)
    (hn : ¬ Consumed after handle) : ¬ Lawful start after ghost entry returned :=
  fun hl => hn (hl.entryOnce.1 handle hc)

/-- Pin: a root that returns a suspension whose lease the final store has consumed is not
lawful. -/
theorem consumed_returned_rejected (once : desc.Once) (start after : desc.Store)
    (ghost : List GBlock) (entry returned : List Holding)
    (hm : Holding.suspended once ∈ returned) (hc : Consumed after once.handle) :
    ¬ Lawful start after ghost entry returned :=
  fun hl => hl.entryOnce.2 once hm hc

/-- Pin: a root whose ghost log has a block at a key outside its entry keys is not lawful. -/
theorem foreign_key_rejected (b : GBlock) (start after : desc.Store) (ghost : List GBlock)
    (entry returned : List Holding) (hb : b ∈ ghost) (hk : b.key ∉ entry.map Holding.key) :
    ¬ Lawful start after ghost entry returned :=
  fun hl => hk (hl.keys b hb)

/-- Pin: a root that suspends and drops the suspension is not lawful; the root that returns
the suspension is lawful. -/
theorem suspend_drop_unlawful {store : desc.Store} {claim : Claim} {frame : List Claim}
    {program : desc.Program} {env : alloc.vec.Vec Bool} (h : Owns store (claim :: frame))
    (hlt : claim.handle.lease.val < U64.max) (hlen : env.val.length = program.arity.val) :
    ∃ once after, desc.Once.suspend store program claim.handle env = ok (.Ok once, after) ∧
      ¬ Lawful store after [⟨claim.handle.key, .handle claim.handle, .suspended once,
        store.resources.val[claim.handle.key.val]?, .suspend (.Ok once), appended store after⟩]
        [.handle claim.handle] [] ∧
      Lawful store after [⟨claim.handle.key, .handle claim.handle, .suspended once,
        store.resources.val[claim.handle.key.val]?, .suspend (.Ok once), appended store after⟩]
        [.handle claim.handle] [.suspended once] := by
  obtain ⟨once, after, hs, -, hna, hok⟩ := suspend_drop_abandons h hlt hlen
  have hwf := h.invariant.shape
  obtain ⟨δ, -, hδ, -⟩ := suspend_local program claim.handle env store _ _ hwf hs
  have hstep : step (.suspend program env) (.handle claim.handle) store =
      ok ((.suspend (.Ok once), .suspended once), after) := by
    simp only [step, hs, bind_tc_ok]
    rfl
  obtain ⟨state, hv, hslot, happ⟩ := step_handle_suspends hwf hstep
  have hkey : once.handle.key = claim.handle.key := step_key hwf hstep
  refine ⟨once, after, hs, fun hl => hna hl.noAbandon, ⟨hok,
    ⟨fun _ hc => hc.mono (suspend_lease hwf hs), fun o hm hc => ?_⟩, ?_, ?_,
    ⟨by simp, by simp [Holding.key, hkey]⟩,
    AtMostOnce.of_no_entry (by simp [isEntry]), by simp [Holding.key],
    fun b hb _ _ hent => by rw [List.mem_singleton] at hb; subst hb; simp [isEntry] at hent,
    by simp [flatten, GBlock.block, hδ.trace, appended_eq hδ.trace],
    fun b hb _ _ hent => by rw [List.mem_singleton] at hb; subst hb; simp [isEntry] at hent⟩⟩
  · rw [List.mem_singleton] at hm
    cases hm
    exact hc.not_current (view_ok (hδ.wf hwf) hv).1
  · intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact List.mem_singleton_self _
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    refine ⟨some (once, state), ?_, .suspended once, List.mem_singleton_self _, hkey, state, rfl,
      hv⟩
    simp only [modeOf, Holding.key, projG, List.filter_cons, decide_true, ↓reduceIte,
      List.filter_nil]
    exact .create rfl rfl hslot happ rfl hkey (.nil _)

end Minerva.Verification.Desc.EntryExamples

/-- info: 'Minerva.Verification.Desc.EntryExamples.foreign_append_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.foreign_append_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.createBlock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.createBlock

/-- info: 'Minerva.Verification.Desc.EntryExamples.enterBlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.enterBlock

/-- info: 'Minerva.Verification.Desc.EntryExamples.reentry_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.reentry_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.stale_entry_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.stale_entry_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.disguisedWait' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.disguisedWait

/-- info: 'Minerva.Verification.Desc.EntryExamples.disguised_wait_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.disguised_wait_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.hidden_create_in_wait_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.hidden_create_in_wait_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.unconsumed_entry_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.unconsumed_entry_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.hiddenCreate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.hiddenCreate

/-- info: 'Minerva.Verification.Desc.EntryExamples.hidden_create_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.hidden_create_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.handle_entry_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.handle_entry_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.keep_payload_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.keep_payload_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.run_trace_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.run_trace_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.misfiled_block_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.misfiled_block_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.forceClose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.forceClose

/-- info: 'Minerva.Verification.Desc.EntryExamples.entry_events_mismatch_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.entry_events_mismatch_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.waiting_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.waiting_end

/-- info: 'Minerva.Verification.Desc.EntryExamples.waiting_state_changed_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.waiting_state_changed_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.waiting_not_returned_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.waiting_not_returned_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.returned_shapes_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.returned_shapes_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.create_reply_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.create_reply_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.payload_shapes_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.payload_shapes_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.stream_shapes_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.stream_shapes_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.trace_mismatch_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.trace_mismatch_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.rollback_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.rollback_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.consumed_returned_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.consumed_returned_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.foreign_key_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.foreign_key_rejected

/-- info: 'Minerva.Verification.Desc.EntryExamples.suspend_drop_unlawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.EntryExamples.suspend_drop_unlawful
