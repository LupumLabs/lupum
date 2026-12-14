/- Linear accounting of store schedules at generated code.
   Aeneas erases Rust drops and `desc.Handle` is `Copy`, so the generated code does not show a
   dropped owner. This module states linearity as a postcondition over the final store, the
   keyed ghost log and the returned holdings. Each key is in one of four classes (`Disposed`):
   held (a returned holding has the current lease of a live slot), closed (the slot is dead
   and its block has a close), stranded (the slot is live, no lease returns, and its block has
   a fault) and abandoned (the slot is live, no lease returns, and there is no fault: a Rust
   drop). The classes are exclusive (`disposed_unique`). They are exhaustive on slots that are
   live or closed in the log (`disposed_total`).
   From a live entry, every accepted schedule, and every prefix by its own induction, puts each
   key that is live at entry in the class `classOf` of its log projection and the returned keys
   (`exec_accounting`, `exec_prefix_accounting`). No schedule command abandons: the abandoned
   keys are exactly the unclaimed frame (`exec_no_abandon`, `exec_abandoned_iff`). `NoAbandon`
   is the postcondition that a client root proves. `Once.discard` meets it; a root that drops a
   suspension fails it. A fault strands its key, and no later step closes it
   (`exec_stranded_stays`).
   The induction has no capacity premise. It reads the generated run by partial correctness:
   an accepted run never emits a close, emits a fault exactly when it returns no resource, and
   keeps liveness (`run_admitted_visible`). Schedules allocate nothing (`exec_slots`). An
   allocation before a schedule enters its key through `Owns.allocate` (`allocate_start`). -/
import Desc.FrameSchedule

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio
open Desc

namespace Minerva.Verification.Desc.Accounting

open Desc.FrameSchedule

/-! ## Partial correctness of the generated run -/

/-- Inversion of an accepted bind. -/
theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ok a => exact ⟨a, rfl, by simpa using h⟩
  | fail _ => cases h
  | div => cases h

/-- The event closes a resource. -/
def isClose : desc.Event → Bool
  | .Close _ _ => true
  | _ => false

/-- The event is a fault. -/
def isFault : desc.Event → Bool
  | .Fault => true
  | _ => false

/-- An accepted fault replay loop keeps liveness. -/
theorem fault_loop_live (outcome : desc.Outcome) :
    ∀ (n : ℕ) (state : desc.State) (index : Std.Usize) (after : desc.State),
      outcome.trace.val.length - index.val = n →
      desc.private_after_fault_loop outcome state index = ok after → after.live = state.live := by
  intro n
  induction n with
  | zero =>
    intro state index after hn h
    unfold desc.private_after_fault_loop at h
    rw [loop.eq_1] at h
    have hge : ¬ index < alloc.vec.Vec.len outcome.trace := by
      rw [UScalar.lt_equiv]; simp; omega
    simp only [desc.private_after_fault_loop.body, hge, if_false] at h
    cases h
    rfl
  | succ n ih =>
    intro state index after hn h
    unfold desc.private_after_fault_loop at h
    rw [loop.eq_1] at h
    have hlt' : index.val < outcome.trace.val.length := by omega
    have hlt : index < alloc.vec.Vec.len outcome.trace := by
      rw [UScalar.lt_equiv]; simpa using hlt'
    simp only [desc.private_after_fault_loop.body, hlt, if_true, vec_index _ _ hlt', bind_tc_ok] at h
    obtain ⟨i1, hi, hiv⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by have := outcome.trace.property; scalar_tac))
    have hi' : i1.val = index.val + 1 := by simpa using hiv
    split at h
    · rename_i r hr
      obtain ⟨state1, hs1, hrest⟩ := bind_ok hr
      obtain ⟨i2, hi2, hcont⟩ := bind_ok hrest
      rw [hi] at hi2
      cases hi2
      cases hcont
      have hl : state1.live = state.live := by
        split at hs1
        · obtain ⟨_, -, h1⟩ := bind_ok hs1
          obtain ⟨_, -, h2⟩ := bind_ok h1
          obtain ⟨_, -, h3⟩ := bind_ok h2
          cases h3
          rfl
        all_goals (cases hs1; rfl)
      exact (ih state1 i1 after (by omega) h).trans hl
    all_goals cases h

/-- A fault replay keeps liveness. -/
theorem fault_live {outcome : desc.Outcome} {before after : desc.State}
    (h : desc.private_after_fault outcome before = ok after) : after.live = before.live := by
  simp only [desc.private_after_fault, state_clone, bind_tc_ok] at h
  exact fault_loop_live outcome _ before 0#usize after rfl h

/-- The visible facts of an outcome: no close, a fault exactly when no resource returns, and
a returned resource with the given liveness. -/
def Visible (live : Bool) (o : desc.Outcome) : Prop :=
  o.trace.val.any isClose = false ∧ (o.trace.val.any isFault = true ↔ o.resource = none) ∧
    ∀ s, o.resource = some s → s.live = live

theorem single_val {α : Type} {x : α} {v : alloc.vec.Vec α} (h : desc.single x = ok v) :
    v.val = [x] := by
  obtain ⟨v', hv', hp⟩ := single_spec x
  rw [hv'] at h
  cases h
  exact hp

theorem pair_val {α : Type} {x y : α} {v : alloc.vec.Vec α} (h : desc.pair x y = ok v) :
    v.val = [x, y] := by
  obtain ⟨v', hv', hp⟩ := pair_spec x y
  rw [hv'] at h
  cases h
  exact hp

/-- One primitive step keeps liveness; a stopped step shows its fault and never closes. -/
theorem primitive_visible {step : desc.Step} {env : Slice Bool} {prior : desc.Packet}
    {state : desc.State} {sr : desc.StepResult} (h : desc.primitive step env prior state = ok sr) :
    match sr with
    | .Returned _ next => next.live = state.live
    | .Stopped o => Visible state.live o := by
  unfold desc.primitive at h
  obtain ⟨bit, -, h⟩ := bind_ok h
  obtain ⟨refusal, hr, h⟩ := bind_ok h
  split at h
  · obtain ⟨i, -, h⟩ := bind_ok h
    obtain ⟨v, -, h⟩ := bind_ok h
    obtain ⟨i1, -, h⟩ := bind_ok h
    simp only [state_clone, bind_tc_ok] at h
    split at h
    · cases h
      rfl
    · obtain ⟨v1, -, h⟩ := bind_ok h
      obtain ⟨v2, hv2, h⟩ := bind_ok h
      cases h
      refine ⟨?_, ?_, ?_⟩ <;> simp [pair_val hv2, isClose, isFault]
    · obtain ⟨v1, hv1, h⟩ := bind_ok h
      cases h
      refine ⟨?_, ?_, ?_⟩ <;> simp [pair_val hv1, isClose, isFault]
  · rename_i event
    simp only [state_clone, bind_tc_ok] at h
    obtain ⟨v, -, h⟩ := bind_ok h
    obtain ⟨v1, hv1, h⟩ := bind_ok h
    cases h
    have he : event = .RefuseAllowance ∨ event = .RefuseEpoch := by
      split at hr
      · cases hr; exact .inl rfl
      · split at hr
        · cases hr; exact .inr rfl
        · cases hr
    refine ⟨?_, ?_, ?_⟩ <;> rcases he with rfl | rfl <;> simp [single_val hv1, isClose, isFault]

/-- The loop invariant of the generated run: liveness, no close, and a fault exactly when
the stopped outcome returns no resource. -/
def LoopVisible (live0 live : Bool) (trace : List desc.Event) (stopped : Option desc.Outcome) :
    Prop :=
  live = live0 ∧ trace.any isClose = false ∧
    (trace.any isFault = true ↔ ∃ o, stopped = some o ∧ o.resource = none) ∧
    ∀ o, stopped = some o → Visible live0 o

/-- One unfolding of the generated run loop. -/
theorem run_loop_unfold (program : desc.Program) (env : Slice Bool) i i1 v i2 b b1 s w history trace
    index stopped :
    desc.run_admitted_loop program env i i1 v i2 b b1 s w history trace index stopped =
      match desc.run_admitted_loop.body program env i i1 v i2 b b1 s w history trace index stopped with
      | ok (cont x) => desc.run_admitted_loop program env x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2
      | ok (done y) => ok y
      | fail e => fail e
      | div => div := by
  unfold desc.run_admitted_loop
  rw [loop.eq_1]
  dsimp only
  rcases desc.run_admitted_loop.body program env i i1 v i2 b b1 s w history trace index stopped with
    (_ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _⟩⟩ | _) | _ | _ <;> rfl

/-- An accepted run loop keeps the invariant. -/
theorem run_loop_visible (program : desc.Program) (env : Slice Bool) (live0 : Bool) :
    ∀ (n : ℕ) i i1 v i2 b b1 s w history trace (index : Std.Usize) stopped r,
      program.steps.val.length - index.val = n →
      desc.run_admitted_loop program env i i1 v i2 b b1 s w history trace index stopped = ok r →
      LoopVisible live0 b trace.val stopped →
      LoopVisible live0 r.2.2.2.2.1 r.2.2.2.2.2.2.1.val r.2.2.2.2.2.2.2 := by
  intro n
  induction n with
  | zero =>
    intro i i1 v i2 b b1 s w history trace index stopped r hn h hq
    rw [run_loop_unfold] at h
    have hge : ¬ index < alloc.vec.Vec.len program.steps := by
      rw [UScalar.lt_equiv]; simp; omega
    simp only [desc.run_admitted_loop.body, hge, if_false] at h
    cases h
    exact hq
  | succ n ih =>
    intro i i1 v i2 b b1 s w history trace index stopped r hn h hq
    rw [run_loop_unfold] at h
    have hlt' : index.val < program.steps.val.length := by omega
    have hlt : index < alloc.vec.Vec.len program.steps := by
      rw [UScalar.lt_equiv]; simpa using hlt'
    cases hbody : desc.run_admitted_loop.body program env i i1 v i2 b b1 s w history trace index
      stopped with
    | fail _ => rw [hbody] at h; cases h
    | div => rw [hbody] at h; cases h
    | ok cf =>
    rw [hbody] at h
    simp only [desc.run_admitted_loop.body, hlt, if_true] at hbody
    cases stopped with
    | some o =>
      simp only [core.option.Option.is_none] at hbody
      cases hbody
      cases h
      exact hq
    | none =>
      obtain ⟨hb, hc, hf, -⟩ := hq
      simp only [core.option.Option.is_none, vec_index _ _ hlt', state_clone,
        bind_tc_ok] at hbody
      obtain ⟨sr, hsr, hrest⟩ := bind_ok hbody
      have hv := primitive_visible hsr
      obtain ⟨tuple, htuple, hrest⟩ := bind_ok hrest
      obtain ⟨index1, hindex, hcont⟩ := bind_ok hrest
      cases hcont
      have hnext : index1.val = index.val + 1 := by
        obtain ⟨j, hj, hjv⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by have := program.steps.property; scalar_tac))
        rw [hj] at hindex
        cases hindex
        simpa using hjv
      cases sr with
      | Returned packet next =>
        obtain ⟨trace2, htr, h1⟩ := bind_ok htuple
        obtain ⟨p, -, h1⟩ := bind_ok h1
        obtain ⟨history2, -, h1⟩ := bind_ok h1
        cases h1
        simp only at hv
        refine ih _ _ _ _ _ _ _ _ _ _ index1 _ r (by omega) h ⟨hv.trans hb, ?_, ?_, by simp⟩
        · simp [push_ok htr, hc, isClose]
        · simpa [push_ok htr, isFault] using hf
      | Stopped o =>
        obtain ⟨trace2, htr, h1⟩ := bind_ok htuple
        obtain ⟨history2, -, h1⟩ := bind_ok h1
        cases h1
        simp only at hv
        have ht2 : trace2.val = trace.val ++ o.trace.val := by
          simpa [deref_val] using append_all_ok htr
        have hnf : trace.val.any isFault = false := by
          cases hx : trace.val.any isFault
          · rfl
          · obtain ⟨_, he, _⟩ := hf.1 hx
            cases he
        refine ih _ _ _ _ _ _ _ _ _ _ index1 _ r (by omega) h ⟨hb, ?_, ?_, ?_⟩
        · simp only [ht2, List.any_append, hc, hv.1, Bool.or_self]
        · simp only [ht2, List.any_append, hnf, Bool.false_or, hv.2.1, Option.some.injEq,
            exists_eq_left']
        · intro o' ho'
          cases ho'
          exact hb ▸ hv

/-- The generated run never emits a close, emits a fault exactly when it returns no resource,
and returns a resource with the input liveness. -/
theorem run_admitted_visible {program : desc.Program} {env : Slice Bool} {state : desc.State}
    {o : desc.Outcome} (h : desc.run_admitted program env state = ok o) : Visible state.live o := by
  unfold desc.run_admitted at h
  simp only [state_clone, bind_tc_ok] at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  have hq := run_loop_visible program env state.live _ _ _ _ _ _ _ _ _ _ _ _ _ r rfl hr
    ⟨rfl, rfl, by simp, by simp⟩
  obtain ⟨i, i1, v, i2, b, history, trace, stopped⟩ := r
  obtain ⟨hb, hc, hf, hs⟩ := hq
  simp only at hb hc hf hs h
  cases stopped with
  | none =>
    cases h
    refine ⟨hc, ?_, ?_⟩
    · simpa using hf
    · intro s hs'
      cases hs'
      exact hb
  | some o' =>
    cases h
    obtain ⟨-, -, hl⟩ := hs o' rfl
    refine ⟨hc, ?_, hl⟩
    simpa using hf

/-! ## The four classes -/

/-- The events of one key in a keyed log, in order. -/
def keyEvents (log : List Block) (key : Std.Usize) : List desc.Event := (project key log).flatten

/-- The keyed log closes the key. -/
abbrev Closes (log : List Block) (key : Std.Usize) : Prop := (keyEvents log key).any isClose = true

/-- The keyed log records a fault at the key. -/
abbrev Faults (log : List Block) (key : Std.Usize) : Prop := (keyEvents log key).any isFault = true

/-- The liveness of a slot; a key off the store is not live. -/
def liveAt (store : desc.Store) (key : Std.Usize) : Bool :=
  match store.resources.val[key.val]? with
  | some state => state.live
  | none => false

/-- The handle a holding carries. -/
def token : Holding → desc.Handle
  | .handle held => held
  | .suspended once => once.handle

theorem token_key (holding : Holding) : (token holding).key = holding.key := by
  cases holding <;> rfl

/-- A returned holding carries the current lease of the key. -/
def HeldAt (store : desc.Store) (returned : List Holding) (key : Std.Usize) : Prop :=
  ∃ x ∈ returned, x.key = key ∧ Current store (token x)

/-- The four dispositions of a key at the end of a run. -/
inductive Disposition where
  | held
  | closed
  | stranded
  | abandoned
  deriving DecidableEq, Repr

/-- The disposition of a key, read from the final store, the keyed log and the returned
holdings. `abandoned` is a live key with no returned lease and no fault: a Rust drop. -/
def Disposed (store : desc.Store) (log : List Block) (returned : List Holding) (key : Std.Usize) :
    Disposition → Prop
  | .held => liveAt store key = true ∧ HeldAt store returned key
  | .closed => liveAt store key = false ∧ Closes log key
  | .stranded => liveAt store key = true ∧ ¬ HeldAt store returned key ∧ Faults log key
  | .abandoned => liveAt store key = true ∧ ¬ HeldAt store returned key ∧ ¬ Faults log key

/-- The classes are mutually exclusive. -/
theorem disposed_unique {store : desc.Store} {log : List Block} {returned : List Holding}
    {key : Std.Usize} {d d' : Disposition} (h : Disposed store log returned key d)
    (h' : Disposed store log returned key d') : d = d' := by
  cases d <;> cases d' <;> simp only [Disposed] at h h' <;> first
    | rfl
    | (exfalso; rw [h.1] at h'; exact absurd h'.1 (by decide))
    | (exfalso; exact h'.2.1 h.2)
    | (exfalso; exact h.2.1 h'.2)
    | (exfalso; exact h'.2.2 h.2.2)
    | (exfalso; exact h.2.2 h'.2.2)

/-- The classes are exhaustive on every slot that is live or closed in the log. A slot that
is dead with no close in this log was closed before the log began and has no class. -/
theorem disposed_total {store : desc.Store} {log : List Block} {returned : List Holding}
    {key : Std.Usize} (h : liveAt store key = true ∨ Closes log key) :
    ∃ d, Disposed store log returned key d := by
  cases hl : liveAt store key
  · exact ⟨.closed, hl, h.resolve_left (by simp [hl])⟩
  · by_cases hh : HeldAt store returned key
    · exact ⟨.held, hl, hh⟩
    · by_cases hf : Faults log key
      · exact ⟨.stranded, hl, hh, hf⟩
      · exact ⟨.abandoned, hl, hh, hf⟩

/-- The class a run assigns, from the key's log projection and the returned keys only. -/
def classOf (log : List Block) (keys : List Std.Usize) (key : Std.Usize) : Disposition :=
  if Closes log key then .closed
  else if Faults log key then .stranded
  else if key ∈ keys then .held
  else .abandoned

theorem classOf_closed {log : List Block} {keys : List Std.Usize} {key : Std.Usize}
    (hc : Closes log key) : classOf log keys key = .closed := if_pos hc

theorem classOf_stranded {log : List Block} {keys : List Std.Usize} {key : Std.Usize}
    (hc : ¬ Closes log key) (hf : Faults log key) : classOf log keys key = .stranded := by
  rw [classOf, if_neg hc, if_pos hf]

theorem classOf_held {log : List Block} {keys : List Std.Usize} {key : Std.Usize}
    (hc : ¬ Closes log key) (hf : ¬ Faults log key) (hm : key ∈ keys) :
    classOf log keys key = .held := by
  rw [classOf, if_neg hc, if_neg hf, if_pos hm]

theorem classOf_abandoned {log : List Block} {keys : List Std.Usize} {key : Std.Usize} :
    classOf log keys key = .abandoned ↔ ¬ Closes log key ∧ ¬ Faults log key ∧ key ∉ keys := by
  unfold classOf
  split_ifs <;> simp_all

/-- The linear postcondition of a root: every key of the domain has a class, and no key is
abandoned. -/
def NoAbandon (store : desc.Store) (log : List Block) (returned : List Holding)
    (domain : List Std.Usize) : Prop :=
  ∀ key ∈ domain, ∃ d, d ≠ .abandoned ∧ Disposed store log returned key d

/-! ## Keyed log arithmetic -/

theorem keyEvents_append (l l' : List Block) (key : Std.Usize) :
    keyEvents (l ++ l') key = keyEvents l key ++ keyEvents l' key := by
  simp [keyEvents, project_append]

theorem keyEvents_self (log : List Block) (key : Std.Usize) (events : List desc.Event) :
    keyEvents (log ++ [(key, events)]) key = keyEvents log key ++ events := by
  rw [keyEvents_append]
  simp [keyEvents, project]

theorem keyEvents_ne (log : List Block) {key key' : Std.Usize} (events : List desc.Event)
    (h : key ≠ key') : keyEvents (log ++ [(key, events)]) key' = keyEvents log key' := by
  rw [keyEvents_append]
  simp [keyEvents, project, h]

/-! ## Slot facts -/

theorem liveAt_of_view {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state)) :
    liveAt store handle.key = true := by
  obtain ⟨hc, rfl, hl⟩ := view_ok hwf hv
  simp only [liveAt, slot] at hl ⊢
  rw [List.getElem?_eq_getElem (hc.slot_lt hwf)]
  exact hl

theorem liveAt_set {store after : desc.Store} {key : Std.Usize} {state : desc.State}
    (hk : key.val < store.resources.val.length)
    (h : after.resources = store.resources.set key state) : liveAt after key = state.live := by
  simp [liveAt, h, List.getElem?_set_self hk]

theorem not_current_of_stale {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hv : desc.Store.view store handle = ok (.Err .Stale)) : ¬ Current store handle := by
  intro hc
  rw [view_current hwf hc] at hv
  split at hv <;> cases hv

/-- A renewed lease views the unchanged resource. -/
theorem view_renew {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state)) (next : Std.U64) :
    desc.Store.view { store with leases := store.leases.set handle.key next }
      { store := store.identity, key := handle.key, lease := next } = ok (.Ok state) := by
  obtain ⟨hc, rfl, hl⟩ := view_ok hwf hv
  have hwf' := wf_set_lease handle.key next hwf
  have hc' := advance_current hc.key next
  rw [view_current hwf' hc']
  simp only [slot] at hl ⊢
  simp [hl]

/-! ## Generated commands from a live lease -/

theorem appended_self (store : desc.Store) : appended store store = [] := by
  simp [appended]

/-- An accepted run: a refusal leaves the store, a returned resource renews a live lease, and
a fault strands the slot live with a stale lease and a fault event. -/
theorem run_live {store : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle : desc.Handle} {state : desc.State} {r} {after : desc.Store} (hwf : Wf store)
    (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Store.run store program handle env = ok (r, after)) :
    (∃ e, r = .Err e ∧ after = store) ∨
    (∃ o renewed state', r = .Ok (o, some renewed) ∧
      desc.Store.view after renewed = ok (.Ok state') ∧
      (appended store after).any isClose = false ∧ (appended store after).any isFault = false) ∨
    (∃ o, r = .Ok (o, none) ∧ liveAt after handle.key = true ∧
      desc.Store.view after handle = ok (.Err .Stale) ∧
      (appended store after).any isClose = false ∧ (appended store after).any isFault = true) := by
  obtain ⟨hc, hstate, hlive⟩ := view_ok hwf hv
  by_cases hlen : env.val.length = program.arity.val
  · by_cases hlt : handle.lease.val < U64.max
    · obtain ⟨o, v, stored, next, hn, ho, hap, hres, rfl, rfl⟩ := run_accepted hwf hv hlen hlt h
      have hvis := run_admitted_visible ho
      rw [hlive] at hvis
      have happ : appended store { store with
          resources := store.resources.set handle.key stored,
          leases := store.leases.set handle.key next, trace := v } = o.trace.val :=
        appended_eq (by simpa [deref_val] using append_all_ok hap)
      rw [happ]
      rcases hres with hres | ⟨hres, hf⟩
      · refine .inr (.inl ⟨o, { store := store.identity, key := handle.key, lease := next }, stored,
          by simp [hres], ?_, hvis.1, ?_⟩)
        · exact view_run_commit hwf hc stored next v (hvis.2.2 stored hres)
        · cases hx : o.trace.val.any isFault
          · rfl
          · rw [hvis.2.1.1 hx] at hres; cases hres
      · refine .inr (.inr ⟨o, by simp [hres], ?_, ?_, hvis.1, hvis.2.1.2 hres⟩)
        · rw [liveAt_set (hc.slot_lt hwf) rfl, fault_live hf, hlive]
        · exact stale_of_set hc.identity rfl hc.key hn
    · have hmax : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      rw [run_exhausted hv hlen hmax] at h
      cases h
      exact .inl ⟨_, rfl, rfl⟩
  · rw [run_env hv hlen] at h
    cases h
    exact .inl ⟨_, rfl, rfl⟩

/-- An accepted close: a refusal leaves the store; otherwise the slot is dead and the call
appended one close. -/
theorem close_live {store : desc.Store} {handle : desc.Handle} {state : desc.State} {r}
    {after : desc.Store} (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Store.close store handle = ok (r, after)) :
    (∃ e, r = .Err e ∧ after = store) ∨
    (r = .Ok () ∧ liveAt after handle.key = false ∧
      (appended store after).any isClose = true ∧ (appended store after).any isFault = false) := by
  obtain ⟨hc, hstate, hlive⟩ := view_ok hwf hv
  by_cases hlt : handle.lease.val < U64.max
  · obtain ⟨next, hn, ha⟩ := advance_ok hv hc.key hlt
    simp only [desc.Store.close, ha, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair, vec_index_mut store.resources handle.key (hc.slot_lt hwf)] at h
    simp only [slot] at hstate
    rw [← hstate] at h
    cases hp : alloc.vec.Vec.push store.trace (.Close state.key (alloc.vec.Vec.len state.prefix)) with
    | ok v =>
      rw [hp] at h
      simp only [bind_tc_ok] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      refine .inr ⟨rfl, ?_, ?_⟩
      · rw [liveAt_set (hc.slot_lt hwf) rfl]
      · rw [appended_eq (push_ok hp)]
        simp [isClose, isFault]
    | fail _ => rw [hp] at h; cases h
    | div => rw [hp] at h; cases h
  · have hmax : handle.lease.val = U64.max := by
      have : handle.lease.val ≤ U64.max := by scalar_tac
      omega
    rw [close_exhausted hv hmax] at h
    cases h
    exact .inl ⟨_, rfl, rfl⟩

theorem advance_live {store : desc.Store} {handle : desc.Handle} {state : desc.State} {r}
    {after : desc.Store} (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Store.advance store handle = ok (r, after)) :
    (∃ e, r = .Err e ∧ after = store) ∨
    (∃ renewed, r = .Ok renewed ∧ desc.Store.view after renewed = ok (.Ok state) ∧
      appended store after = []) := by
  obtain ⟨hc, -, -⟩ := view_ok hwf hv
  by_cases hlt : handle.lease.val < U64.max
  · obtain ⟨next, -, ha⟩ := advance_ok hv hc.key hlt
    rw [ha] at h
    cases h
    exact .inr ⟨_, rfl, view_renew hwf hv next, by simp [appended]⟩
  · have hmax : handle.lease.val = U64.max := by
      have : handle.lease.val ≤ U64.max := by scalar_tac
      omega
    rw [advance_exhausted hv hmax] at h
    cases h
    exact .inl ⟨_, rfl, rfl⟩

theorem suspend_live {store : desc.Store} {program : desc.Program} {handle : desc.Handle}
    {env : alloc.vec.Vec Bool} {state : desc.State} {r} {after : desc.Store} (hwf : Wf store)
    (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Once.suspend store program handle env = ok (r, after)) :
    (∃ e, r = .Err e ∧ after = store) ∨
    (∃ once, r = .Ok once ∧ desc.Store.view after once.handle = ok (.Ok state) ∧
      appended store after = []) := by
  by_cases hlen : env.val.length = program.arity.val
  · have heq : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
    cases ha : desc.Store.advance store handle with
    | ok p =>
      obtain ⟨ra, a⟩ := p
      rcases advance_live hwf hv ha with ⟨e, rfl, rfl⟩ | ⟨renewed, rfl, hv', happ⟩
      · simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨_, rfl, rfl⟩
      · simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨_, rfl, hv', happ⟩
    | fail _ => simp [desc.Once.suspend, heq, ha] at h
    | div => simp [desc.Once.suspend, heq, ha] at h
  · rw [suspend_env hlen] at h
    cases h
    exact .inl ⟨_, rfl, rfl⟩

/-! ## One step on one claim -/

/-- A command on a holding whose lease the store refuses changes nothing. -/
theorem step_refused {command : Command} {holding holding' : Holding} {reply : Reply}
    {store after : desc.Store} {refusal : desc.Refusal}
    (hv : desc.Store.view store (token holding) = ok (.Err refusal))
    (h : step command holding store = ok ((reply, holding'), after)) :
    holding' = holding ∧ after = store := by
  cases command <;> cases holding <;> simp only [token] at hv <;> simp only [step] at h
  case run.handle program env held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    rw [run_refused program env hv] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
    exact ⟨(Prod.mk.inj he).2, rfl⟩
  case close.handle held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    rw [close_refused hv] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
    exact ⟨(Prod.mk.inj he).2, rfl⟩
  case advance.handle held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    rw [advance_refused hv] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
    exact ⟨(Prod.mk.inj he).2, rfl⟩
  case suspend.handle program env held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    by_cases hlen : env.val.length = program.arity.val
    · rw [suspend_refused hlen hv] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
      exact ⟨(Prod.mk.inj he).2, rfl⟩
    · rw [suspend_env hlen] at hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
      exact ⟨(Prod.mk.inj he).2, rfl⟩
  case force.suspended once =>
    obtain ⟨r, hr, he⟩ := post_ok h
    rw [force_refused hv] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
    exact ⟨(Prod.mk.inj he).2, rfl⟩
  case discard.suspended once =>
    obtain ⟨r, hr, he⟩ := post_ok h
    rw [discard_refused hv] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj hr)
    exact ⟨(Prod.mk.inj he).2, rfl⟩
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.2.symm, h.2.symm⟩

/-- The three ways a live claim leaves one step: still live, closed, or stranded. -/
def Next (before after : desc.Store) (holding : Holding) (key : Std.Usize) : Prop :=
  ((∃ state, desc.Store.view after (token holding) = ok (.Ok state)) ∧
      (appended before after).any isClose = false ∧ (appended before after).any isFault = false) ∨
  (liveAt after key = false ∧
      (appended before after).any isClose = true ∧ (appended before after).any isFault = false) ∨
  (liveAt after key = true ∧ ¬ Current after (token holding) ∧
      (appended before after).any isFault = true ∧ (appended before after).any isClose = false)

theorem next_same {store : desc.Store} {holding : Holding} {key : Std.Usize} {state : desc.State}
    (hv : desc.Store.view store (token holding) = ok (.Ok state)) : Next store store holding key :=
  .inl ⟨⟨state, hv⟩, by simp [appended_self], by simp [appended_self]⟩

theorem force_run {once : desc.Once} {store after : desc.Store} {r}
    (h : desc.Once.force once store = ok (r, after)) :
    ∃ r', desc.Store.run store once.program once.handle (alloc.vec.Vec.deref once.env) =
        ok (r', after) ∧
      r = match r' with
        | .Ok entered => .Ok entered
        | .Err refusal => .Err (refusal, once) := by
  cases hr : desc.Store.run store once.program once.handle (alloc.vec.Vec.deref once.env) with
  | ok p =>
    obtain ⟨r', a⟩ := p
    cases r' <;> simp [desc.Once.force, hr] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, rfl, rfl⟩
  | fail _ => simp [desc.Once.force, hr] at h
  | div => simp [desc.Once.force, hr] at h

theorem discard_close {once : desc.Once} {store after : desc.Store} {r}
    (h : desc.Once.discard once store = ok (r, after)) :
    ∃ r', desc.Store.close store once.handle = ok (r', after) ∧
      r = match r' with
        | .Ok () => .Ok ()
        | .Err refusal => .Err (refusal, once) := by
  cases hr : desc.Store.close store once.handle with
  | ok p =>
    obtain ⟨r', a⟩ := p
    cases r' <;> simp [desc.Once.discard, hr] at h <;> obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, rfl, rfl⟩
  | fail _ => simp [desc.Once.discard, hr] at h
  | div => simp [desc.Once.discard, hr] at h

/-- A command on a live claim: the claim stays live, is closed by one close, or is stranded
by one fault. -/
theorem step_live {command : Command} {holding holding' : Holding} {reply : Reply}
    {store after : desc.Store} {state : desc.State} (hwf : Wf store)
    (hv : desc.Store.view store (token holding) = ok (.Ok state))
    (h : step command holding store = ok ((reply, holding'), after)) :
    Next store after holding' holding.key := by
  cases command <;> cases holding <;> simp only [token] at hv <;> simp only [step] at h
  case run.handle program env held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    rcases run_live hwf hv hr with ⟨e, rfl, rfl⟩ | ⟨o, renewed, st, rfl, hv', hc, hf⟩ |
      ⟨o, rfl, hl, hs, hc, hf⟩
    · exact next_same hv
    · exact .inl ⟨⟨st, hv'⟩, hc, hf⟩
    · exact .inr (.inr ⟨hl, not_current_of_stale (by
        obtain ⟨δ, -, hδ, -⟩ := run_local program env held store _ _ hwf hr
        exact hδ.wf hwf) hs, hf, hc⟩)
  case close.handle held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    rcases close_live hwf hv hr with ⟨e, rfl, rfl⟩ | ⟨rfl, hl, hc, hf⟩
    · exact next_same hv
    · exact .inr (.inl ⟨hl, hc, hf⟩)
  case advance.handle held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    rcases advance_live hwf hv hr with ⟨e, rfl, rfl⟩ | ⟨renewed, rfl, hv', happ⟩
    · exact next_same hv
    · exact .inl ⟨⟨state, hv'⟩, by simp [happ], by simp [happ]⟩
  case suspend.handle program env held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    rcases suspend_live hwf hv hr with ⟨e, rfl, rfl⟩ | ⟨once, rfl, hv', happ⟩
    · exact next_same hv
    · exact .inl ⟨⟨state, hv'⟩, by simp [happ], by simp [happ]⟩
  case force.suspended once =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    obtain ⟨r', hr', rfl⟩ := force_run hr
    rcases run_live hwf hv hr' with ⟨e, rfl, rfl⟩ | ⟨o, renewed, st, rfl, hv', hc, hf⟩ |
      ⟨o, rfl, hl, hs, hc, hf⟩
    · exact next_same hv
    · exact .inl ⟨⟨st, hv'⟩, hc, hf⟩
    · exact .inr (.inr ⟨hl, not_current_of_stale (by
        obtain ⟨δ, -, hδ, -⟩ := force_local once store _ _ hwf hr
        exact hδ.wf hwf) hs, hf, hc⟩)
  case discard.suspended once =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    obtain ⟨r', hr', rfl⟩ := discard_close hr
    rcases close_live hwf hv hr' with ⟨e, rfl, rfl⟩ | ⟨rfl, hl, hc, hf⟩
    · exact next_same hv
    · exact .inr (.inl ⟨hl, hc, hf⟩)
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl⟩, rfl⟩ := h
    exact next_same hv

/-! ## The schedule invariant -/

/-- The state of one claim at its key: live and unrecorded, closed once, or stranded by a
fault. -/
def Tracked (store : desc.Store) (log : List Block) (holding : Holding) (key : Std.Usize) : Prop :=
  ((∃ state, desc.Store.view store (token holding) = ok (.Ok state)) ∧
      ¬ Closes log key ∧ ¬ Faults log key) ∨
  (liveAt store key = false ∧ Closes log key ∧ ¬ Faults log key) ∨
  (liveAt store key = true ∧ ¬ Current store (token holding) ∧ Faults log key ∧ ¬ Closes log key)

/-- Schedule entry: claims at distinct slots, each with a live current lease. -/
structure Start {n : ℕ} (store : desc.Store) (holdings : Fin n → Holding) : Prop where
  wf : Wf store
  injective : Function.Injective fun i => (holdings i).key
  live : ∀ i, ∃ state, desc.Store.view store (token (holdings i)) = ok (.Ok state)

/-- An `Owns` context is a schedule entry. -/
theorem Start.of_owns {store : desc.Store} {claims : List Claim} (h : Owns store claims) :
    Start store fun i : Fin claims.length => .handle (claims.get i).handle :=
  ⟨h.invariant.shape, keys_injective h, fun i => ⟨_, h.views _ (List.get_mem claims i)⟩⟩

/-- The invariant of a schedule prefix, relative to its entry store and holdings. -/
structure Inv {n : ℕ} (start : desc.Store) (initial : Fin n → Holding) (store : desc.Store)
    (log : List Block) (holdings : Fin n → Holding) : Prop where
  wf : Wf store
  slots : store.resources.val.length = start.resources.val.length
  keys : ∀ i, (holdings i).key = (initial i).key
  tracked : ∀ i, Tracked store log (holdings i) (initial i).key
  frame : ∀ key, (∀ i, (initial i).key ≠ key) →
    store.resources.val[key.val]? = start.resources.val[key.val]? ∧ keyEvents log key = []

theorem Inv.start {n : ℕ} {store : desc.Store} {holdings : Fin n → Holding}
    (h : Start store holdings) : Inv store holdings store [] holdings :=
  ⟨h.wf, rfl, fun _ => rfl, fun i => .inl ⟨h.live i, by simp [keyEvents, project], by
    simp [keyEvents, project]⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem usize_val_ne {a b : Std.Usize} (h : a ≠ b) : a.val ≠ b.val :=
  fun e => h (UScalar.eq_of_val_eq e)

/-- A claim at an untouched slot keeps its state. -/
theorem Tracked.transport {store after : desc.Store} {log log' : List Block} {holding : Holding}
    {key : Std.Usize} (hwf : Wf store) (hwf' : Wf after) (hag : Agree store after key)
    (hk : holding.key = key) (he : keyEvents log' key = keyEvents log key)
    (h : Tracked store log holding key) : Tracked after log' holding key := by
  have hag' : Agree store after (token holding).key := by rw [token_key, hk]; exact hag
  have hv := view_congr hwf hwf' hag'
  have hl : liveAt after key = liveAt store key := by simp only [liveAt, hag.resource]
  have hc : Current after (token holding) ↔ Current store (token holding) := by
    constructor
    · intro c
      exact ⟨c.identity.trans hag.identity, hag'.lease.symm.trans c.lease⟩
    · intro c
      exact ⟨c.identity.trans hag.identity.symm, hag'.lease.trans c.lease⟩
  simp only [Tracked, Closes, Faults, he, hv, hl, hc]
  exact h

/-- One step keeps the state of its own claim, or moves a live claim to closed or stranded. -/
theorem step_tracked {command : Command} {holding holding' : Holding} {reply : Reply}
    {store after : desc.Store} {log : List Block} (hwf : Wf store)
    (ht : Tracked store log holding holding.key)
    (h : step command holding store = ok ((reply, holding'), after)) :
    Tracked after (log ++ [(holding.key, appended store after)]) holding' holding.key := by
  simp only [Tracked, Closes, Faults, keyEvents_self, List.any_append, Bool.or_eq_true]
  rcases ht with ⟨⟨state, hv⟩, hc, hf⟩ | ht | ht
  · rcases step_live hwf hv h with ⟨hv', hc', hf'⟩ | ⟨hl, hc', hf'⟩ | ⟨hl, hn, hf', hc'⟩
    · exact .inl ⟨hv', by simpa [hc'] using hc, by simpa [hf'] using hf⟩
    · exact .inr (.inl ⟨hl, .inr hc', by simpa [hf'] using hf⟩)
    · exact .inr (.inr ⟨hl, hn, .inr hf', by simpa [hc'] using hc⟩)
  · obtain ⟨r, hr⟩ := view_total (token holding) hwf
    cases r with
    | Ok state =>
      have := liveAt_of_view hwf hr
      rw [token_key, ht.1] at this
      cases this
    | Err refusal =>
      obtain ⟨rfl, rfl⟩ := step_refused hr h
      exact .inr (.inl (by simpa [appended_self] using ht))
  · obtain ⟨r, hr⟩ := view_total (token holding) hwf
    cases r with
    | Ok state => exact absurd (view_ok hwf hr).1 ht.2.1
    | Err refusal =>
      obtain ⟨rfl, rfl⟩ := step_refused hr h
      exact .inr (.inr (by simpa [appended_self] using ht))

/-- One accepted step keeps the schedule invariant. -/
theorem step_inv {n : ℕ} {start : desc.Store} {initial holdings : Fin n → Holding}
    {store after : desc.Store} {log : List Block} {i : Fin n} {command : Command}
    {reply : Reply} {holding : Holding}
    (hinj : Function.Injective fun i => (initial i).key)
    (hinv : Inv start initial store log holdings)
    (h : step command (holdings i) store = ok ((reply, holding), after)) :
    Inv start initial after (log ++ [((holdings i).key, appended store after)])
      (Function.update holdings i holding) := by
  obtain ⟨δ, hδk, hδ, -⟩ := step_local command (holdings i) store _ _ hinv.wf h
  have hwf' := hδ.wf hinv.wf
  have hki := hinv.keys i
  refine ⟨hwf', by rw [hδ.resources, setOpt_length, hinv.slots], fun j => ?_, fun j => ?_,
    fun key hkey => ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self, step_key hinv.wf h, hki]
    · rw [Function.update_of_ne hj, hinv.keys j]
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ← hki]
      have ht := hinv.tracked j
      rw [← hki] at ht
      exact step_tracked hinv.wf ht h
    · rw [Function.update_of_ne hj]
      have hne : (holdings i).key ≠ (initial j).key := by
        rw [hki]; exact fun e => hj (hinj e).symm
      refine (hinv.tracked j).transport hinv.wf hwf'
        (hδ.agree (by rw [hδk]; exact usize_val_ne hne)) (hinv.keys j) (keyEvents_ne _ _ hne)
    -- frame
  · have hne : (holdings i).key ≠ key := by rw [hki]; exact hkey i
    obtain ⟨hr, he⟩ := hinv.frame key hkey
    refine ⟨?_, by rw [keyEvents_ne _ _ hne, he]⟩
    rw [← hr]
    exact (hδ.agree (by rw [hδk]; exact usize_val_ne hne)).resource

/-- Every accepted schedule keeps the invariant. -/
theorem exec_inv {n : ℕ} {start : desc.Store} {initial : Fin n → Holding}
    (hinj : Function.Injective fun i => (initial i).key) :
    ∀ (s : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (log log' : List Block) (replies : List (Fin n × Reply)),
      Inv start initial store log holdings →
      exec s holdings store = ok ((replies, log', final), after) →
      Inv start initial after (log ++ log') final
  | [], _, _, _, _, _, _, _, hinv, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := h
    simpa using hinv
  | (i, command) :: rest, holdings, final, store, after, log, log', replies, hinv, h => by
    obtain ⟨reply, holding, middle, replies', log'', h1, h2, -, rfl⟩ := exec_cons_ok h
    have := exec_inv hinj rest _ final middle after _ log'' replies' (step_inv hinj hinv h1) h2
    simpa using this

/-- Every prefix of an accepted schedule is accepted and keeps the invariant. The proof is
its own induction on the prefix. -/
theorem exec_prefix_inv {n : ℕ} {start : desc.Store} {initial : Fin n → Holding}
    (hinj : Function.Injective fun i => (initial i).key) :
    ∀ (pre post : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (log log' : List Block) (replies : List (Fin n × Reply)),
      Inv start initial store log holdings →
      exec (pre ++ post) holdings store = ok ((replies, log', final), after) →
      ∃ R L F middle, exec pre holdings store = ok ((R, L, F), middle) ∧
        Inv start initial middle (log ++ L) F
  | [], _, holdings, _, store, _, log, _, _, hinv, _ =>
    ⟨[], [], holdings, store, rfl, by simpa using hinv⟩
  | (i, command) :: pre, post, holdings, final, store, after, log, log', replies, hinv, h => by
    obtain ⟨reply, holding, middle, replies', log'', h1, h2, -, -⟩ := exec_cons_ok h
    obtain ⟨R, L, F, mid, hp, hinv'⟩ :=
      exec_prefix_inv hinj pre post _ final middle after _ log'' replies' (step_inv hinj hinv h1) h2
    exact ⟨_, _, F, mid, exec_cons_of h1 hp, by simpa using hinv'⟩

/-! ## Accounting -/

theorem mem_keys {n : ℕ} {holdings : Fin n → Holding} {key : Std.Usize} :
    key ∈ (List.ofFn holdings).map Holding.key ↔ ∃ i, (holdings i).key = key := by
  simp [List.mem_ofFn]

/-- The invariant fixes the class of every key live at entry. -/
theorem Inv.disposed {n : ℕ} {start : desc.Store} {initial holdings : Fin n → Holding}
    {store : desc.Store} {log : List Block} (hinj : Function.Injective fun i => (initial i).key)
    (hinv : Inv start initial store log holdings) {key : Std.Usize}
    (hlive : liveAt start key = true) :
    Disposed store log (List.ofFn holdings) key
      (classOf log ((List.ofFn holdings).map Holding.key) key) := by
  by_cases hk : ∃ i, (initial i).key = key
  · obtain ⟨i, rfl⟩ := hk
    have hmem : (initial i).key ∈ (List.ofFn holdings).map Holding.key :=
      mem_keys.2 ⟨i, hinv.keys i⟩
    rcases hinv.tracked i with ⟨⟨state, hv⟩, hc, hf⟩ | ⟨hl, hc, hf⟩ | ⟨hl, hn, hf, hc⟩
    · rw [classOf_held hc hf hmem]
      have hl := liveAt_of_view hinv.wf hv
      rw [token_key, hinv.keys i] at hl
      exact ⟨hl, holdings i, by simp [List.mem_ofFn], hinv.keys i, (view_ok hinv.wf hv).1⟩
    · rw [classOf_closed hc]
      exact ⟨hl, hc⟩
    · rw [classOf_stranded hc hf]
      refine ⟨hl, ?_, hf⟩
      rintro ⟨x, hx, hxk, hcur⟩
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
      have hji : j = i := hinj (by simpa [hinv.keys j] using hxk)
      subst hji
      exact hn hcur
  · have hk' : ∀ i, (initial i).key ≠ key := fun i e => hk ⟨i, e⟩
    obtain ⟨hr, he⟩ := hinv.frame key hk'
    have hmem : key ∉ (List.ofFn holdings).map Holding.key := by
      rw [mem_keys]
      rintro ⟨i, e⟩
      exact hk' i (by rw [← hinv.keys i]; exact e)
    have hno : ¬ Closes log key ∧ ¬ Faults log key := by simp [Closes, Faults, he]
    rw [classOf_abandoned.2 ⟨hno.1, hno.2, hmem⟩]
    refine ⟨by simpa only [liveAt, hr] using hlive, ?_, hno.2⟩
    rintro ⟨x, hx, hxk, -⟩
    exact hmem (List.mem_map.2 ⟨x, hx, hxk⟩)

/-- Accounting at generated code: after an accepted schedule from a live entry, every key live
at entry is in exactly one class, and the class is `classOf` of its log projection and the
returned keys. -/
theorem exec_accounting {n : ℕ} {s : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial) (h : exec s initial start = ok ((replies, log, final), after))
    {key : Std.Usize} (hlive : liveAt start key = true) :
    Disposed after log (List.ofFn final) key (classOf log ((List.ofFn final).map Holding.key) key) ∧
      ∀ d, Disposed after log (List.ofFn final) key d →
        d = classOf log ((List.ofFn final).map Holding.key) key := by
  have hinv := exec_inv hs.injective s initial final start after [] log replies (Inv.start hs) h
  simp only [List.nil_append] at hinv
  have hd := hinv.disposed hs.injective hlive
  exact ⟨hd, fun d hd' => disposed_unique hd' hd⟩

/-- Accounting at every prefix of an accepted schedule, by its own induction. -/
theorem exec_prefix_accounting {n : ℕ} {pre post : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial)
    (h : exec (pre ++ post) initial start = ok ((replies, log, final), after)) :
    ∃ R L F middle, exec pre initial start = ok ((R, L, F), middle) ∧
      ∀ key, liveAt start key = true →
        Disposed middle L (List.ofFn F) key (classOf L ((List.ofFn F).map Holding.key) key) ∧
          ∀ d, Disposed middle L (List.ofFn F) key d →
            d = classOf L ((List.ofFn F).map Holding.key) key := by
  obtain ⟨R, L, F, middle, hp, hinv⟩ :=
    exec_prefix_inv hs.injective pre post initial final start after [] log replies (Inv.start hs) h
  simp only [List.nil_append] at hinv
  refine ⟨R, L, F, middle, hp, fun key hlive => ?_⟩
  have hd := hinv.disposed hs.injective hlive
  exact ⟨hd, fun d hd' => disposed_unique hd' hd⟩

/-- No schedule abandons: every claimed key ends held, closed or stranded. -/
theorem exec_no_abandon {n : ℕ} {s : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial) (h : exec s initial start = ok ((replies, log, final), after)) :
    NoAbandon after log (List.ofFn final) (List.ofFn fun i => (initial i).key) := by
  intro key hkey
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hkey
  have hlive : liveAt start (initial i).key = true := by
    obtain ⟨_, hv⟩ := hs.live i
    simpa [token_key] using liveAt_of_view hs.wf hv
  have hinv := exec_inv hs.injective s initial final start after [] log replies (Inv.start hs) h
  simp only [List.nil_append] at hinv
  refine ⟨_, ?_, (exec_accounting hs h hlive).1⟩
  have hmem : (initial i).key ∈ (List.ofFn final).map Holding.key := mem_keys.2 ⟨i, hinv.keys i⟩
  exact fun e => (classOf_abandoned.1 e).2.2 hmem

/-- The abandoned keys of a schedule are exactly the unclaimed live keys: the frame. -/
theorem exec_abandoned_iff {n : ℕ} {s : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial) (h : exec s initial start = ok ((replies, log, final), after))
    {key : Std.Usize} (hlive : liveAt start key = true) :
    Disposed after log (List.ofFn final) key .abandoned ↔ ∀ i, (initial i).key ≠ key := by
  have hinv := exec_inv hs.injective s initial final start after [] log replies (Inv.start hs) h
  simp only [List.nil_append] at hinv
  obtain ⟨hd, hu⟩ := exec_accounting hs h hlive
  constructor
  · intro ha i e
    subst e
    have hmem : (initial i).key ∈ (List.ofFn final).map Holding.key := mem_keys.2 ⟨i, hinv.keys i⟩
    exact (classOf_abandoned.1 (hu _ ha).symm).2.2 hmem
  · intro hk
    obtain ⟨-, he⟩ := hinv.frame key hk
    have hmem : key ∉ (List.ofFn final).map Holding.key := by
      rw [mem_keys]
      rintro ⟨i, e⟩
      exact hk i (by rw [← hinv.keys i]; exact e)
    have hc : classOf log ((List.ofFn final).map Holding.key) key = .abandoned :=
      classOf_abandoned.2 ⟨by simp [Closes, he], by simp [Faults, he], hmem⟩
    exact hc ▸ hd

/-- A schedule allocates nothing: the final store has the entry store's slots. -/
theorem exec_slots {n : ℕ} {s : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial) (h : exec s initial start = ok ((replies, log, final), after)) :
    after.resources.val.length = start.resources.val.length :=
  (exec_inv hs.injective s initial final start after [] log replies (Inv.start hs) h).slots

/-! ## Stranding -/

/-- A fault in the log of a schedule excludes a close of that key. -/
theorem exec_fault_excludes_close {n : ℕ} {s : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial) (h : exec s initial start = ok ((replies, log, final), after))
    {key : Std.Usize} (hf : Faults log key) : ¬ Closes log key := by
  have hinv := exec_inv hs.injective s initial final start after [] log replies (Inv.start hs) h
  simp only [List.nil_append] at hinv
  by_cases hk : ∃ i, (initial i).key = key
  · obtain ⟨i, rfl⟩ := hk
    rcases hinv.tracked i with ⟨-, -, hf'⟩ | ⟨-, -, hf'⟩ | ⟨-, -, -, hc⟩
    · exact absurd hf hf'
    · exact absurd hf hf'
    · exact hc
  · have he := (hinv.frame key fun i e => hk ⟨i, e⟩).2
    simp [Faults, he] at hf

/-- A key stranded at a prefix stays stranded: no later step closes it or returns its lease. -/
theorem exec_stranded_stays {n : ℕ} {pre post : Schedule n} {initial final : Fin n → Holding}
    {start after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hs : Start start initial)
    (h : exec (pre ++ post) initial start = ok ((replies, log, final), after))
    {key : Std.Usize} :
    ∃ R L F middle, exec pre initial start = ok ((R, L, F), middle) ∧
      (Faults L key → Faults log key ∧ ¬ Closes log key ∧
        classOf log ((List.ofFn final).map Holding.key) key = .stranded) := by
  obtain ⟨R1, L1, T1, middle, R2, L2, h1, -, -, rfl⟩ :=
    exec_append_ok pre post initial final start after replies log h
  refine ⟨R1, L1, T1, middle, h1, fun hf => ?_⟩
  have hf' : Faults (L1 ++ L2) key := by
    simp only [Faults, keyEvents_append, List.any_append, Bool.or_eq_true] at hf ⊢
    exact .inl hf
  have hc := exec_fault_excludes_close hs h hf'
  exact ⟨hf', hc, classOf_stranded hc hf'⟩

/-- A faulting run strands its key: the slot stays live, no handle returns, the consumed lease
is stale, and the run's block shows the fault. -/
theorem fault_strands {store : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle : desc.Handle} {state : desc.State} {o : desc.Outcome} {after : desc.Store}
    (hwf : Wf store) (hv : desc.Store.view store handle = ok (.Ok state))
    (h : desc.Store.run store program handle env = ok (.Ok (o, none), after)) :
    liveAt after handle.key = true ∧ desc.Store.view after handle = ok (.Err .Stale) ∧
      Faults [(handle.key, appended store after)] handle.key ∧
      ¬ Closes [(handle.key, appended store after)] handle.key := by
  have he : keyEvents [(handle.key, appended store after)] handle.key = appended store after := by
    simp [keyEvents, project]
  rcases run_live hwf hv h with ⟨e, he', -⟩ | ⟨o', renewed, -, he', -⟩ | ⟨o', he', hl, hs, hc, hf⟩
  · cases he'
  · cases he'
  · exact ⟨hl, hs, by simp only [Faults, he, hf], by simp only [Closes, he, hc]; decide⟩

/-! ## Roots -/

/-- The holdings a discard root returns: none after a close, the saved suspension after a
refusal. -/
def discardReturns : core.result.Result Unit (desc.Refusal × desc.Once) → List Holding
  | .Ok () => []
  | .Err (_, saved) => [.suspended saved]

/-- The generated `Once.discard` meets the linear postcondition: the key is closed, or the
refused suspension returns with its lease. -/
theorem discard_no_abandon {store : desc.Store} {once : desc.Once} {state : desc.State}
    {frame : List Claim} (h : Owns store ({ handle := once.handle, state } :: frame))
    (hroom : store.trace.val.length < Usize.max) :
    ∃ r after, desc.Once.discard once store = ok (r, after) ∧
      NoAbandon after [(once.handle.key, appended store after)] (discardReturns r)
        [once.handle.key] := by
  obtain ⟨r, after, hd, -⟩ := h.discard hroom
  refine ⟨r, after, hd, fun key hk => ?_⟩
  rw [List.mem_singleton] at hk
  subst hk
  have hv := h.head
  have hwf := h.invariant.shape
  have he : keyEvents [(once.handle.key, appended store after)] once.handle.key =
      appended store after := by simp [keyEvents, project]
  obtain ⟨r', hr', rfl⟩ := discard_close hd
  rcases close_live hwf hv hr' with ⟨e, rfl, rfl⟩ | ⟨rfl, hl, hc, -⟩
  · exact ⟨.held, by decide, liveAt_of_view hwf hv,
      .suspended once, by simp [discardReturns], rfl, (view_ok hwf hv).1⟩
  · exact ⟨.closed, by decide, hl, by simp only [Closes, he, hc]⟩

/-- Pin: a root that suspends and drops the suspension abandons the key and fails the
linear postcondition; the root that returns the suspension holds the key. -/
theorem suspend_drop_abandons {store : desc.Store} {claim : Claim} {frame : List Claim}
    {program : desc.Program} {env : alloc.vec.Vec Bool} (h : Owns store (claim :: frame))
    (hlt : claim.handle.lease.val < U64.max) (hlen : env.val.length = program.arity.val) :
    ∃ once after, desc.Once.suspend store program claim.handle env = ok (.Ok once, after) ∧
      Disposed after [(claim.handle.key, appended store after)] [] claim.handle.key .abandoned ∧
      ¬ NoAbandon after [(claim.handle.key, appended store after)] [] [claim.handle.key] ∧
      NoAbandon after [(claim.handle.key, appended store after)] [.suspended once]
        [claim.handle.key] := by
  have hv := h.head
  have hwf := h.invariant.shape
  obtain ⟨hc, hst, hlive⟩ := view_ok hwf hv
  obtain ⟨next, -, hs⟩ := suspend_ok hwf hc (hst ▸ hlive) hlt hlen
  refine ⟨_, _, hs, ?_⟩
  have hv' := view_renew hwf hv next
  have hwf' := wf_set_lease claim.handle.key next hwf
  have hl : liveAt { store with leases := store.leases.set claim.handle.key next }
      claim.handle.key = true :=
    liveAt_of_view (handle := { store := store.identity, key := claim.handle.key, lease := next })
      hwf' hv'
  have he : keyEvents [(claim.handle.key, appended store
      { store with leases := store.leases.set claim.handle.key next })] claim.handle.key = [] := by
    simp [keyEvents, project, appended]
  have ha : Disposed { store with leases := store.leases.set claim.handle.key next }
      [(claim.handle.key, appended store
        { store with leases := store.leases.set claim.handle.key next })] [] claim.handle.key
      .abandoned := ⟨hl, by simp [HeldAt], by simp only [Faults, he]; decide⟩
  refine ⟨ha, fun hna => ?_, fun key hk => ?_⟩
  · obtain ⟨d, hne, hd⟩ := hna _ (List.mem_singleton_self _)
    exact hne (disposed_unique hd ha)
  · rw [List.mem_singleton] at hk
    subst hk
    exact ⟨.held, by decide, hl, _, List.mem_singleton_self _, rfl, (view_ok hwf' hv').1⟩

/-- Allocation before a schedule enters the new key into the domain: the extended context is
a schedule entry and the new slot is live. -/
theorem allocate_start {store : desc.Store} {frame : List Claim} (h : Owns store frame)
    (allowance : Std.U64) (hroom : store.resources.val.length < Usize.max) :
    ∃ handle store', desc.Store.allocate store allowance = ok (handle, store') ∧
      liveAt store' handle.key = true ∧
      Start store' fun i : Fin (frame.length + 1) =>
        .handle (({ handle, state := freshState (alloc.vec.Vec.len store.resources) allowance } ::
          frame).get i).handle := by
  obtain ⟨handle, store', ha, ho, -, -⟩ := h.allocate allowance hroom
  exact ⟨handle, store', ha, liveAt_of_view ho.invariant.shape ho.head, Start.of_owns ho⟩

/-! ## Class pins -/

/-- Pin: the class of a key reads its own block only. -/
theorem class_pin :
    classOf [(0#usize, [.Write 0#usize true, .Fault])] [0#usize, 1#usize] 0#usize = .stranded ∧
      classOf [(0#usize, [.Write 0#usize true, .Fault])] [0#usize, 1#usize] 1#usize = .held ∧
      classOf [(1#usize, [.Close 1#usize 0#usize])] [0#usize, 1#usize] 1#usize = .closed ∧
      classOf [] [0#usize] 1#usize = .abandoned := by
  decide

/-! ## Pins -/

def faultProgram : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := .FaultAfterAppend, term := .Constant true, tag := false }], by scalar_tac⟩ }

def faultTrace : alloc.vec.Vec desc.Event := ⟨[.Write 0#usize true, .Fault], by scalar_tac⟩

theorem fault_evaluation :
    ∃ o, desc.run_admitted faultProgram Frame.noArgs (Frame.cell 0#usize) = ok o ∧
      o.resource = none ∧ o.trace = faultTrace := by
  have he : 0#u64 ≠ core.num.U64.MAX := by decide
  have ha0 : (2#u64) ≠ 0#u64 := by decide
  have ha : 0#u64 + 1#u64 = ok 1#u64 := by
    obtain ⟨next, hn, hv⟩ := spec_imp_exists
      (U64.add_spec (x := 0#u64) (y := 1#u64) (by scalar_tac))
    have hn' : next = 1#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [hn'] using hn
  have hs : 2#u64 - 1#u64 = ok 1#u64 := by
    obtain ⟨next, hn, hv⟩ := spec_imp_exists
      (U64.sub_spec (x := 2#u64) (y := 1#u64) (by scalar_tac))
    have hn' : next = 1#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [hn'] using hn
  have hi : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨next, hn, hv⟩ := spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have hn' : next = 1#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [hn'] using hn
  obtain ⟨trace, ht, htv⟩ := append_all_spec (alloc.vec.Vec.new desc.Event)
    faultTrace.deref (by simp [faultTrace]; scalar_tac)
  have ht' : trace = faultTrace := Subtype.ext (by simpa [deref_val] using htv)
  subst trace
  obtain ⟨history, hh, hhv⟩ := append_packets_spec (alloc.vec.Vec.new desc.Packet)
    (alloc.vec.Vec.new desc.Packet).deref (by scalar_tac)
  have hh' : history = alloc.vec.Vec.new desc.Packet := Subtype.ext (by simpa [deref_val] using hhv)
  subst history
  simp only [faultTrace] at ht
  simp only [desc.run_admitted, state_clone, bind_tc_ok]
  unfold desc.run_admitted_loop
  rw [loop.eq_1]
  simp [desc.run_admitted_loop.body, faultProgram, Frame.cell, core.option.Option.is_none, state_clone,
    desc.primitive, desc.read, desc.pair, desc.single, alloc.vec.Vec.push,
    alloc.vec.Vec.index_usize, Slice.index_usize, U32.max, U32.numBits, he, ha0, ha, hs, hi, faultTrace, ht, hh]
  rw [loop.eq_1]
  simp

theorem pair_start : Start (Frame.pairStore 0#u64) pairTokens := by
  refine ⟨rfl, pair_injective, fun i => ?_⟩
  match i with
  | ⟨0, _⟩ => exact ⟨_, view_live (store := Frame.pairStore 0#u64) rfl ⟨rfl, rfl⟩ rfl⟩
  | ⟨1, _⟩ => exact ⟨_, view_live (store := Frame.pairStore 0#u64) rfl ⟨rfl, rfl⟩ rfl⟩

/-- Pin: a faulting run on the first claim strands its key. The slot stays live, the claim
keeps only its consumed lease, and the key's block is the write and the fault. -/
theorem fault_schedule_pin :
    ∃ replies log final after,
      exec [(c0, .run faultProgram Frame.noArgs)] pairTokens (Frame.pairStore 0#u64) =
        ok ((replies, log, final), after) ∧
      log = [(0#usize, [.Write 0#usize true, .Fault])] ∧ final = pairTokens ∧
      liveAt after 0#usize = true ∧
      Disposed after log (List.ofFn final) 0#usize .stranded ∧
      Disposed after log (List.ofFn final) 1#usize .held := by
  have hwf : Wf (Frame.pairStore 0#u64) := rfl
  have hc : Current (Frame.pairStore 0#u64) (Frame.first 0#u64).handle := ⟨rfl, rfl⟩
  obtain ⟨o, ho, hres, htr⟩ := fault_evaluation
  obtain ⟨s', hs', -⟩ := private_fault_total o (Frame.cell 0#usize)
    (by rw [htr]; simp [Frame.cell, faultTrace, writeBits]; scalar_tac)
  obtain ⟨next, -, trace', htr', -, hnone⟩ := run_ok hwf hc rfl
    (by rfl : Frame.noArgs.val.length = faultProgram.arity.val) (by simp [Frame.first]; scalar_tac)
    ho (by rw [htr]; simp [faultTrace, Frame.pairStore]; scalar_tac)
  have hrun := hnone hres s' hs'
  have e1 : step (.run faultProgram Frame.noArgs) (pairTokens c0) (Frame.pairStore 0#u64) =
      ok ((Reply.run (.Ok (o, none)), pairTokens c0), { Frame.pairStore 0#u64 with
        resources := (Frame.pairStore 0#u64).resources.set (Frame.first 0#u64).handle.key s',
        leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key next,
        trace := trace' }) := by
    have ht0 : pairTokens c0 = .handle (Frame.first 0#u64).handle := rfl
    rw [ht0]
    simp only [step, hrun, bind_tc_ok, Holding.ofRun]
    rfl
  have hx := exec_cons_of (rest := []) e1 rfl
  have hfinal : Function.update pairTokens c0 (pairTokens c0) = pairTokens := by simp
  rw [hfinal] at hx
  have happ : appended (Frame.pairStore 0#u64) { Frame.pairStore 0#u64 with
        resources := (Frame.pairStore 0#u64).resources.set (Frame.first 0#u64).handle.key s',
        leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key next,
        trace := trace' } = [.Write 0#usize true, .Fault] := by
    rw [appended_eq htr', htr]; rfl
  have hlog : [((pairTokens c0).key, appended (Frame.pairStore 0#u64) { Frame.pairStore 0#u64 with
        resources := (Frame.pairStore 0#u64).resources.set (Frame.first 0#u64).handle.key s',
        leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key next,
        trace := trace' })] = [(0#usize, [.Write 0#usize true, .Fault])] := by
    rw [happ]; rfl
  rw [hlog] at hx
  refine ⟨_, _, _, _, hx, rfl, rfl, ?_, ?_, ?_⟩
  · rw [liveAt_set (store := Frame.pairStore 0#u64) (by decide) rfl, fault_live hs']
    rfl
  · have hd := (exec_accounting pair_start hx (key := 0#usize) rfl).1
    rwa [classOf_stranded (keys := (List.ofFn pairTokens).map Holding.key) (by decide) (by decide)] at hd
  · have hd := (exec_accounting pair_start hx (key := 1#usize) rfl).1
    have hc1 : ¬ Closes [(0#usize, [.Write 0#usize true, .Fault])] 1#usize := by decide
    have hf1 : ¬ Faults [(0#usize, [.Write 0#usize true, .Fault])] 1#usize := by decide
    have hm1 : (1#usize : Std.Usize) ∈ (List.ofFn pairTokens).map Holding.key := mem_keys.2 ⟨c1, rfl⟩
    rwa [classOf_held hc1 hf1 hm1] at hd

end Minerva.Verification.Desc.Accounting

/-- info: 'Minerva.Verification.Desc.Accounting.bind_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.bind_ok

/-- info: 'Minerva.Verification.Desc.Accounting.isClose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.isClose

/-- info: 'Minerva.Verification.Desc.Accounting.isFault' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.isFault

/-- info: 'Minerva.Verification.Desc.Accounting.fault_loop_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.fault_loop_live

/-- info: 'Minerva.Verification.Desc.Accounting.fault_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.fault_live

/-- info: 'Minerva.Verification.Desc.Accounting.Visible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Visible

/-- info: 'Minerva.Verification.Desc.Accounting.single_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.single_val

/-- info: 'Minerva.Verification.Desc.Accounting.pair_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.pair_val

/-- info: 'Minerva.Verification.Desc.Accounting.primitive_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.primitive_visible

/-- info: 'Minerva.Verification.Desc.Accounting.LoopVisible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.LoopVisible

/-- info: 'Minerva.Verification.Desc.Accounting.run_loop_unfold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.run_loop_unfold

/-- info: 'Minerva.Verification.Desc.Accounting.run_loop_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.run_loop_visible

/-- info: 'Minerva.Verification.Desc.Accounting.run_admitted_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.run_admitted_visible

/-- info: 'Minerva.Verification.Desc.Accounting.keyEvents' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.keyEvents

/-- info: 'Minerva.Verification.Desc.Accounting.Closes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Closes

/-- info: 'Minerva.Verification.Desc.Accounting.Faults' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Faults

/-- info: 'Minerva.Verification.Desc.Accounting.liveAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.liveAt

/-- info: 'Minerva.Verification.Desc.Accounting.token' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.token

/-- info: 'Minerva.Verification.Desc.Accounting.token_key' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.token_key

/-- info: 'Minerva.Verification.Desc.Accounting.HeldAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.HeldAt

/-- info: 'Minerva.Verification.Desc.Accounting.Disposition' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Disposition

/-- info: 'Minerva.Verification.Desc.Accounting.Disposed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Disposed

/-- info: 'Minerva.Verification.Desc.Accounting.disposed_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.disposed_unique

/-- info: 'Minerva.Verification.Desc.Accounting.disposed_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.disposed_total

/-- info: 'Minerva.Verification.Desc.Accounting.classOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.classOf

/-- info: 'Minerva.Verification.Desc.Accounting.classOf_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.classOf_closed

/-- info: 'Minerva.Verification.Desc.Accounting.classOf_stranded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.classOf_stranded

/-- info: 'Minerva.Verification.Desc.Accounting.classOf_held' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.classOf_held

/-- info: 'Minerva.Verification.Desc.Accounting.classOf_abandoned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.classOf_abandoned

/-- info: 'Minerva.Verification.Desc.Accounting.NoAbandon' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.NoAbandon

/-- info: 'Minerva.Verification.Desc.Accounting.keyEvents_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.keyEvents_append

/-- info: 'Minerva.Verification.Desc.Accounting.keyEvents_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.keyEvents_self

/-- info: 'Minerva.Verification.Desc.Accounting.keyEvents_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.keyEvents_ne

/-- info: 'Minerva.Verification.Desc.Accounting.liveAt_of_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.liveAt_of_view

/-- info: 'Minerva.Verification.Desc.Accounting.liveAt_set' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.liveAt_set

/-- info: 'Minerva.Verification.Desc.Accounting.not_current_of_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.not_current_of_stale

/-- info: 'Minerva.Verification.Desc.Accounting.view_renew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.view_renew

/-- info: 'Minerva.Verification.Desc.Accounting.appended_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.appended_self

/-- info: 'Minerva.Verification.Desc.Accounting.run_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.run_live

/-- info: 'Minerva.Verification.Desc.Accounting.close_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.close_live

/-- info: 'Minerva.Verification.Desc.Accounting.advance_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.advance_live

/-- info: 'Minerva.Verification.Desc.Accounting.suspend_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.suspend_live

/-- info: 'Minerva.Verification.Desc.Accounting.step_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.step_refused

/-- info: 'Minerva.Verification.Desc.Accounting.Next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Next

/-- info: 'Minerva.Verification.Desc.Accounting.next_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.next_same

/-- info: 'Minerva.Verification.Desc.Accounting.force_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.force_run

/-- info: 'Minerva.Verification.Desc.Accounting.discard_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.discard_close

/-- info: 'Minerva.Verification.Desc.Accounting.step_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.step_live

/-- info: 'Minerva.Verification.Desc.Accounting.Tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Tracked

/-- info: 'Minerva.Verification.Desc.Accounting.Start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Start

/-- info: 'Minerva.Verification.Desc.Accounting.Start.of_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Start.of_owns

/-- info: 'Minerva.Verification.Desc.Accounting.Inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Inv

/-- info: 'Minerva.Verification.Desc.Accounting.Inv.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Inv.start

/-- info: 'Minerva.Verification.Desc.Accounting.usize_val_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.usize_val_ne

/-- info: 'Minerva.Verification.Desc.Accounting.Tracked.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Tracked.transport

/-- info: 'Minerva.Verification.Desc.Accounting.step_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.step_tracked

/-- info: 'Minerva.Verification.Desc.Accounting.step_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.step_inv

/-- info: 'Minerva.Verification.Desc.Accounting.exec_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_inv

/-- info: 'Minerva.Verification.Desc.Accounting.exec_prefix_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_prefix_inv

/-- info: 'Minerva.Verification.Desc.Accounting.mem_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.mem_keys

/-- info: 'Minerva.Verification.Desc.Accounting.Inv.disposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.Inv.disposed

/-- info: 'Minerva.Verification.Desc.Accounting.exec_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_accounting

/-- info: 'Minerva.Verification.Desc.Accounting.exec_prefix_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_prefix_accounting

/-- info: 'Minerva.Verification.Desc.Accounting.exec_no_abandon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_no_abandon

/-- info: 'Minerva.Verification.Desc.Accounting.exec_abandoned_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_abandoned_iff

/-- info: 'Minerva.Verification.Desc.Accounting.exec_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_slots

/-- info: 'Minerva.Verification.Desc.Accounting.exec_fault_excludes_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_fault_excludes_close

/-- info: 'Minerva.Verification.Desc.Accounting.exec_stranded_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.exec_stranded_stays

/-- info: 'Minerva.Verification.Desc.Accounting.fault_strands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.fault_strands

/-- info: 'Minerva.Verification.Desc.Accounting.discardReturns' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.discardReturns

/-- info: 'Minerva.Verification.Desc.Accounting.discard_no_abandon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.discard_no_abandon

/-- info: 'Minerva.Verification.Desc.Accounting.suspend_drop_abandons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.suspend_drop_abandons

/-- info: 'Minerva.Verification.Desc.Accounting.allocate_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.allocate_start

/-- info: 'Minerva.Verification.Desc.Accounting.class_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.class_pin

/-- info: 'Minerva.Verification.Desc.Accounting.faultProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.faultProgram

/-- info: 'Minerva.Verification.Desc.Accounting.faultTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.faultTrace

/-- info: 'Minerva.Verification.Desc.Accounting.fault_evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.fault_evaluation

/-- info: 'Minerva.Verification.Desc.Accounting.pair_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.pair_start

/-- info: 'Minerva.Verification.Desc.Accounting.fault_schedule_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.Accounting.fault_schedule_pin
