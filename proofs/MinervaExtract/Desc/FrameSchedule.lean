/- Disjoint store schedules related by block swaps.
   A schedule addresses generated store commands (run, close, advance, suspend, force,
   discard) to claims and threads each claim's renewed handle or suspension (its holding). Its
   keyed log is a ghost: one block per command, with the slot of the claim and the events the
   command appended. The flat store trace has no per-resource projection, because four event kinds
   carry no key, so the law is stated over the keyed log. Exchange equivalence of keyed lists is
   exactly equality of per-key projections (`equiv_iff_project`). Schedules related by
   exchanges of adjacent commands on distinct claims are accepted together, with equal final
   holdings, identity, resources and leases, and equivalent replies and logs (`exec_equiv`).
   The law reflects acceptance and needs no capacity premise: commands read the trace length,
   never its contents, so the joint length bounds both orders.
   Allocation is outside the law. Keys follow allocation order and `allocate` emits no event,
   so two allocations commute only up to a slot permutation. -/
import Desc.Frame
import Mathlib.Logic.Relation

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio

namespace Desc.FrameSchedule

/-! ## Keyed logs -/

section Keyed

variable {κ β : Type} [DecidableEq κ]

/-- Exchange of two adjacent entries with distinct keys. -/
inductive Swap : List (κ × β) → List (κ × β) → Prop
  | swap (pre post : List (κ × β)) (a b : κ × β) (h : a.1 ≠ b.1) :
      Swap (pre ++ a :: b :: post) (pre ++ b :: a :: post)

/-- Equivalence of keyed lists under exchanges of adjacent entries with distinct keys. -/
abbrev Equiv : List (κ × β) → List (κ × β) → Prop := Relation.ReflTransGen Swap

/-- The entries of one key, in order. -/
def project (k : κ) (l : List (κ × β)) : List β := (l.filter (fun x => x.1 = k)).map Prod.snd

omit [DecidableEq κ] in
theorem Swap.symm {l l' : List (κ × β)} (h : Swap l l') : Swap l' l := by
  obtain ⟨pre, post, a, b, hab⟩ := h
  exact .swap pre post b a (Ne.symm hab)

omit [DecidableEq κ] in
theorem Swap.cons (x : κ × β) {l l' : List (κ × β)} (h : Swap l l') : Swap (x :: l) (x :: l') := by
  obtain ⟨pre, post, a, b, hab⟩ := h
  exact .swap (x :: pre) post a b hab

omit [DecidableEq κ] in
theorem Equiv.symm {l l' : List (κ × β)} (h : Equiv l l') : Equiv l' l := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.head hs.symm ih

omit [DecidableEq κ] in
theorem Equiv.cons (x : κ × β) {l l' : List (κ × β)} (h : Equiv l l') :
    Equiv (x :: l) (x :: l') :=
  Relation.ReflTransGen.lift (List.cons x) (fun _ _ => Swap.cons x) h

theorem project_append (k : κ) (l l' : List (κ × β)) :
    project k (l ++ l') = project k l ++ project k l' := by
  simp [project, List.filter_append]

theorem project_cons_self (x : κ × β) (l : List (κ × β)) :
    project x.1 (x :: l) = x.2 :: project x.1 l := by
  simp [project]

theorem project_cons_ne {k : κ} {x : κ × β} (l : List (κ × β)) (h : x.1 ≠ k) :
    project k (x :: l) = project k l := by
  simp [project, h]

theorem project_nil (k : κ) : project k ([] : List (κ × β)) = [] := rfl

theorem Swap.project {l l' : List (κ × β)} (h : Swap l l') (k : κ) :
    project k l = project k l' := by
  obtain ⟨pre, post, a, b, hab⟩ := h
  simp only [project_append]
  congr 1
  by_cases ha : a.1 = k
  · have hb : b.1 ≠ k := fun hb => hab (ha.trans hb.symm)
    rw [project_cons_ne _ hb, ← ha, project_cons_self, project_cons_self, ha,
      project_cons_ne _ hb]
  · by_cases hb : b.1 = k
    · rw [project_cons_ne _ ha, ← hb, project_cons_self, project_cons_self, hb,
        project_cons_ne _ ha]
    · rw [project_cons_ne _ ha, project_cons_ne _ hb, project_cons_ne _ hb,
        project_cons_ne _ ha]

omit [DecidableEq κ] in
/-- An entry moves to the front across entries of other keys. -/
theorem move_front (y : κ × β) (s : List (κ × β)) :
    ∀ pre : List (κ × β), (∀ z ∈ pre, z.1 ≠ y.1) → Equiv (pre ++ y :: s) (y :: (pre ++ s))
  | [], _ => Relation.ReflTransGen.refl
  | z :: pre, h => by
    have hz : z.1 ≠ y.1 := h z (List.mem_cons_self ..)
    have ih := move_front y s pre (fun w hw => h w (List.mem_cons_of_mem _ hw))
    refine (ih.cons z).tail ?_
    simpa using Swap.swap [] (pre ++ s) z y hz

/-- The first entry of a present key splits the list. -/
theorem first_split (k : κ) :
    ∀ l : List (κ × β), project k l ≠ [] →
      ∃ pre y post, l = pre ++ y :: post ∧ y.1 = k ∧ ∀ z ∈ pre, z.1 ≠ k
  | [], h => (h rfl).elim
  | x :: l, h => by
    by_cases hx : x.1 = k
    · exact ⟨[], x, l, rfl, hx, by simp⟩
    · rw [project_cons_ne _ hx] at h
      obtain ⟨pre, y, post, rfl, hy, hpre⟩ := first_split k l h
      refine ⟨x :: pre, y, post, rfl, hy, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hpre z hz

theorem project_eq_nil {k : κ} {l : List (κ × β)} (h : ∀ z ∈ l, z.1 ≠ k) : project k l = [] := by
  simp only [project, List.map_eq_nil_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  exact h

/-- Exchange equivalence is exactly equality of every per-key projection. -/
theorem equiv_iff_project (l l' : List (κ × β)) :
    Equiv l l' ↔ ∀ k, project k l = project k l' := by
  constructor
  · intro h k
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hs.project k)
  · induction l generalizing l' with
    | nil =>
      intro h
      cases l' with
      | nil => exact Relation.ReflTransGen.refl
      | cons x l' =>
        have := h x.1
        rw [project_cons_self] at this
        cases this
    | cons x l ih =>
      intro h
      have hx := h x.1
      rw [project_cons_self] at hx
      obtain ⟨pre, y, post, rfl, hy, hpre⟩ := first_split x.1 l' (by rw [← hx]; simp)
      have hpre' : ∀ z ∈ pre, z.1 ≠ y.1 := fun z hz => hy ▸ hpre z hz
      rw [project_append, project_eq_nil hpre, List.nil_append, ← hy, project_cons_self] at hx
      obtain ⟨hval, hrest⟩ := List.cons.inj hx
      have hyx : y = x := Prod.ext hy hval.symm
      subst hyx
      refine Relation.ReflTransGen.trans (Equiv.cons y (ih (pre ++ post) ?_))
        (move_front y post pre hpre').symm
      intro k
      by_cases hk : y.1 = k
      · subst hk
        rw [hrest, project_append, project_eq_nil hpre', List.nil_append]
      · have := h k
        rw [project_cons_ne _ hk, project_append, project_cons_ne _ hk, ← project_append] at this
        exact this

end Keyed

/-- One block of the ghost log: the slot of one command and the events it appended. -/
abbrev Block := Std.Usize × List desc.Event

/-- The flat event sequence of a keyed log. -/
def flatten (log : List Block) : List desc.Event := log.flatMap Prod.snd

/-! ## Partial correctness of generated appends -/

/-- An accepted push appends exactly the pushed element. -/
theorem push_ok {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases h
    simp
  · cases h

/-- An accepted append loop appends exactly the remaining events. -/
theorem append_all_loop_ok (events : Slice desc.Event) :
    ∀ (n : ℕ) (trace : alloc.vec.Vec desc.Event) (index : Std.Usize) (v : alloc.vec.Vec desc.Event),
      events.val.length - index.val = n →
      desc.append_all_loop trace events index = ok v →
      v.val = trace.val ++ events.val.drop index.val := by
  intro n
  induction n with
  | zero =>
    intro trace index v hn h
    unfold desc.append_all_loop at h
    rw [loop.eq_1] at h
    have hge : ¬ index < Slice.len events := by
      rw [UScalar.lt_equiv]; simp; omega
    simp only [desc.append_all_loop.body, hge, if_false] at h
    cases h
    simp [List.drop_of_length_le (show events.val.length ≤ index.val by omega)]
  | succ n ih =>
    intro trace index v hn h
    unfold desc.append_all_loop at h
    rw [loop.eq_1] at h
    have hlt' : index.val < events.val.length := by omega
    have hlt : index < Slice.len events := by
      rw [UScalar.lt_equiv]; simpa using hlt'
    obtain ⟨e, he, hev⟩ := spec_imp_exists (Slice.index_usize_spec events index hlt')
    simp only [desc.append_all_loop.body, hlt, if_true, he, bind_tc_ok] at h
    cases hp : alloc.vec.Vec.push trace e with
    | ok t2 =>
      obtain ⟨i1, hi, hiv⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by have := events.property; scalar_tac))
      simp only [hp, hi, bind_tc_ok] at h
      have hi' : i1.val = index.val + 1 := by simpa using hiv
      have := ih t2 i1 v (by omega) h
      rw [this, push_ok hp, hi', List.drop_eq_getElem_cons hlt', hev, List.append_assoc,
        List.singleton_append]
    | fail err => simp [hp] at h
    | div => simp [hp] at h

theorem append_all_ok {trace v : alloc.vec.Vec desc.Event} {events : Slice desc.Event}
    (h : desc.append_all trace events = ok v) : v.val = trace.val ++ events.val := by
  simpa using append_all_loop_ok events _ trace 0#usize v rfl h

/-! ## Slot-local store functions -/

/-- An optional write at one index. -/
def setOpt {α : Type} (v : alloc.vec.Vec α) (key : Std.Usize) : Option α → alloc.vec.Vec α
  | none => v
  | some x => v.set key x

theorem setOpt_length {α : Type} (v : alloc.vec.Vec α) (key : Std.Usize) (x : Option α) :
    (setOpt v key x).val.length = v.val.length := by
  cases x <;> simp [setOpt]

theorem setOpt_getElem?_ne {α : Type} (v : alloc.vec.Vec α) {key k : Std.Usize} (x : Option α)
    (h : key.val ≠ k.val) : (setOpt v key x).val[k.val]? = v.val[k.val]? := by
  cases x <;> simp [setOpt, List.getElem?_set_ne h]

theorem setOpt_getElem?_congr {α : Type} {v w : alloc.vec.Vec α} {k : Std.Usize} (x : Option α)
    (h : w.val[k.val]? = v.val[k.val]?) : (setOpt w k x).val[k.val]? = (setOpt v k x).val[k.val]? := by
  cases x with
  | none => exact h
  | some y => simp only [setOpt, vec_set_val, List.getElem?_set_self', h]

/-- Optional writes at distinct indices commute. -/
theorem setOpt_comm {α : Type} (v : alloc.vec.Vec α) {i j : Std.Usize} (x y : Option α)
    (h : i.val ≠ j.val) : setOpt (setOpt v i x) j y = setOpt (setOpt v j y) i x := by
  cases x <;> cases y <;> simp [setOpt, Desc.Frame.set_set_comm _ _ _ _ _ h]

/-- A store edit confined to one slot: optional state, optional lease, appended events. -/
structure Delta where
  key : Std.Usize
  state : Option desc.State
  lease : Option Std.U64
  events : List desc.Event

/-- `after` is `before` with the edit applied. -/
structure Delta.Realizes (δ : Delta) (before after : desc.Store) : Prop where
  identity : after.identity = before.identity
  resources : after.resources = setOpt before.resources δ.key δ.state
  leases : after.leases = setOpt before.leases δ.key δ.lease
  trace : after.trace.val = before.trace.val ++ δ.events

theorem Delta.realizes_none (key : Std.Usize) (store : desc.Store) :
    (⟨key, none, none, []⟩ : Delta).Realizes store store :=
  ⟨rfl, rfl, rfl, by simp⟩

/-- An edit keeps one lease per resource. -/
theorem Delta.Realizes.wf {δ : Delta} {before after : desc.Store} (h : δ.Realizes before after)
    (hwf : Wf before) : Wf after := by
  unfold Wf at *
  rw [h.leases, h.resources, setOpt_length, setOpt_length, hwf]

/-- Two stores show the same identity and the same slot at one key. -/
structure Agree (store other : desc.Store) (key : Std.Usize) : Prop where
  identity : other.identity = store.identity
  resource : other.resources.val[key.val]? = store.resources.val[key.val]?
  lease : other.leases.val[key.val]? = store.leases.val[key.val]?

/-- An edit at one slot leaves every other slot in agreement. -/
theorem Delta.Realizes.agree {δ : Delta} {before after : desc.Store} (h : δ.Realizes before after)
    {key : Std.Usize} (hk : δ.key.val ≠ key.val) : Agree before after key :=
  ⟨h.identity, by rw [h.resources, setOpt_getElem?_ne _ _ hk],
    by rw [h.leases, setOpt_getElem?_ne _ _ hk]⟩

/-- A view reads the identity and the handle's slot only. -/
theorem view_congr {store other : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hwf' : Wf other) (h : Agree store other handle.key) :
    desc.Store.view other handle = desc.Store.view store handle := by
  by_cases hs : handle.store = store.identity
  · by_cases hl : store.leases.val[handle.key.val]? = some handle.lease
    · have hc : Current store handle := ⟨hs, hl⟩
      have hc' : Current other handle := ⟨hs.trans h.identity.symm, h.lease.trans hl⟩
      rw [view_current hwf' hc', view_current hwf hc]
      have hslot : slot other handle hwf' hc' = slot store handle hwf hc := by
        have hr := h.resource
        rw [List.getElem?_eq_getElem (hc'.slot_lt hwf'),
          List.getElem?_eq_getElem (hc.slot_lt hwf)] at hr
        exact Option.some.inj hr
      rw [hslot]
    · rw [view_stale hs hl, view_stale (hs.trans h.identity.symm) (by rw [h.lease]; exact hl)]
  · rw [view_foreign hs, view_foreign (fun e => hs (e.trans h.identity))]

/-- `f` acts at slot `key` only. Every accepted return edits that slot and appends events;
the same reply and edit occur on every well-formed store that agrees at the slot and has
trace room. -/
def Local {α : Type} (f : desc.Store → Result (α × desc.Store)) (key : Std.Usize) : Prop :=
  ∀ store r after, Wf store → f store = ok (r, after) →
    ∃ δ : Delta, δ.key = key ∧ δ.Realizes store after ∧
      ∀ other, Wf other → Agree store other key →
        other.trace.val.length + δ.events.length ≤ Usize.max →
        ∃ after', f other = ok (r, after') ∧ δ.Realizes other after'

/-- A store function that never touches the store is local at every key. -/
theorem local_pure {α : Type} (r : α) (key : Std.Usize) :
    Local (fun store => ok (r, store)) key := by
  intro store r' after _ h
  cases h
  exact ⟨⟨key, none, none, []⟩, rfl, Delta.realizes_none key store,
    fun other _ _ _ => ⟨other, rfl, Delta.realizes_none key other⟩⟩

/-- Post-processing a reply preserves locality. -/
theorem Local.post {α β : Type} {f : desc.Store → Result (α × desc.Store)} {key : Std.Usize}
    (hf : Local f key) (g : α → β) {F : desc.Store → Result (β × desc.Store)}
    (hF : ∀ store, F store = (do let (r, after) ← f store; ok (g r, after))) : Local F key := by
  intro store r after hwf h
  rw [hF] at h
  cases hfs : f store with
  | ok p =>
    obtain ⟨r0, a0⟩ := p
    rw [hfs] at h
    simp only [bind_tc_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    obtain ⟨δ, hk, hr, ht⟩ := hf store r0 a0 hwf hfs
    refine ⟨δ, hk, hr, fun other hwf' hag hroom => ?_⟩
    obtain ⟨after', ho, hr'⟩ := ht other hwf' hag hroom
    exact ⟨after', by rw [hF, ho]; rfl, hr'⟩
  | fail _ => rw [hfs] at h; cases h
  | div => rw [hfs] at h; cases h

/-- Frame commutation for local store functions at distinct slots: the second order is
accepted with the same replies, and the stores agree except for the order of the two
appended blocks. -/
theorem Local.comm {α β : Type} {f : desc.Store → Result (α × desc.Store)}
    {g : desc.Store → Result (β × desc.Store)} {ka kb : Std.Usize}
    (hf : Local f ka) (hg : Local g kb) (hne : ka.val ≠ kb.val)
    {store s1 s2 : desc.Store} {ra : α} {rb : β}
    (hwf : Wf store) (h1 : f store = ok (ra, s1)) (h2 : g s1 = ok (rb, s2)) :
    ∃ (δa δb : Delta) (s1' s2' : desc.Store), δa.key = ka ∧ δb.key = kb ∧
      g store = ok (rb, s1') ∧ f s1' = ok (ra, s2') ∧
      δa.Realizes store s1 ∧ δb.Realizes s1 s2 ∧ δb.Realizes store s1' ∧ δa.Realizes s1' s2' ∧
      s2'.identity = s2.identity ∧ s2'.resources = s2.resources ∧ s2'.leases = s2.leases ∧
      s2.trace.val = store.trace.val ++ δa.events ++ δb.events ∧
      s2'.trace.val = store.trace.val ++ δb.events ++ δa.events := by
  obtain ⟨δa, hka, hra, hta⟩ := hf store ra s1 hwf h1
  obtain ⟨δb, hkb, hrb, htb⟩ := hg s1 rb s2 (hra.wf hwf) h2
  have hroom2 := s2.trace.property
  rw [hrb.trace, hra.trace] at hroom2
  simp only [List.length_append] at hroom2
  obtain ⟨s1', hg', hrb'⟩ := htb store hwf
    (by
      have := hra.agree (key := kb) (by rw [hka]; exact hne)
      exact ⟨this.identity.symm, this.resource.symm, this.lease.symm⟩)
    (by rw [hkb] at *; omega)
  obtain ⟨s2', hf', hra'⟩ := hta s1' (hrb'.wf hwf)
    (hrb'.agree (by rw [hkb]; exact Ne.symm hne))
    (by rw [hrb'.trace]; simp only [List.length_append]; omega)
  refine ⟨δa, δb, s1', s2', hka, hkb, hg', hf', hra, hrb, hrb', hra', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hra'.identity, hrb'.identity, hrb.identity, hra.identity]
  · rw [hra'.resources, hrb'.resources, hrb.resources, hra.resources, hka, hkb,
      setOpt_comm _ _ _ (Ne.symm hne)]
  · rw [hra'.leases, hrb'.leases, hrb.leases, hra.leases, hka, hkb,
      setOpt_comm _ _ _ (Ne.symm hne)]
  · rw [hrb.trace, hra.trace]
  · rw [hra'.trace, hrb'.trace]

/-! ## Locality of the generated commands

Each generated command acts at the slot of its handle. Startup refusals change nothing;
accepted calls edit that slot and append events. -/

/-- The lease column of an agreeing store has the key in range. -/
theorem Agree.key_lt {store other : desc.Store} {handle : desc.Handle}
    (h : Agree store other handle.key) (hc : Current store handle) :
    handle.key.val < other.leases.val.length := by
  have hl := h.lease.trans hc.lease
  rw [List.getElem?_eq_some_iff] at hl
  exact hl.1

theorem advance_local (handle : desc.Handle) :
    Local (fun store => desc.Store.advance store handle) handle.key := by
  intro store r after hwf h
  dsimp only at h ⊢
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err refusal =>
    rw [advance_refused hv] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact ⟨_, rfl, Delta.realizes_none handle.key store, fun other hwf' hag _ =>
      ⟨other, advance_refused ((view_congr hwf hwf' hag).trans hv),
        Delta.realizes_none handle.key other⟩⟩
  | Ok state =>
    obtain ⟨hc, _, _⟩ := view_ok hwf hv
    by_cases hlt : handle.lease.val < U64.max
    · obtain ⟨next, hn, ha⟩ := advance_ok hv hc.key hlt
      rw [ha] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      refine ⟨⟨handle.key, none, some next, []⟩, rfl, ⟨rfl, rfl, rfl, by simp⟩, ?_⟩
      intro other hwf' hag _
      obtain ⟨next', hn', ha'⟩ :=
        advance_ok ((view_congr hwf hwf' hag).trans hv) (hag.key_lt hc) hlt
      obtain rfl : next = next' := UScalar.eq_of_val_eq (hn.trans hn'.symm)
      exact ⟨{ other with leases := other.leases.set handle.key next },
        by rw [ha', hag.identity], ⟨rfl, rfl, rfl, by simp⟩⟩
    · have hmax : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      rw [advance_exhausted hv hmax] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      exact ⟨_, rfl, Delta.realizes_none handle.key store, fun other hwf' hag _ =>
        ⟨other, advance_exhausted ((view_congr hwf hwf' hag).trans hv) hmax,
          Delta.realizes_none handle.key other⟩⟩

/-- A close on an exhausted generation changes nothing. -/
theorem close_exhausted {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    (hv : desc.Store.view store handle = ok (.Ok state)) (hmax : handle.lease.val = U64.max) :
    desc.Store.close store handle = ok (.Err .Exhausted, store) := by
  simp [desc.Store.close, advance_exhausted hv hmax,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem close_local (handle : desc.Handle) :
    Local (fun store => desc.Store.close store handle) handle.key := by
  intro store r after hwf h
  dsimp only at h ⊢
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err refusal =>
    rw [close_refused hv] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact ⟨_, rfl, Delta.realizes_none handle.key store, fun other hwf' hag _ =>
      ⟨other, close_refused ((view_congr hwf hwf' hag).trans hv),
        Delta.realizes_none handle.key other⟩⟩
  | Ok state =>
    obtain ⟨hc, hstate, hlive⟩ := view_ok hwf hv
    by_cases hlt : handle.lease.val < U64.max
    · obtain ⟨next, hn, ha⟩ := advance_ok hv hc.key hlt
      have hpush : ∃ v, alloc.vec.Vec.push store.trace
          (.Close state.key (alloc.vec.Vec.len state.prefix)) = ok v ∧
          r = .Ok () ∧ after = { store with
            resources := store.resources.set handle.key { state with live := false },
            leases := store.leases.set handle.key next, trace := v } := by
        simp only [desc.Store.close, ha, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
          uncurry_apply_pair, vec_index_mut store.resources handle.key (hc.slot_lt hwf)] at h
        simp only [slot] at hstate
        rw [← hstate] at h
        cases hp : alloc.vec.Vec.push store.trace (.Close state.key (alloc.vec.Vec.len state.prefix)) with
        | ok v =>
          rw [hp] at h
          simp only [bind_tc_ok] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
          exact ⟨v, rfl, rfl, rfl⟩
        | fail _ => rw [hp] at h; cases h
        | div => rw [hp] at h; cases h
      obtain ⟨v, hp, rfl, rfl⟩ := hpush
      refine ⟨⟨handle.key, some { state with live := false }, some next,
        [.Close state.key (alloc.vec.Vec.len state.prefix)]⟩, rfl, ⟨rfl, rfl, rfl, push_ok hp⟩, ?_⟩
      intro other hwf' hag hroom
      have hv' := (view_congr hwf hwf' hag).trans hv
      obtain ⟨hc', hstate', hlive'⟩ := view_ok hwf' hv'
      rw [hstate'] at hlive'
      obtain ⟨next', hn', trace', ht', hclose⟩ :=
        close_ok hwf' hc' hlive' hlt (by simpa using hroom)
      obtain rfl : next = next' := UScalar.eq_of_val_eq (hn.trans hn'.symm)
      rw [← hstate'] at hclose ht'
      exact ⟨_, hclose, ⟨rfl, rfl, rfl, ht'⟩⟩
    · have hmax : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      rw [close_exhausted hv hmax] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      exact ⟨_, rfl, Delta.realizes_none handle.key store, fun other hwf' hag _ =>
        ⟨other, close_exhausted ((view_congr hwf hwf' hag).trans hv) hmax,
          Delta.realizes_none handle.key other⟩⟩

/-- An accepted return of the generated run past its startup checks. -/
theorem run_accepted {store : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle : desc.Handle} {state : desc.State} {r} {after : desc.Store} (hwf : Wf store)
    (hv : desc.Store.view store handle = ok (.Ok state))
    (hlen : env.val.length = program.arity.val) (hlt : handle.lease.val < U64.max)
    (h : desc.Store.run store program handle env = ok (r, after)) :
    ∃ o v stored next, next.val = handle.lease.val + 1 ∧
      desc.run_admitted program env state = ok o ∧
      desc.append_all store.trace (alloc.vec.Vec.deref o.trace) = ok v ∧
      (o.resource = some stored ∨ (o.resource = none ∧ desc.private_after_fault o state = ok stored)) ∧
      r = .Ok (o, o.resource.map
        (fun _ => { store := store.identity, key := handle.key, lease := next })) ∧
      after = { store with
        resources := store.resources.set handle.key stored,
        leases := store.leases.set handle.key next, trace := v } := by
  obtain ⟨hc, hstate, _⟩ := view_ok hwf hv
  obtain ⟨next, hn, ha⟩ := advance_ok hv hc.key hlt
  have heq : Slice.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
  have hslot : store.resources.val[handle.key.val]'(hc.slot_lt hwf) = state := hstate.symm
  simp only [desc.Store.run, hv, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    state_clone, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ha,
    uncurry_apply_pair] at h
  cases ho : desc.run_admitted program env state with
  | ok o =>
    rw [ho] at h
    simp only [bind_tc_ok] at h
    cases hap : desc.append_all store.trace (alloc.vec.Vec.deref o.trace) with
    | ok v =>
      rw [hap] at h
      simp only [bind_tc_ok] at h
      cases hres : o.resource with
      | some s =>
        simp only [hres, bind_tc_ok,
          vec_index_mut store.resources handle.key (hc.slot_lt hwf)] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
        exact ⟨o, v, s, next, hn, rfl, hap, .inl hres, by simp [hres], rfl⟩
      | none =>
        simp only [hres, vec_index store.resources handle.key (hc.slot_lt hwf),
          bind_tc_ok, hslot] at h
        cases hf : desc.private_after_fault o state with
        | ok s' =>
          simp only [hf, bind_tc_ok,
            vec_index_mut store.resources handle.key (hc.slot_lt hwf)] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
          exact ⟨o, v, s', next, hn, rfl, hap, .inr ⟨hres, hf⟩, by simp [hres], rfl⟩
        | fail _ => rw [hf] at h; cases h
        | div => rw [hf] at h; cases h
    | fail _ => rw [hap] at h; cases h
    | div => rw [hap] at h; cases h
  | fail _ => rw [ho] at h; cases h
  | div => rw [ho] at h; cases h

theorem run_local (program : desc.Program) (env : Slice Bool) (handle : desc.Handle) :
    Local (fun store => desc.Store.run store program handle env) handle.key := by
  intro store r after hwf h
  dsimp only at h ⊢
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err refusal =>
    rw [run_refused program env hv] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact ⟨_, rfl, Delta.realizes_none handle.key store, fun other hwf' hag _ =>
      ⟨other, run_refused program env ((view_congr hwf hwf' hag).trans hv),
        Delta.realizes_none handle.key other⟩⟩
  | Ok state =>
    by_cases hlen : env.val.length = program.arity.val
    · by_cases hlt : handle.lease.val < U64.max
      · obtain ⟨o, v, stored, next, hn, ho, hap, hres, rfl, rfl⟩ := run_accepted hwf hv hlen hlt h
        have hvv : v.val = store.trace.val ++ o.trace.val := by
          simpa [deref_val] using append_all_ok hap
        refine ⟨⟨handle.key, some stored, some next, o.trace.val⟩, rfl, ⟨rfl, rfl, rfl, hvv⟩, ?_⟩
        intro other hwf' hag hroom
        have hv' := (view_congr hwf hwf' hag).trans hv
        obtain ⟨hc', hstate', hlive'⟩ := view_ok hwf' hv'
        rw [hstate'] at hlive' ho
        obtain ⟨next', hn', trace', ht', hsome, hnone⟩ :=
          run_ok hwf' hc' hlive' hlen hlt ho hroom
        obtain rfl : next = next' := UScalar.eq_of_val_eq (hn.trans hn'.symm)
        rcases hres with hres | ⟨hres, hf⟩
        · refine ⟨{ other with
            resources := other.resources.set handle.key stored,
            leases := other.leases.set handle.key next, trace := trace' }, ?_, ⟨rfl, rfl, rfl, ht'⟩⟩
          rw [hsome stored hres, hres, hag.identity]
          rfl
        · rw [hstate'] at hf
          refine ⟨{ other with
            resources := other.resources.set handle.key stored,
            leases := other.leases.set handle.key next, trace := trace' }, ?_, ⟨rfl, rfl, rfl, ht'⟩⟩
          rw [hnone hres stored hf, hres]
          rfl
      · have hmax : handle.lease.val = U64.max := by
          have : handle.lease.val ≤ U64.max := by scalar_tac
          omega
        rw [run_exhausted hv hlen hmax] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
        exact ⟨_, rfl, Delta.realizes_none handle.key store, fun other hwf' hag _ =>
          ⟨other, run_exhausted ((view_congr hwf hwf' hag).trans hv) hlen hmax,
            Delta.realizes_none handle.key other⟩⟩
    · rw [run_env hv hlen] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
      exact ⟨_, rfl, Delta.realizes_none handle.key store, fun other hwf' hag _ =>
        ⟨other, run_env ((view_congr hwf hwf' hag).trans hv) hlen,
          Delta.realizes_none handle.key other⟩⟩

/-- A handle renewed by an accepted run names the same slot. -/
theorem run_renewed {store : desc.Store} {program : desc.Program} {env : Slice Bool}
    {handle renewed : desc.Handle} {o : desc.Outcome} {after : desc.Store} (hwf : Wf store)
    (h : desc.Store.run store program handle env = ok (.Ok (o, some renewed), after)) :
    renewed.key = handle.key := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err refusal => rw [run_refused program env hv] at h; cases h
  | Ok state =>
    by_cases hlen : env.val.length = program.arity.val
    · by_cases hlt : handle.lease.val < U64.max
      · obtain ⟨o', v, stored, next, -, -, -, -, hr, -⟩ := run_accepted hwf hv hlen hlt h
        cases hres : o'.resource with
        | none => rw [hres] at hr; cases hr
        | some _ =>
          rw [hres] at hr
          simp only [Option.map_some, core.result.Result.Ok.injEq, Prod.mk.injEq,
            Option.some.injEq] at hr
          rw [hr.2]
      · have hmax : handle.lease.val = U64.max := by
          have : handle.lease.val ≤ U64.max := by scalar_tac
          omega
        rw [run_exhausted hv hlen hmax] at h; cases h
    · rw [run_env hv hlen] at h; cases h

/-- A handle renewed by an accepted advance names the same slot. -/
theorem advance_renewed {store : desc.Store} {handle renewed : desc.Handle} {after : desc.Store}
    (hwf : Wf store) (h : desc.Store.advance store handle = ok (.Ok renewed, after)) :
    renewed.key = handle.key := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err refusal => rw [advance_refused hv] at h; cases h
  | Ok state =>
    obtain ⟨hc, _, _⟩ := view_ok hwf hv
    by_cases hlt : handle.lease.val < U64.max
    · obtain ⟨next, _, ha⟩ := advance_ok hv hc.key hlt
      rw [ha] at h
      cases h
      rfl
    · have hmax : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      rw [advance_exhausted hv hmax] at h; cases h

theorem suspend_local (program : desc.Program) (handle : desc.Handle) (env : alloc.vec.Vec Bool) :
    Local (fun store => desc.Once.suspend store program handle env) handle.key := by
  by_cases hlen : env.val.length = program.arity.val
  · have heq : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
    refine (advance_local handle).post (fun r => match r with
      | .Ok renewed => (.Ok { program, handle := renewed, env } :
          core.result.Result desc.Once desc.Refusal)
      | .Err refusal => .Err refusal) ?_
    intro store
    cases ha : desc.Store.advance store handle with
    | ok p =>
      obtain ⟨r, after⟩ := p
      cases r <;> simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    | fail _ => simp [desc.Once.suspend, heq, ha]
    | div => simp [desc.Once.suspend, heq, ha]
  · have hfun : (fun store => desc.Once.suspend store program handle env) =
        fun store => ok (.Err (.Run (.Scope .Environment)), store) :=
      funext fun _ => suspend_env hlen
    rw [hfun]
    exact local_pure _ _

theorem force_local (once : desc.Once) :
    Local (desc.Once.force once) once.handle.key := by
  refine (run_local once.program (alloc.vec.Vec.deref once.env) once.handle).post
    (fun r => match r with
      | .Ok entered => (.Ok entered :
          core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once))
      | .Err refusal => .Err (refusal, once)) ?_
  intro store
  cases hr : desc.Store.run store once.program once.handle (alloc.vec.Vec.deref once.env) with
  | ok p =>
    obtain ⟨r, after⟩ := p
    cases r <;> simp [desc.Once.force, hr]
  | fail _ => simp [desc.Once.force, hr]
  | div => simp [desc.Once.force, hr]

theorem discard_local (once : desc.Once) :
    Local (desc.Once.discard once) once.handle.key := by
  refine (close_local once.handle).post
    (fun r => match r with
      | .Ok () => (.Ok () : core.result.Result Unit (desc.Refusal × desc.Once))
      | .Err refusal => .Err (refusal, once)) ?_
  intro store
  cases hr : desc.Store.close store once.handle with
  | ok p =>
    obtain ⟨r, after⟩ := p
    cases r <;> simp [desc.Once.discard, hr]
  | fail _ => simp [desc.Once.discard, hr]
  | div => simp [desc.Once.discard, hr]

/-! ## Schedules -/

/-- A store command addressed to one claim. -/
inductive Command where
  | run (program : desc.Program) (env : Slice Bool)
  | close
  | advance
  | suspend (program : desc.Program) (env : alloc.vec.Vec Bool)
  | force
  | discard

/-- What a claim holds: a handle, or a suspension that owns the handle. -/
inductive Holding where
  | handle (handle : desc.Handle)
  | suspended (once : desc.Once)

/-- The slot a holding names. -/
def Holding.key : Holding → Std.Usize
  | .handle held => held.key
  | .suspended once => once.handle.key

/-- The generated reply of one command; `mismatch` marks a command the holding cannot take. -/
inductive Reply where
  | run (result : core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal)
  | close (result : core.result.Result Unit desc.Refusal)
  | advance (result : core.result.Result desc.Handle desc.Refusal)
  | suspend (result : core.result.Result desc.Once desc.Refusal)
  | force (result : core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once))
  | discard (result : core.result.Result Unit (desc.Refusal × desc.Once))
  | mismatch

/-- A run renews the handle it returns; otherwise the claim keeps the consumed or
refused handle. -/
def Holding.ofRun (held : desc.Handle) :
    core.result.Result (desc.Outcome × Option desc.Handle) desc.Refusal → Holding
  | .Ok (_, some renewed) => .handle renewed
  | _ => .handle held

def Holding.ofAdvance (held : desc.Handle) : core.result.Result desc.Handle desc.Refusal → Holding
  | .Ok renewed => .handle renewed
  | .Err _ => .handle held

def Holding.ofSuspend (held : desc.Handle) : core.result.Result desc.Once desc.Refusal → Holding
  | .Ok once => .suspended once
  | .Err _ => .handle held

/-- A refused force or discard keeps the suspension; `force_saved` and `discard_saved` show
that the generated code returns it unchanged. -/
def Holding.ofForce (once : desc.Once) :
    core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once) → Holding
  | .Ok (_, some renewed) => .handle renewed
  | .Ok (_, none) => .handle once.handle
  | .Err _ => .suspended once

def Holding.ofDiscard (once : desc.Once) : core.result.Result Unit (desc.Refusal × desc.Once) → Holding
  | .Ok _ => .handle once.handle
  | .Err _ => .suspended once

theorem force_saved {once saved : desc.Once} {refusal : desc.Refusal} {store after : desc.Store}
    (h : desc.Once.force once store = ok (.Err (refusal, saved), after)) : saved = once := by
  cases hr : desc.Store.run store once.program once.handle (alloc.vec.Vec.deref once.env) with
  | ok p =>
    obtain ⟨r, a⟩ := p
    cases r <;> simp [desc.Once.force, hr] at h
    exact h.2.1.symm
  | fail _ => simp [desc.Once.force, hr] at h
  | div => simp [desc.Once.force, hr] at h

theorem discard_saved {once saved : desc.Once} {refusal : desc.Refusal} {store after : desc.Store}
    (h : desc.Once.discard once store = ok (.Err (refusal, saved), after)) : saved = once := by
  cases hr : desc.Store.close store once.handle with
  | ok p =>
    obtain ⟨r, a⟩ := p
    cases r <;> simp [desc.Once.discard, hr] at h
    exact h.2.1.symm
  | fail _ => simp [desc.Once.discard, hr] at h
  | div => simp [desc.Once.discard, hr] at h

/-- One command on one holding: the generated call, its reply, and the holding after it. -/
def step : Command → Holding → desc.Store → Result ((Reply × Holding) × desc.Store)
  | .run program env, .handle handle, store => do
    let (r, after) ← desc.Store.run store program handle env
    ok ((.run r, Holding.ofRun handle r), after)
  | .close, .handle handle, store => do
    let (r, after) ← desc.Store.close store handle
    ok ((.close r, .handle handle), after)
  | .advance, .handle handle, store => do
    let (r, after) ← desc.Store.advance store handle
    ok ((.advance r, Holding.ofAdvance handle r), after)
  | .suspend program env, .handle handle, store => do
    let (r, after) ← desc.Once.suspend store program handle env
    ok ((.suspend r, Holding.ofSuspend handle r), after)
  | .force, .suspended once, store => do
    let (r, after) ← desc.Once.force once store
    ok ((.force r, Holding.ofForce once r), after)
  | .discard, .suspended once, store => do
    let (r, after) ← desc.Once.discard once store
    ok ((.discard r, Holding.ofDiscard once r), after)
  | _, holding, store => ok ((.mismatch, holding), store)

theorem step_local (command : Command) (holding : Holding) :
    Local (step command holding) holding.key := by
  cases command with
  | run program env =>
    cases holding with
    | handle held => exact (run_local program env held).post _ (fun _ => rfl)
    | suspended _ => exact local_pure _ _
  | close =>
    cases holding with
    | handle held => exact (close_local held).post _ (fun _ => rfl)
    | suspended _ => exact local_pure _ _
  | advance =>
    cases holding with
    | handle held => exact (advance_local held).post _ (fun _ => rfl)
    | suspended _ => exact local_pure _ _
  | suspend program env =>
    cases holding with
    | handle held => exact (suspend_local program held env).post _ (fun _ => rfl)
    | suspended _ => exact local_pure _ _
  | force =>
    cases holding with
    | handle _ => exact local_pure _ _
    | suspended once => exact (force_local once).post _ (fun _ => rfl)
  | discard =>
    cases holding with
    | handle _ => exact local_pure _ _
    | suspended once => exact (discard_local once).post _ (fun _ => rfl)

/-- Inversion of a post-processed accepted call. -/
theorem post_ok {α β : Type} {x : Result (α × desc.Store)} {g : α → β} {y : β} {after : desc.Store}
    (h : (do let (r, after) ← x; ok (g r, after)) = ok (y, after)) :
    ∃ r, x = ok (r, after) ∧ y = g r := by
  cases x with
  | ok p =>
    obtain ⟨r, a⟩ := p
    simp only [bind_tc_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj h)
    exact ⟨r, rfl, rfl⟩
  | fail _ => cases h
  | div => cases h

/-- A suspension built by an accepted suspend names the same slot. -/
theorem suspend_renewed {store : desc.Store} {program : desc.Program} {handle : desc.Handle}
    {env : alloc.vec.Vec Bool} {once : desc.Once} {after : desc.Store} (hwf : Wf store)
    (h : desc.Once.suspend store program handle env = ok (.Ok once, after)) :
    once.handle.key = handle.key := by
  by_cases hlen : env.val.length = program.arity.val
  · have heq : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
    cases ha : desc.Store.advance store handle with
    | ok p =>
      obtain ⟨r, a⟩ := p
      cases r with
      | Ok renewed =>
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch] at h
        rw [← h.1]
        exact advance_renewed hwf ha
      | Err _ =>
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from] at h
    | fail _ => simp [desc.Once.suspend, heq, ha] at h
    | div => simp [desc.Once.suspend, heq, ha] at h
  · rw [suspend_env hlen] at h
    cases h

/-- Every command keeps the slot of its claim. -/
theorem step_key {command : Command} {holding holding' : Holding} {reply : Reply}
    {store after : desc.Store} (hwf : Wf store)
    (h : step command holding store = ok ((reply, holding'), after)) : holding'.key = holding.key := by
  cases command <;> cases holding <;> simp only [step] at h
  case run.handle program env held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    match r, hr with
    | .Ok (_, some renewed), hr => exact run_renewed hwf hr
    | .Ok (_, none), _ => rfl
    | .Err _, _ => rfl
  case close.handle held =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    rfl
  case advance.handle held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    match r, hr with
    | .Ok renewed, hr => exact advance_renewed hwf hr
    | .Err _, _ => rfl
  case suspend.handle program env held =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    match r, hr with
    | .Ok once, hr => exact suspend_renewed hwf hr
    | .Err _, _ => rfl
  case force.suspended once =>
    obtain ⟨r, hr, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    match r, hr with
    | .Ok (o, some renewed), hr =>
      cases hrun : desc.Store.run store once.program once.handle (alloc.vec.Vec.deref once.env) with
      | ok p =>
        obtain ⟨r', a'⟩ := p
        cases r' with
        | Ok entered =>
          simp [desc.Once.force, hrun] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact run_renewed hwf hrun
        | Err _ => simp [desc.Once.force, hrun] at hr
      | fail _ => simp [desc.Once.force, hrun] at hr
      | div => simp [desc.Once.force, hrun] at hr
    | .Ok (_, none), _ => rfl
    | .Err _, _ => rfl
  case discard.suspended once =>
    obtain ⟨r, -, he⟩ := post_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    match r with
    | .Ok _ => rfl
    | .Err _ => rfl
  all_goals (obtain ⟨-, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Result.ok.inj h)).1; rfl)

/-- The events a command appended: the trace suffix past the old length. -/
def appended (before after : desc.Store) : List desc.Event :=
  after.trace.val.drop before.trace.val.length

theorem appended_eq {before after : desc.Store} {events : List desc.Event}
    (h : after.trace.val = before.trace.val ++ events) : appended before after = events := by
  rw [appended, h, List.drop_left' rfl]

/-- A schedule: commands addressed to claim indices. -/
abbrev Schedule (n : ℕ) := List (Fin n × Command)

/-- Execute a schedule, threading each claim's holding. The keyed log records, for each
command, the slot of its claim and the events it appended; the store keeps one flat trace. -/
def exec {n : ℕ} : Schedule n → (Fin n → Holding) → desc.Store →
    Result ((List (Fin n × Reply) × List Block × (Fin n → Holding)) × desc.Store)
  | [], holdings, store => ok (([], [], holdings), store)
  | (i, command) :: rest, holdings, store =>
    step command (holdings i) store >>= fun first =>
    exec rest (Function.update holdings i first.1.2) first.2 >>= fun later =>
    ok (((i, first.1.1) :: later.1.1, ((holdings i).key, appended store first.2) :: later.1.2.1,
      later.1.2.2), later.2)

/-- One accepted step of a schedule. -/
theorem exec_cons_ok {n : ℕ} {i : Fin n} {command : Command} {rest : Schedule n}
    {holdings final : Fin n → Holding} {store after : desc.Store} {replies : List (Fin n × Reply)}
    {log : List Block}
    (h : exec ((i, command) :: rest) holdings store = ok ((replies, log, final), after)) :
    ∃ reply holding middle replies' log',
      step command (holdings i) store = ok ((reply, holding), middle) ∧
      exec rest (Function.update holdings i holding) middle = ok ((replies', log', final), after) ∧
      replies = (i, reply) :: replies' ∧
      log = ((holdings i).key, appended store middle) :: log' := by
  simp only [exec] at h
  cases hs : step command (holdings i) store with
  | ok p =>
    obtain ⟨⟨reply, holding⟩, middle⟩ := p
    rw [hs] at h
    simp only [bind_tc_ok] at h
    cases he : exec rest (Function.update holdings i holding) middle with
    | ok q =>
      obtain ⟨⟨replies', log', final'⟩, after'⟩ := q
      rw [he] at h
      simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨reply, holding, middle, replies', log', rfl, he, rfl, rfl⟩
    | fail _ => rw [he] at h; cases h
    | div => rw [he] at h; cases h
  | fail _ => rw [hs] at h; cases h
  | div => rw [hs] at h; cases h

/-- An accepted step followed by an accepted rest is an accepted schedule. -/
theorem exec_cons_of {n : ℕ} {i : Fin n} {command : Command} {rest : Schedule n}
    {holdings final : Fin n → Holding} {store middle after : desc.Store} {reply : Reply} {holding : Holding}
    {replies : List (Fin n × Reply)} {log : List Block}
    (h1 : step command (holdings i) store = ok ((reply, holding), middle))
    (h2 : exec rest (Function.update holdings i holding) middle = ok ((replies, log, final), after)) :
    exec ((i, command) :: rest) holdings store =
      ok (((i, reply) :: replies,
        ((holdings i).key, appended store middle) :: log, final), after) := by
  simp only [exec, h1, h2, bind_tc_ok]

/-- The keyed log flattens to exactly the events appended to the store trace. -/
theorem trace_eq_flatten {n : ℕ} :
    ∀ (s : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block), Wf store →
      exec s holdings store = ok ((replies, log, final), after) →
      Wf after ∧ after.trace.val = store.trace.val ++ flatten log
  | [], _, _, _, _, _, _, hwf, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨hwf, by simp [flatten]⟩
  | (i, command) :: rest, holdings, final, store, after, replies, log, hwf, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, rfl, rfl⟩ := exec_cons_ok h
    obtain ⟨δ, -, hr, -⟩ := step_local command (holdings i) store _ _ hwf h1
    obtain ⟨hwf', ht⟩ := trace_eq_flatten rest _ final middle after replies' log' (hr.wf hwf) h2
    refine ⟨hwf', ?_⟩
    rw [ht, hr.trace, appended_eq hr.trace]
    simp [flatten, List.append_assoc]

/-- Every claim keeps its slot through a schedule. -/
theorem exec_keys {n : ℕ} :
    ∀ (s : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block), Wf store →
      exec s holdings store = ok ((replies, log, final), after) →
      ∀ i, (final i).key = (holdings i).key
  | [], _, _, _, _, _, _, _, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, -, rfl⟩, -⟩ := h
    exact fun _ => rfl
  | (i, command) :: rest, holdings, final, store, after, replies, log, hwf, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, -, -⟩ := exec_cons_ok h
    obtain ⟨δ, -, hr, -⟩ := step_local command (holdings i) store _ _ hwf h1
    have hk := exec_keys rest _ final middle after replies' log' (hr.wf hwf) h2
    intro j
    rw [hk j]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact step_key hwf h1
    · rw [Function.update_of_ne hj]

/-- Stores that differ at most in the contents of equally long traces. -/
structure Similar (store other : desc.Store) : Prop where
  identity : other.identity = store.identity
  resources : other.resources = store.resources
  leases : other.leases = store.leases
  length : other.trace.val.length = store.trace.val.length

theorem Similar.refl (store : desc.Store) : Similar store store := ⟨rfl, rfl, rfl, rfl⟩

theorem Similar.trans {a b c : desc.Store} (h : Similar a b) (h' : Similar b c) : Similar a c :=
  ⟨h'.identity.trans h.identity, h'.resources.trans h.resources, h'.leases.trans h.leases,
    h'.length.trans h.length⟩

theorem Similar.wf {store other : desc.Store} (h : Similar store other) (hwf : Wf store) :
    Wf other := by
  unfold Wf at *
  rw [h.leases, h.resources, hwf]

/-- Commands never read trace contents: a similar store gives the same reply and edit. -/
theorem Local.similar {α : Type} {f : desc.Store → Result (α × desc.Store)} {key : Std.Usize}
    (hf : Local f key) {store other after : desc.Store} {r : α} (hwf : Wf store)
    (hs : Similar store other) (h : f store = ok (r, after)) :
    ∃ (δ : Delta) (after' : desc.Store), δ.Realizes store after ∧ f other = ok (r, after') ∧
      δ.Realizes other after' ∧ Similar after after' := by
  obtain ⟨δ, -, hr, ht⟩ := hf store r after hwf h
  have hroom := after.trace.property
  rw [hr.trace, List.length_append] at hroom
  obtain ⟨after', hf', hr'⟩ := ht other (hs.wf hwf)
    ⟨hs.identity, by rw [hs.resources], by rw [hs.leases]⟩ (by rw [hs.length]; exact hroom)
  refine ⟨δ, after', hr, hf', hr', ?_, ?_, ?_, ?_⟩
  · rw [hr'.identity, hr.identity, hs.identity]
  · rw [hr'.resources, hr.resources, hs.resources]
  · rw [hr'.leases, hr.leases, hs.leases]
  · rw [hr'.trace, hr.trace, List.length_append, List.length_append, hs.length]

/-- A schedule gives the same replies, log and holdings on a similar store. -/
theorem exec_similar {n : ℕ} :
    ∀ (s : Schedule n) (holdings final : Fin n → Holding) (store other after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block), Wf store → Similar store other →
      exec s holdings store = ok ((replies, log, final), after) →
      ∃ after', exec s holdings other = ok ((replies, log, final), after') ∧ Similar after after'
  | [], _, _, _, other, _, _, _, _, hs, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨other, rfl, hs⟩
  | (i, command) :: rest, holdings, final, store, other, after, replies, log, hwf, hs, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, rfl, rfl⟩ := exec_cons_ok h
    obtain ⟨δ, middle', hr, h1', hr', hs'⟩ := (step_local command (holdings i)).similar hwf hs h1
    obtain ⟨after', h2', hs''⟩ :=
      exec_similar rest _ final middle middle' after replies' log' (hr.wf hwf) hs' h2
    refine ⟨after', ?_, hs''⟩
    rw [exec_cons_of h1' h2', appended_eq hr.trace, appended_eq hr'.trace]

/-- Two adjacent commands on claims with distinct slots exchange: the exchanged schedule is
accepted with the same final holdings, its replies and log differ by one exchange, and the final
stores are similar. -/
theorem exec_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c d : Command) (rest : Schedule n)
    {holdings final : Fin n → Holding} {store after : desc.Store} {replies : List (Fin n × Reply)}
    {log : List Block} (hwf : Wf store) (hkey : (holdings i).key.val ≠ (holdings j).key.val)
    (h : exec ((i, c) :: (j, d) :: rest) holdings store = ok ((replies, log, final), after)) :
    ∃ replies' log' after',
      exec ((j, d) :: (i, c) :: rest) holdings store = ok ((replies', log', final), after') ∧
      Swap replies replies' ∧ Swap log log' ∧ Similar after after' := by
  obtain ⟨ra, ta, m1, R1, L1, h1, h2, rfl, rfl⟩ := exec_cons_ok h
  obtain ⟨rb, tb, m2, R2, L2, h3, h4, rfl, rfl⟩ := exec_cons_ok h2
  rw [Function.update_of_ne (Ne.symm hij)] at h3
  obtain ⟨δa, δb, m1', m2', hka, hkb, h3', h1', hra, hrb, hrb', hra', hid, hres, hlea, ht2, ht2'⟩ :=
    Local.comm (step_local c (holdings i)) (step_local d (holdings j)) hkey hwf h1 h3
  have hs : Similar m2 m2' := ⟨hid, hres, hlea, by rw [ht2, ht2']; simp; omega⟩
  have hupd : Function.update (Function.update holdings i ta) j tb =
      Function.update (Function.update holdings j tb) i ta := Function.update_comm hij _ _ _
  rw [hupd] at h4
  obtain ⟨after', h4', hs'⟩ := exec_similar rest _ final m2 m2' after R2 L2
    (hrb.wf (hra.wf hwf)) hs h4
  have h1'' : step c (Function.update holdings j tb i) m1' = ok ((ra, ta), m2') := by
    rw [Function.update_of_ne hij]
    exact h1'
  refine ⟨(j, rb) :: (i, ra) :: R2,
    ((holdings j).key, appended store m1') ::
      ((Function.update holdings j tb i).key, appended m1' m2') :: L2,
    after', exec_cons_of h3' (exec_cons_of h1'' h4'), ?_, ?_, hs'⟩
  · exact .swap [] R2 (i, ra) (j, rb) hij
  · rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij), appended_eq hra.trace,
      appended_eq hrb.trace, appended_eq hrb'.trace, appended_eq hra'.trace]
    exact .swap [] L2 _ _ (fun e => hkey (congrArg (fun k : Std.Usize => k.val) e))

/-- An accepted concatenation runs its parts in sequence. -/
theorem exec_append_ok {n : ℕ} :
    ∀ (pre post : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block),
      exec (pre ++ post) holdings store = ok ((replies, log, final), after) →
      ∃ R1 L1 T1 middle R2 L2, exec pre holdings store = ok ((R1, L1, T1), middle) ∧
        exec post T1 middle = ok ((R2, L2, final), after) ∧ replies = R1 ++ R2 ∧ log = L1 ++ L2
  | [], post, holdings, _, store, _, replies, log, h =>
    ⟨[], [], holdings, store, replies, log, rfl, h, rfl, rfl⟩
  | (i, command) :: pre, post, holdings, final, store, after, replies, log, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, rfl, rfl⟩ := exec_cons_ok h
    obtain ⟨R1, L1, T1, mid, R2, L2, h3, h4, rfl, rfl⟩ :=
      exec_append_ok pre post _ final middle after replies' log' h2
    exact ⟨_, _, T1, mid, R2, L2, exec_cons_of h1 h3, h4, rfl, rfl⟩

/-- Accepted parts in sequence give an accepted concatenation. -/
theorem exec_append_of {n : ℕ} :
    ∀ (pre post : Schedule n) {holdings T1 final : Fin n → Holding} {store middle after : desc.Store}
      {R1 R2 : List (Fin n × Reply)} {L1 L2 : List Block},
      exec pre holdings store = ok ((R1, L1, T1), middle) →
      exec post T1 middle = ok ((R2, L2, final), after) →
      exec (pre ++ post) holdings store = ok ((R1 ++ R2, L1 ++ L2, final), after)
  | [], post, holdings, T1, final, store, middle, after, R1, R2, L1, L2, h1, h2 => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h1
    exact h2
  | (i, command) :: pre, post, holdings, T1, final, store, middle, after, R1, R2, L1, L2, h1, h2 => by
    obtain ⟨reply, holding, m, R1', L1', h3, h4, rfl, rfl⟩ := exec_cons_ok h1
    exact exec_cons_of h3 (exec_append_of pre post h4 h2)

/-- Claims with injective slots exchange anywhere in a schedule. -/
theorem exec_swap_at {n : ℕ} {s s' : Schedule n} (hs : Swap s s') {holdings final : Fin n → Holding}
    {store after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hwf : Wf store) (hinj : Function.Injective fun i => (holdings i).key)
    (h : exec s holdings store = ok ((replies, log, final), after)) :
    ∃ replies' log' after', exec s' holdings store = ok ((replies', log', final), after') ∧
      Swap replies replies' ∧ Swap log log' ∧ Similar after after' := by
  obtain ⟨pre, post, ⟨i, c⟩, ⟨j, d⟩, hij⟩ := hs
  obtain ⟨R1, L1, T1, middle, R2, L2, h1, h2, rfl, rfl⟩ := exec_append_ok pre _ _ final _ _ _ _ h
  obtain ⟨hwf', -⟩ := trace_eq_flatten pre holdings T1 store middle R1 L1 hwf h1
  have hk := exec_keys pre holdings T1 store middle R1 L1 hwf h1
  have hkey : (T1 i).key.val ≠ (T1 j).key.val := by
    rw [hk i, hk j]
    intro e
    exact hij (hinj (UScalar.eq_of_val_eq e))
  obtain ⟨R2', L2', after', h2', hR, hL, hsim⟩ := exec_swap hij c d post hwf' hkey h2
  refine ⟨R1 ++ R2', L1 ++ L2', after', exec_append_of pre _ h1 h2', ?_, ?_, hsim⟩
  · obtain ⟨p, q, a, b, hab⟩ := hR
    simpa using Swap.swap (R1 ++ p) q a b hab
  · obtain ⟨p, q, a, b, hab⟩ := hL
    simpa using Swap.swap (L1 ++ p) q a b hab

/-- Schedules related by exchanges of adjacent commands on distinct claims are accepted
together. Final holdings, identity, resources and leases agree; replies and logs are related
by the same kind of exchanges; each trace is the old trace followed by its flattened log. -/
theorem exec_equiv {n : ℕ} {s s' : Schedule n} (hs : Equiv s s') {holdings final : Fin n → Holding}
    {store after : desc.Store} {replies : List (Fin n × Reply)} {log : List Block}
    (hwf : Wf store) (hinj : Function.Injective fun i => (holdings i).key)
    (h : exec s holdings store = ok ((replies, log, final), after)) :
    ∃ replies' log' after', exec s' holdings store = ok ((replies', log', final), after') ∧
      Equiv replies replies' ∧ Equiv log log' ∧ after'.identity = after.identity ∧
      after'.resources = after.resources ∧ after'.leases = after.leases ∧
      after'.trace.val = store.trace.val ++ flatten log' := by
  induction hs with
  | refl =>
    exact ⟨replies, log, after, h, .refl, .refl, rfl, rfl, rfl,
      (trace_eq_flatten _ _ _ _ _ _ _ hwf h).2⟩
  | tail _ hstep ih =>
    obtain ⟨R1, L1, A1, h1, hR1, hL1, hid1, hres1, hlea1, -⟩ := ih
    obtain ⟨R2, L2, A2, h2, hR2, hL2, hsim⟩ := exec_swap_at hstep hwf hinj h1
    exact ⟨R2, L2, A2, h2, hR1.tail hR2, hL1.tail hL2, hsim.identity.trans hid1,
      hsim.resources.trans hres1, hsim.leases.trans hlea1,
      (trace_eq_flatten _ _ _ _ _ _ _ hwf h2).2⟩

/-- Two commands of any kind on holdings with distinct slots commute; `suspend`, `force` and
`discard` obey the same law as `run`, `close` and `advance`. -/
theorem step_comm (c d : Command) {ta tb ta' tb' : Holding} {ra rb : Reply}
    {store s1 s2 : desc.Store} (hkey : ta.key.val ≠ tb.key.val) (hwf : Wf store)
    (h1 : step c ta store = ok ((ra, ta'), s1)) (h2 : step d tb s1 = ok ((rb, tb'), s2)) :
    ∃ s1' s2', step d tb store = ok ((rb, tb'), s1') ∧ step c ta s1' = ok ((ra, ta'), s2') ∧
      s2'.identity = s2.identity ∧ s2'.resources = s2.resources ∧ s2'.leases = s2.leases ∧
      s2.trace.val.length = s2'.trace.val.length := by
  obtain ⟨δa, δb, s1', s2', -, -, h3, h4, -, -, -, -, hid, hres, hlea, ht, ht'⟩ :=
    Local.comm (step_local c ta) (step_local d tb) hkey hwf h1 h2
  exact ⟨s1', s2', h3, h4, hid, hres, hlea, by rw [ht, ht']; simp; omega⟩

/-- One `Owns` context gives distinct claims distinct slots. -/
theorem keys_injective {store : desc.Store} {claims : List Claim} (h : Owns store claims) :
    Function.Injective fun i : Fin claims.length => (Holding.handle (claims.get i).handle).key := by
  intro i j hk
  have hd := h.distinct
  rw [List.nodup_iff_injective_get] at hd
  have hi := (view_ok h.invariant.shape (h.views _ (List.get_mem claims i))).1.identity
  have hj := (view_ok h.invariant.shape (h.views _ (List.get_mem claims j))).1.identity
  have heq : (claims.map fun claim => resourceId claim.handle).get ⟨i.val, by simp⟩ =
      (claims.map fun claim => resourceId claim.handle).get ⟨j.val, by simp⟩ := by
    simp only [Holding.key, List.get_eq_getElem] at hk hi hj
    simp [resourceId, hi, hj, hk]
  exact Fin.ext (by simpa using congrArg Fin.val (hd heq))

/-! ## Pins -/

/-- Claim indices and keys of the two-cell fixture. -/
def c0 : Fin 2 := ⟨0, by decide⟩

def c1 : Fin 2 := ⟨1, by decide⟩

/-- Pin: entries of distinct keys exchange; entries of one key keep their order. -/
theorem equiv_pin :
    Equiv [(c0, true), (c1, false), (c0, false)] [(c1, false), (c0, true), (c0, false)] ∧
      ¬ Equiv [(c0, true), (c0, false)] [(c0, false), (c0, true)] := by
  refine ⟨(equiv_iff_project _ _).2 (by decide), fun h => ?_⟩
  have := (equiv_iff_project _ _).1 h c0
  simp [project] at this

/-- The fixture's holdings: the first cell's handle, then the second's. -/
def pairTokens (i : Fin 2) : Holding :=
  if i.val = 0 then .handle (Frame.first 0#u64).handle else .handle Frame.second.handle

theorem pair_injective : Function.Injective fun i => (pairTokens i).key := by
  decide

def noEnv : alloc.vec.Vec Bool := alloc.vec.Vec.new Bool

/-- Suspend a write on the first claim, close the second claim, then force the suspension. -/
def onceSchedule : Schedule 2 :=
  [(c0, .suspend (Frame.write true) noEnv), (c1, .close), (c0, .force)]

/-- The same schedule with the first two commands exchanged. -/
def swappedSchedule : Schedule 2 :=
  [(c1, .close), (c0, .suspend (Frame.write true) noEnv), (c0, .force)]

/-- The suspension of the constant write on the first cell. -/
def suspendedWrite (lease : Std.U64) : desc.Once :=
  { program := Frame.write true, handle := ⟨7#u32, 0#usize, lease⟩, env := noEnv }

theorem once_schedule_runs :
    ∃ replies log final after,
      exec onceSchedule pairTokens (Frame.pairStore 0#u64) = ok ((replies, log, final), after) ∧
      after.trace.val = [.Close 1#usize 0#usize, .Write 0#usize true] := by
  have hwf0 : Wf (Frame.pairStore 0#u64) := rfl
  have hc0 : Current (Frame.pairStore 0#u64) (Frame.first 0#u64).handle := ⟨rfl, rfl⟩
  obtain ⟨n1, hn1, hsus⟩ := suspend_ok (program := Frame.write true) (env := noEnv) hwf0 hc0 rfl
    (by simp [Frame.first]; scalar_tac) rfl
  have e1 : step (.suspend (Frame.write true) noEnv) (pairTokens c0) (Frame.pairStore 0#u64) =
      ok ((Reply.suspend (.Ok (suspendedWrite n1)), Holding.suspended (suspendedWrite n1)),
        { Frame.pairStore 0#u64 with
          leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 }) := by
    have ht0 : pairTokens c0 = .handle (Frame.first 0#u64).handle := rfl
    rw [ht0]
    simp only [step, hsus, bind_tc_ok, Holding.ofSuspend]
    rfl
  -- second command: close the second cell
  have hwf1 : Wf { Frame.pairStore 0#u64 with
      leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 } :=
    wf_set_lease _ _ hwf0
  have hc1 : Current { Frame.pairStore 0#u64 with
      leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 }
      Frame.second.handle := ⟨rfl, rfl⟩
  obtain ⟨n2, -, t2, ht2, hclose⟩ := close_ok hwf1 hc1 rfl (by simp [Frame.second]; scalar_tac)
    (by simp [Frame.pairStore]; scalar_tac)
  obtain ⟨store2, e2, hwf2, ht2', hc2, hr2⟩ : ∃ store2,
      step .close (Function.update pairTokens c0 (Holding.suspended (suspendedWrite n1)) c1)
        { Frame.pairStore 0#u64 with
          leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key n1 } =
        ok ((Reply.close (.Ok ()), Holding.handle Frame.second.handle), store2) ∧
      Wf store2 ∧ store2.trace.val = [.Close 1#usize 0#usize] ∧
      Current store2 (suspendedWrite n1).handle ∧
      store2.resources.val[0]? = some (Frame.cell 0#usize) := by
    have ht1 : Function.update pairTokens c0 (Holding.suspended (suspendedWrite n1)) c1 =
        .handle Frame.second.handle := by
      rw [Function.update_of_ne (by decide)]
      rfl
    rw [ht1]
    refine ⟨_, by simp only [step, hclose, bind_tc_ok]; rfl, wf_run_commit hwf1 _ _ _ _, ?_, ⟨rfl, ?_⟩, ?_⟩
    · rw [ht2]
      rfl
    · simp [suspendedWrite, Frame.second, Frame.pairStore, Frame.first]
    · simp [Frame.second, Frame.pairStore]
  -- third command: force the suspension on the first cell
  obtain ⟨o, a, ho, hres, htr, -⟩ := Frame.write_returns true (alloc.vec.Vec.deref noEnv)
    (Frame.cell 0#usize) (by decide) (by decide) (by simp [Frame.cell]; scalar_tac)
  have hslot : slot store2 (suspendedWrite n1).handle hwf2 hc2 = Frame.cell 0#usize := by
    have h0 := hr2
    have hk : (suspendedWrite n1).handle.key.val = 0 := rfl
    simp only [slot]
    rw [List.getElem?_eq_getElem (by rw [← hk]; exact hc2.slot_lt hwf2)] at h0
    simpa [hk] using h0
  obtain ⟨n3, -, t3, ht3, hsome, -⟩ := run_ok hwf2 hc2 (by rw [hslot]; rfl)
    (by rfl : (alloc.vec.Vec.deref noEnv).val.length = (Frame.write true).arity.val)
    (by simp only [suspendedWrite]; rw [hn1]; simp [Frame.first]; scalar_tac)
    (by rw [hslot]; exact ho) (by rw [ht2', htr]; scalar_tac)
  obtain ⟨store3, reply3, token3, e3, ht3'⟩ : ∃ store3 reply3 token3,
      step .force (Function.update (Function.update pairTokens c0
        (Holding.suspended (suspendedWrite n1))) c1 (Holding.handle Frame.second.handle) c0) store2 =
        ok ((reply3, token3), store3) ∧
      store3.trace.val = [.Close 1#usize 0#usize, .Write 0#usize true] := by
    have ht2 : Function.update (Function.update pairTokens c0
        (Holding.suspended (suspendedWrite n1))) c1 (Holding.handle Frame.second.handle) c0 =
        .suspended (suspendedWrite n1) := by
      rw [Function.update_of_ne (by decide), Function.update_self]
    rw [ht2]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    rotate_left 3
    · simp only [step, desc.Once.force, suspendedWrite] at hsome ⊢
      rw [hsome a hres]
      rfl
    · rw [ht3, ht2', htr]
      rfl
  exact ⟨_, _, _, _, exec_cons_of e1 (exec_cons_of e2 (exec_cons_of e3 rfl)), ht3'⟩


/-- Pin: `suspend` and `close` on distinct claims exchange inside a schedule that later
forces the suspension; the exchanged schedule runs with equivalent replies and log. -/
theorem once_schedule_pin :
    ∃ replies log final after replies' log' after',
      exec onceSchedule pairTokens (Frame.pairStore 0#u64) = ok ((replies, log, final), after) ∧
      exec swappedSchedule pairTokens (Frame.pairStore 0#u64) =
        ok ((replies', log', final), after') ∧
      Equiv replies replies' ∧ Equiv log log' ∧ after'.identity = after.identity ∧
      after'.resources = after.resources ∧ after'.leases = after.leases ∧
      after.trace.val = [.Close 1#usize 0#usize, .Write 0#usize true] := by
  obtain ⟨R, L, T, A, h, ht⟩ := once_schedule_runs
  obtain ⟨R', L', A', h', hR, hL, hid, hres, hlea, -⟩ := exec_equiv
    (Relation.ReflTransGen.single (Swap.swap [] [(c0, Command.force)]
      (c0, Command.suspend (Frame.write true) noEnv) (c1, Command.close) (by decide)))
    (rfl : Wf (Frame.pairStore 0#u64)) pair_injective h
  exact ⟨R, L, T, A, R', L', A', h, h', hR, hL, hid, hres, hlea, ht⟩

/-- Pin: the two-cell fixture's `Owns` context gives injective slots. -/
theorem pair_keys_pin :
    Function.Injective fun i : Fin [Frame.first 0#u64, Frame.second].length =>
      (Holding.handle ([Frame.first 0#u64, Frame.second].get i).handle).key :=
  keys_injective (Frame.pair_owns 0#u64)

end Desc.FrameSchedule

/-- info: 'Desc.FrameSchedule.Swap' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Swap

/-- info: 'Desc.FrameSchedule.Equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Equiv

/-- info: 'Desc.FrameSchedule.project' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.project

/-- info: 'Desc.FrameSchedule.Swap.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Swap.symm

/-- info: 'Desc.FrameSchedule.Swap.cons' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Swap.cons

/-- info: 'Desc.FrameSchedule.Equiv.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Equiv.symm

/-- info: 'Desc.FrameSchedule.Equiv.cons' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Equiv.cons

/-- info: 'Desc.FrameSchedule.project_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.project_append

/-- info: 'Desc.FrameSchedule.project_cons_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.project_cons_self

/-- info: 'Desc.FrameSchedule.project_cons_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.project_cons_ne

/-- info: 'Desc.FrameSchedule.project_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.project_nil

/-- info: 'Desc.FrameSchedule.Swap.project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Swap.project

/-- info: 'Desc.FrameSchedule.move_front' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.move_front

/-- info: 'Desc.FrameSchedule.first_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.first_split

/-- info: 'Desc.FrameSchedule.project_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.project_eq_nil

/-- info: 'Desc.FrameSchedule.equiv_iff_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.equiv_iff_project

/-- info: 'Desc.FrameSchedule.Block' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Block

/-- info: 'Desc.FrameSchedule.flatten' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.flatten

/-- info: 'Desc.FrameSchedule.push_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.push_ok

/-- info: 'Desc.FrameSchedule.append_all_loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.append_all_loop_ok

/-- info: 'Desc.FrameSchedule.append_all_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.append_all_ok

/-- info: 'Desc.FrameSchedule.setOpt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.setOpt

/-- info: 'Desc.FrameSchedule.setOpt_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.setOpt_length

/-- info: 'Desc.FrameSchedule.setOpt_getElem?_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.setOpt_getElem?_ne

/-- info: 'Desc.FrameSchedule.setOpt_getElem?_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.setOpt_getElem?_congr

/-- info: 'Desc.FrameSchedule.setOpt_comm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.setOpt_comm

/-- info: 'Desc.FrameSchedule.Delta' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Delta

/-- info: 'Desc.FrameSchedule.Delta.Realizes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Delta.Realizes

/-- info: 'Desc.FrameSchedule.Delta.realizes_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Delta.realizes_none

/-- info: 'Desc.FrameSchedule.Delta.Realizes.wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Delta.Realizes.wf

/-- info: 'Desc.FrameSchedule.Agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Agree

/-- info: 'Desc.FrameSchedule.Delta.Realizes.agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Delta.Realizes.agree

/-- info: 'Desc.FrameSchedule.view_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.view_congr

/-- info: 'Desc.FrameSchedule.Local' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Local

/-- info: 'Desc.FrameSchedule.local_pure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.local_pure

/-- info: 'Desc.FrameSchedule.Local.post' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Local.post

/-- info: 'Desc.FrameSchedule.Local.comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Local.comm

/-- info: 'Desc.FrameSchedule.Agree.key_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Agree.key_lt

/-- info: 'Desc.FrameSchedule.advance_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.advance_local

/-- info: 'Desc.FrameSchedule.close_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.close_exhausted

/-- info: 'Desc.FrameSchedule.close_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.close_local

/-- info: 'Desc.FrameSchedule.run_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.run_accepted

/-- info: 'Desc.FrameSchedule.run_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.run_local

/-- info: 'Desc.FrameSchedule.run_renewed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.run_renewed

/-- info: 'Desc.FrameSchedule.advance_renewed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.advance_renewed

/-- info: 'Desc.FrameSchedule.suspend_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.suspend_local

/-- info: 'Desc.FrameSchedule.force_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.force_local

/-- info: 'Desc.FrameSchedule.discard_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.discard_local

/-- info: 'Desc.FrameSchedule.Command' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Command

/-- info: 'Desc.FrameSchedule.Holding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Holding

/-- info: 'Desc.FrameSchedule.Holding.key' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Holding.key

/-- info: 'Desc.FrameSchedule.Reply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Reply

/-- info: 'Desc.FrameSchedule.Holding.ofRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Holding.ofRun

/-- info: 'Desc.FrameSchedule.Holding.ofAdvance' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Holding.ofAdvance

/-- info: 'Desc.FrameSchedule.Holding.ofSuspend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Holding.ofSuspend

/-- info: 'Desc.FrameSchedule.Holding.ofForce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Holding.ofForce

/-- info: 'Desc.FrameSchedule.Holding.ofDiscard' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Holding.ofDiscard

/-- info: 'Desc.FrameSchedule.force_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.force_saved

/-- info: 'Desc.FrameSchedule.discard_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.discard_saved

/-- info: 'Desc.FrameSchedule.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.step

/-- info: 'Desc.FrameSchedule.step_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.step_local

/-- info: 'Desc.FrameSchedule.post_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.post_ok

/-- info: 'Desc.FrameSchedule.suspend_renewed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.suspend_renewed

/-- info: 'Desc.FrameSchedule.step_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.step_key

/-- info: 'Desc.FrameSchedule.appended' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.appended

/-- info: 'Desc.FrameSchedule.appended_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.appended_eq

/-- info: 'Desc.FrameSchedule.Schedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Schedule

/-- info: 'Desc.FrameSchedule.exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec

/-- info: 'Desc.FrameSchedule.exec_cons_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_cons_ok

/-- info: 'Desc.FrameSchedule.exec_cons_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_cons_of

/-- info: 'Desc.FrameSchedule.trace_eq_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.trace_eq_flatten

/-- info: 'Desc.FrameSchedule.exec_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_keys

/-- info: 'Desc.FrameSchedule.Similar' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Similar

/-- info: 'Desc.FrameSchedule.Similar.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Similar.refl

/-- info: 'Desc.FrameSchedule.Similar.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Similar.trans

/-- info: 'Desc.FrameSchedule.Similar.wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Similar.wf

/-- info: 'Desc.FrameSchedule.Local.similar' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.Local.similar

/-- info: 'Desc.FrameSchedule.exec_similar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_similar

/-- info: 'Desc.FrameSchedule.exec_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_swap

/-- info: 'Desc.FrameSchedule.exec_append_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_append_ok

/-- info: 'Desc.FrameSchedule.exec_append_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_append_of

/-- info: 'Desc.FrameSchedule.exec_swap_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_swap_at

/-- info: 'Desc.FrameSchedule.exec_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.exec_equiv

/-- info: 'Desc.FrameSchedule.step_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.step_comm

/-- info: 'Desc.FrameSchedule.keys_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.keys_injective

/-- info: 'Desc.FrameSchedule.c0' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.c0

/-- info: 'Desc.FrameSchedule.c1' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.FrameSchedule.c1

/-- info: 'Desc.FrameSchedule.equiv_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.equiv_pin

/-- info: 'Desc.FrameSchedule.pairTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.pairTokens

/-- info: 'Desc.FrameSchedule.pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.pair_injective

/-- info: 'Desc.FrameSchedule.noEnv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.noEnv

/-- info: 'Desc.FrameSchedule.onceSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.onceSchedule

/-- info: 'Desc.FrameSchedule.swappedSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.swappedSchedule

/-- info: 'Desc.FrameSchedule.suspendedWrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.suspendedWrite

/-- info: 'Desc.FrameSchedule.once_schedule_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.once_schedule_runs

/-- info: 'Desc.FrameSchedule.once_schedule_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.once_schedule_pin

/-- info: 'Desc.FrameSchedule.pair_keys_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.FrameSchedule.pair_keys_pin
