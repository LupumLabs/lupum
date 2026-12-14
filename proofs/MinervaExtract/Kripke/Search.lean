/- Generated operations preserve the invariants stated in their postconditions.

   Incomplete outcomes carry no certification obligation. Loop measures use
   remaining work, unread slots, or descending parent indices. A settled row
   without a step is accepted by the final designation or returns a stuck trace. -/
import Kripke.Semantics

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open MinervaOrder.Spine

namespace Kripke

variable {M I F S A E V R : Type}

/-! ## Vector facts -/

theorem vec_index {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact hr

theorem vec_index_eq {α : Type} {v v' : alloc.vec.Vec α} (h : v = v') (i : Std.Usize)
    (hi : i.val < v'.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v'.val[i.val] := by
  subst h
  exact vec_index v i hi

theorem vec_push {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  spec_imp_exists (alloc.vec.Vec.push_spec v x h)

theorem vec_reverse {α : Type} (v : alloc.vec.Vec α) :
    ((alloc.vec.Vec.deref_mut v).2
      (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut v).1)).val = v.val.reverse := by
  simp [alloc.vec.Vec.deref_mut, core.slice.Slice.reverse]

/-- `swap_remove` returns the removed element, and every earlier slot is unchanged. -/
theorem swap_remove_spec {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    ∃ v', alloc.vec.Vec.swap_remove Global v i = ok (v.val[i.val], v') ∧
      v'.val.length = v.val.length - 1 ∧
      ∀ k (hk : k < i.val), ∃ hk' : k < v'.val.length, v'.val[k] = v.val[k] := by
  unfold alloc.vec.Vec.swap_remove
  rw [dif_pos h]
  refine ⟨_, rfl, by simp, ?_⟩
  intro k hk
  have hlen : k < ((v.val.set i.val (v.val.getLast (by
      intro empty
      simp [empty] at h))).dropLast).length := by
    simp; omega
  refine ⟨hlen, ?_⟩
  simp [List.getElem_dropLast, Nat.ne_of_gt hk]

/-! ## Frames -/

structure Bounds (search : kripke.search.Search S A) : Prop where
  states : search.statistics.states.val = search.nodes.val.length
  states_le : search.statistics.states.val ≤ search.limits.states.val
  edges_le : search.statistics.edges.val ≤ search.limits.edges.val
  work_le : search.statistics.work.val ≤ search.limits.work.val
  links_le : search.statistics.trace_links.val ≤ search.limits.trace_links.val

/-- What every search operation preserves: the limits, the stored prefix, the
monotone counters, and the row counters it does not own. -/
structure Frame (before after : kripke.search.Search S A) : Prop where
  limits : after.limits = before.limits
  nodes : before.nodes.val <+: after.nodes.val
  work : before.statistics.work.val ≤ after.statistics.work.val
  edges : before.statistics.edges.val ≤ after.statistics.edges.val
  expanded : after.statistics.expanded = before.statistics.expanded
  terminals : after.statistics.terminals = before.statistics.terminals

theorem Frame.refl (self : kripke.search.Search S A) : Frame self self :=
  ⟨rfl, List.prefix_rfl, le_rfl, le_rfl, rfl, rfl⟩

theorem Frame.trans {a b c : kripke.search.Search S A} (h₁ : Frame a b) (h₂ : Frame b c) :
    Frame a c :=
  ⟨h₂.limits.trans h₁.limits, h₁.nodes.trans h₂.nodes, le_trans h₁.work h₂.work,
    le_trans h₁.edges h₂.edges, h₂.expanded.trans h₁.expanded, h₂.terminals.trans h₁.terminals⟩

/-- The search record is unchanged except for the charged work. -/
structure Same (before after : kripke.search.Search S A) : Prop where
  nodes : after.nodes = before.nodes
  limits : after.limits = before.limits
  states : after.statistics.states = before.statistics.states
  edges : after.statistics.edges = before.statistics.edges
  trace_links : after.statistics.trace_links = before.statistics.trace_links
  expanded : after.statistics.expanded = before.statistics.expanded
  terminals : after.statistics.terminals = before.statistics.terminals
  work_lo : before.statistics.work.val ≤ after.statistics.work.val
  work_hi : after.statistics.work.val ≤ before.limits.work.val

theorem Same.refl {self : kripke.search.Search S A}
    (h : self.statistics.work.val ≤ self.limits.work.val) : Same self self :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, h⟩

theorem Same.trans {a b c : kripke.search.Search S A} (h₁ : Same a b) (h₂ : Same b c) :
    Same a c :=
  ⟨h₂.nodes.trans h₁.nodes, h₂.limits.trans h₁.limits, h₂.states.trans h₁.states,
    h₂.edges.trans h₁.edges, h₂.trace_links.trans h₁.trace_links,
    h₂.expanded.trans h₁.expanded, h₂.terminals.trans h₁.terminals,
    le_trans h₁.work_lo h₂.work_lo, h₁.limits ▸ h₂.work_hi⟩

theorem Same.frame {a b : kripke.search.Search S A} (h : Same a b) : Frame a b :=
  ⟨h.limits, h.nodes ▸ List.prefix_rfl, h.work_lo, h.edges ▸ le_rfl, h.expanded, h.terminals⟩

theorem Same.bounds {a b : kripke.search.Search S A} (h : Same a b) (hb : Bounds a) : Bounds b :=
  ⟨by rw [h.states, h.nodes]; exact hb.states, by rw [h.states, h.limits]; exact hb.states_le,
    by rw [h.edges, h.limits]; exact hb.edges_le, by rw [h.limits]; exact h.work_hi,
    by rw [h.trace_links, h.limits]; exact hb.links_le⟩

/-! ## Table steps -/

theorem last_of_append {α : Type} (l : List α) (x : α) :
    (l ++ [x])[l.length]'(by simp) = x := by
  simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]

theorem Stored.last (nodes : List (kripke.search.Node S A)) (t : S) (parent : Option (Std.Usize × A)) :
    Stored (nodes ++ [⟨t, parent⟩]) t :=
  ⟨nodes.length, by simp, by rw [last_of_append]⟩

theorem Frame.getElem {a b : kripke.search.Search S A} (h : Frame a b) {k : ℕ}
    (hk : k < a.nodes.val.length) :
    ∃ hk' : k < b.nodes.val.length, b.nodes.val[k] = a.nodes.val[k] :=
  ⟨lt_of_lt_of_le hk h.nodes.length_le, (h.nodes.getElem hk).symm⟩

theorem Frame.bumpEdges (s : kripke.search.Search S A) (i : Std.Usize)
    (h : s.statistics.edges.val ≤ i.val) :
    Frame s { s with statistics := { s.statistics with edges := i } } :=
  ⟨rfl, List.prefix_rfl, le_rfl, h, rfl, rfl⟩

theorem Bounds.bumpEdges {s : kripke.search.Search S A} (hb : Bounds s) (i : Std.Usize)
    (h : i.val ≤ s.limits.edges.val) :
    Bounds { s with statistics := { s.statistics with edges := i } } :=
  ⟨hb.states, hb.states_le, h, hb.work_le, hb.links_le⟩

theorem Bounds.bumpRows {s : kripke.search.Search S A} (hb : Bounds s) (i1 i2 : Std.Usize) :
    Bounds { s with statistics := { s.statistics with expanded := i1, terminals := i2 } } :=
  ⟨hb.states, hb.states_le, hb.edges_le, hb.work_le, hb.links_le⟩

section Tables

variable (MI : kripke.Model M S A E) (II : kripke.Invariant I S V) (model : M) (invariant : I)

theorem AllHold.push {nodes : List (kripke.search.Node S A)} (h : AllHold II invariant nodes)
    {t : S} (ht : Holds II invariant t) (parent : Option (Std.Usize × A)) :
    AllHold II invariant (nodes ++ [⟨t, parent⟩]) := by
  intro k hk
  rcases Nat.lt_or_ge k nodes.length with hlt | hge
  · simpa [List.getElem_append_left hlt] using h k hlt
  · have hk' : k = nodes.length := by simp at hk; omega
    subst hk'
    simpa [last_of_append] using ht

theorem AllHold.mono {nodes nodes' : List (kripke.search.Node S A)} (h : nodes = nodes')
    (hh : AllHold II invariant nodes) : AllHold II invariant nodes' := h ▸ hh

theorem RowStored.step {nodes : List (kripke.search.Node S A)} {s : S} {i : Std.Usize}
    (hr : RowStored MI model nodes s i) {x : kripke.Successor S A} (hx : Slot MI model s i x)
    (hne : x ≠ .End) (htarget : ∀ a t, x = .Step a t → Stored nodes t) {i' : Std.Usize}
    (hi : i'.val = i.val + 1) : RowStored MI model nodes s i' := by
  constructor
  · intro j hj
    rcases Nat.lt_or_ge j.val i.val with hlt | hge
    · exact hr.1 j hlt
    · have : j = i := UScalar.eq_of_val_eq (by omega)
      subst this
      exact ⟨x, hx, hne⟩
  · intro j hj a t hs
    rcases Nat.lt_or_ge j.val i.val with hlt | hge
    · exact hr.2 j hlt a t hs
    · have : j = i := UScalar.eq_of_val_eq (by omega)
      subst this
      exact htarget a t (Slot.unique MI model hx hs)

theorem RootsStored.step {nodes : List (kripke.search.Node S A)} {n : Std.Usize}
    (hr : RootsStored MI model nodes n) {t : S} (ht : MI.initial model n = ok (.Ok (some t)))
    (hs : Stored nodes t) {n' : Std.Usize} (hn : n'.val = n.val + 1) :
    RootsStored MI model nodes n' := by
  intro j hj
  rcases Nat.lt_or_ge j.val n.val with hlt | hge
  · exact hr j hlt
  · have : j = n := UScalar.eq_of_val_eq (by omega)
    subst this
    exact ⟨t, ht, hs⟩

theorem RootsStored.root {nodes : List (kripke.search.Node S A)} {n : Std.Usize}
    (hr : RootsStored MI model nodes n) {t : S} (ht : MI.initial model n = ok (.Ok (some t))) :
    Root MI model t :=
  ⟨n, ht, fun j hj => (hr j hj).imp fun _ h => h.1⟩

/-- Some slot below `i` in the row of `s` is a step. -/
def SteppedBelow (s : S) (i : Std.Usize) : Prop :=
  ∃ j : Std.Usize, j.val < i.val ∧ ∃ a t, Slot MI model s j (.Step a t)

theorem SteppedBelow.zero (s : S) : ¬SteppedBelow MI model s 0#usize := by
  rintro ⟨j, hj, _⟩
  simp at hj

/-- A disabled slot adds no step. -/
theorem SteppedBelow.disabled {s : S} {i i' : Std.Usize} (hx : Slot MI model s i .Disabled)
    (hi : i'.val = i.val + 1) : SteppedBelow MI model s i' ↔ SteppedBelow MI model s i := by
  constructor
  · rintro ⟨j, hj, a, t, hs⟩
    rcases Nat.lt_or_ge j.val i.val with hlt | hge
    · exact ⟨j, hlt, a, t, hs⟩
    · have : j = i := UScalar.eq_of_val_eq (by omega)
      subst this
      cases Slot.unique MI model hx hs
  · rintro ⟨j, hj, a, t, hs⟩
    exact ⟨j, by omega, a, t, hs⟩

theorem SteppedBelow.step {s : S} {i i' : Std.Usize} {a : A} {t : S}
    (hx : Slot MI model s i (.Step a t)) (hi : i'.val = i.val + 1) :
    SteppedBelow MI model s i' :=
  ⟨i, by omega, a, t, hx⟩

/-- Below an open prefix, a step slot is an enumerated step. -/
theorem SteppedBelow.enumerated {s : S} {i : Std.Usize} (h : SteppedBelow MI model s i)
    (ho : Open MI model s i) : ∃ a t, (enumerated MI model).step s a t := by
  obtain ⟨j, hj, a, t, hs⟩ := h
  exact ⟨a, t, j, hs, fun k hk => ho k (lt_trans hk hj)⟩

/-- An open prefix without a step, closed by the end marker, is an exhausted row. -/
theorem exhausted_of_not_steppedBelow {s : S} {i : Std.Usize} (h : ¬SteppedBelow MI model s i)
    (ho : Open MI model s i) (he : Slot MI model s i .End) : Exhausted MI model s := by
  refine ⟨i, he, fun j hj => ?_⟩
  obtain ⟨x, hx, hne⟩ := ho j hj
  cases x with
  | Step a t => exact absurd ⟨j, hj, a, t, hx⟩ h
  | Disabled => exact hx
  | End => exact absurd rfl hne

end Tables

section Operations

variable (MI : kripke.Model M S A E) (II : kripke.Invariant I S V) (model : M) (invariant : I)
variable (FI : kripke.Final F S R) (terminal : F)

/-! ## One work unit -/

/-- Cancellation first, then the budget, then the charge. -/
theorem work (T : Total MI II model invariant) (self : kripke.search.Search S A)
    (hb : self.statistics.work.val ≤ self.limits.work.val) :
    ∃ p, kripke.search.Search.work E MI.corecmpEqInst II self invariant = ok p ∧
      match p with
      | (.Ok _, self') => Same self self' ∧
          self'.statistics.work.val = self.statistics.work.val + 1
      | (.Err _, self') => self' = self := by
  obtain ⟨b, hb'⟩ := T.cancelled
  unfold kripke.search.Search.work
  rw [hb']
  simp only [bind_tc_ok]
  cases b with
  | true => exact ⟨_, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    by_cases heq : self.statistics.work = self.limits.work
    · rw [if_pos heq]
      exact ⟨_, rfl, rfl⟩
    · rw [if_neg heq]
      have hlt : self.statistics.work.val < self.limits.work.val := by
        rcases Nat.lt_or_eq_of_le hb with h | h
        · exact h
        · exact absurd (UScalar.eq_of_val_eq h) heq
      obtain ⟨w, hw, hv⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := self.statistics.work) (y := 1#usize) (by scalar_tac))
      rw [hw]
      simp only [bind_tc_ok]
      have hv' : w.val = self.statistics.work.val + 1 := by simpa using hv
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hv'], by simp [hv']; omega⟩,
        by simp [hv']⟩

/-! ## Retention -/

/-- The parent link a caller supplies is an earlier node with a real step, or no
link at all for a root. -/
def LinkFor (nodes : List (kripke.search.Node S A)) (state : S)
    (parent : Option (Std.Usize × A)) : Prop :=
  match parent with
  | none => Root MI model state
  | some (p, a) => ∃ hp : p.val < nodes.length, (enumerated MI model).step nodes[p.val].state a state

theorem Links.push {nodes : List (kripke.search.Node S A)} (hl : Links MI model nodes)
    {state : S} {parent : Option (Std.Usize × A)} (hf : LinkFor MI model nodes state parent) :
    Links MI model (nodes ++ [⟨state, parent⟩]) := by
  constructor
  · intro k hk hp
    rcases Nat.lt_or_ge k nodes.length with hlt | hge
    · have := hl.root k hlt (by simpa [List.getElem_append_left hlt] using hp)
      simpa [List.getElem_append_left hlt] using this
    · have hk' : k = nodes.length := by simp at hk; omega
      subst hk'
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hp ⊢
      simpa [LinkFor, hp] using hf
  · intro k hk p a hp
    rcases Nat.lt_or_ge k nodes.length with hlt | hge
    · obtain ⟨hpk, hs⟩ := hl.step k hlt p a (by simpa [List.getElem_append_left hlt] using hp)
      exact ⟨hpk, by simpa [List.getElem_append_left hlt,
        List.getElem_append_left (lt_trans hpk hlt)] using hs⟩
    · have hk' : k = nodes.length := by simp at hk; omega
      subst hk'
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hp ⊢
      simp only [LinkFor, hp] at hf
      obtain ⟨hpk, hs⟩ := hf
      exact ⟨hpk, by simpa [List.getElem_append_left hpk] using hs⟩

/-- The dedup scan, then retention. `Ok none` means an equal state is stored,
`Ok (some k)` means the state was appended at `k`. -/
theorem retain (T : Total MI II model invariant) (sound : EqSound MI)
    (self : kripke.search.Search S A) (hb : Bounds self) (state : S)
    (parent : Option (Std.Usize × A)) :
    ∃ p, kripke.search.Search.retain E MI.corecmpEqInst II self invariant state parent = ok p ∧
      match p with
      | (.Ok none, self') => Same self self' ∧ Stored self.nodes.val state
      | (.Ok (some k), self') => Frame self self' ∧ Bounds self' ∧
          k.val = self.nodes.val.length ∧
          self'.nodes.val = self.nodes.val ++ [⟨state, parent⟩]
      | (.Err _, _) => True := by
  unfold kripke.search.Search.retain kripke.search.Search.retain_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := fun q => Same self q.1)
    (measure := fun q => self.nodes.val.length - q.2.val)
  · rintro ⟨self1, index⟩ hsame
    dsimp only at hsame ⊢
    rw [kripke.search.Search.retain_loop.body]
    by_cases hlt : index.val < self.nodes.val.length
    · have hn : index < alloc.vec.Vec.len self1.nodes := by simpa [hsame.nodes] using hlt
      simp only [hn, if_pos]
      obtain ⟨⟨r, self2⟩, hr, hp⟩ :=
        work MI II model invariant T self1 (hsame.limits ▸ hsame.work_hi)
      rw [hr]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases r with
      | Err stop =>
        simp only [spec_ok]
      | Ok u =>
        obtain ⟨hsame2, hw2⟩ := hp
        have hsame' : Same self self2 := hsame.trans hsame2
        have hn2 : self2.nodes = self.nodes := hsame'.nodes
        rw [hn2, vec_index _ index hlt]
        simp only [bind_tc_ok]
        obtain ⟨b, hb'⟩ := T.eq self.nodes.val[index.val].state state
        rw [hb']
        simp only [bind_tc_ok]
        cases b with
        | true =>
          simp only [ite_true, spec_ok]
          exact ⟨hsame', index.val, hlt, sound _ _ hb'⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          obtain ⟨next, hnext, hv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := index) (y := 1#usize)
              (by have := self.nodes.len_ineq; scalar_tac))
          rw [hnext]
          simp only [bind_tc_ok, spec_ok]
          have hv' : next.val = index.val + 1 := by simpa using hv
          exact ⟨hsame', by omega⟩
    · have hn : ¬index < alloc.vec.Vec.len self1.nodes := by simpa [hsame.nodes] using hlt
      simp only [hn, if_false]
      rw [hsame.states, hsame.limits]
      by_cases hs : self.statistics.states = self.limits.states
      · rw [if_pos hs]
        simp only [spec_ok]
      · rw [if_neg hs]
        have hslt : self.statistics.states.val < self.limits.states.val := by
          rcases Nat.lt_or_eq_of_le hb.states_le with h | h
          · exact h
          · exact absurd (UScalar.eq_of_val_eq h) hs
        obtain ⟨v1, hv1, hv1val⟩ := vec_push self.nodes ⟨state, parent⟩
          (by have := hb.states; have := self.limits.states.hBounds; scalar_tac)
        obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := self.statistics.states) (y := 1#usize) (by scalar_tac))
        have hi1' : i1.val = self.statistics.states.val + 1 := by simpa using hi1v
        have hlen1 : v1.val.length = self.nodes.val.length + 1 := by simp [hv1val]
        cases parent with
        | none =>
          simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
            ite_false, alloc.vec.Vec.try_reserve, bind_tc_ok, uncurry_apply_pair]
          rw [hsame.nodes, hi1, hv1]
          simp only [bind_tc_ok, spec_ok]
          refine ⟨⟨by simp, ?_, ?_, ?_, ?_, ?_⟩,
            ⟨?_, ?_, ?_, ?_, ?_⟩, by simp, hv1val⟩
          · simp only [hv1val]; exact List.prefix_append _ _
          · simp only [hsame.work_lo]
          · simp only [hsame.edges, le_rfl]
          · simp only [hsame.expanded]
          · simp only [hsame.terminals]
          · simp only [hlen1, hi1', hb.states]
          · simp only [hi1']; omega
          · simp only [hsame.edges]; exact hb.edges_le
          · exact hsame.limits ▸ hsame.work_hi
          · simp only [hsame.trace_links]; exact hb.links_le
        | some pa =>
          simp only [core.option.Option.is_some, Option.isSome_some, ite_true]
          rw [hsame.trace_links]
          by_cases hl : self.statistics.trace_links = self.limits.trace_links
          · rw [if_pos hl]
            simp only [spec_ok]
          · rw [if_neg hl]
            have hllt : self.statistics.trace_links.val < self.limits.trace_links.val := by
              rcases Nat.lt_or_eq_of_le hb.links_le with h | h
              · exact h
              · exact absurd (UScalar.eq_of_val_eq h) hl
            obtain ⟨i2, hi2, hi2v⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := self.statistics.trace_links) (y := 1#usize)
                (by scalar_tac))
            have hi2' : i2.val = self.statistics.trace_links.val + 1 := by simpa using hi2v
            simp only [alloc.vec.Vec.try_reserve, bind_tc_ok, uncurry_apply_pair]
            rw [hsame.nodes, hi1, hi2, hv1]
            simp only [bind_tc_ok, spec_ok]
            refine ⟨⟨by simp, ?_, ?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_, ?_, ?_⟩, by simp, hv1val⟩
            · simp only [hv1val]; exact List.prefix_append _ _
            · simp only [hsame.work_lo]
            · simp only [hsame.edges, le_rfl]
            · simp only [hsame.expanded]
            · simp only [hsame.terminals]
            · simp only [hlen1, hi1', hb.states]
            · simp only [hi1']; omega
            · simp only [hsame.edges]; exact hb.edges_le
            · exact hsame.limits ▸ hsame.work_hi
            · simp only [hi2']; omega
  · exact Same.refl hb.work_le

/-! ## Traces -/

/-- The parent walk from `end1` answers, and changes nothing but the work. -/
theorem measure (T : Total MI II model invariant) (self : kripke.search.Search S A)
    (hb : self.statistics.work.val ≤ self.limits.work.val)
    (hl : Links MI model self.nodes.val) (end1 : Std.Usize)
    (hend : end1.val < self.nodes.val.length) :
    ∃ p, kripke.search.Search.measure E MI.corecmpEqInst II self invariant end1 = ok p ∧
      match p with
      | (.Ok _, self') => Same self self'
      | (.Err _, _) => True := by
  unfold kripke.search.Search.measure kripke.search.Search.measure_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => Same self q.1 ∧ q.2.1.val < self.nodes.val.length ∧
      q.2.2.val + q.2.1.val ≤ end1.val)
    (measure := fun q => q.2.1.val)
  · rintro ⟨self1, cursor, length⟩ ⟨hsame, hcur, hlen⟩
    dsimp only at hsame hcur hlen ⊢
    rw [kripke.search.Search.measure_loop.body]
    obtain ⟨⟨r, self2⟩, hr, hp⟩ :=
      work MI II model invariant T self1 (hsame.limits ▸ hsame.work_hi)
    rw [hr]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases r with
    | Err stop => simp only [spec_ok]
    | Ok u =>
      obtain ⟨hsame2, _⟩ := hp
      have hsame' : Same self self2 := hsame.trans hsame2
      rw [hsame'.nodes, vec_index _ cursor hcur]
      simp only [bind_tc_ok]
      cases hpar : self.nodes.val[cursor.val].parent with
      | none =>
        simp only [spec_ok]
        exact hsame'
      | some pa =>
        obtain ⟨p, a⟩ := pa
        obtain ⟨hpk, _⟩ := hl.step cursor.val hcur p a hpar
        obtain ⟨length1, hl1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := length) (y := 1#usize)
            (by have := self.nodes.len_ineq; scalar_tac))
        have hv' : length1.val = length.val + 1 := by simpa using hv
        rw [hl1]
        simp only [bind_tc_ok]
        exact ⟨⟨hsame', by show p.val < _; omega, by show length1.val + p.val ≤ _; omega⟩,
          by show p.val < cursor.val; exact hpk⟩
  · exact ⟨Same.refl hb, hend, by simp⟩

structure TraceOf (nodes : List (kripke.search.Node S A)) (end1 : ℕ)
    (hend : end1 < nodes.length) (trace : kripke.Trace S A) : Prop where
  root : Root MI model trace.initial
  follows : Follows (enumerated MI model) trace.initial trace.steps.val
  last : lastState trace.initial trace.steps.val = nodes[end1].state

/-- Moving the parent chain out: descending removals leave every ancestor in place. -/
theorem extract (T : Total MI II model invariant) (self : kripke.search.Search S A)
    (hb : self.statistics.work.val ≤ self.limits.work.val)
    (hl : Links MI model self.nodes.val) (end1 : Std.Usize)
    (hend : end1.val < self.nodes.val.length) (length : Std.Usize) :
    ∃ p, kripke.search.Search.extract E MI.corecmpEqInst II self invariant end1 length = ok p ∧
      match p with
      | (.Ok trace, _) => TraceOf MI model self.nodes.val end1.val hend trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.extract
  simp only [alloc.vec.Vec.try_reserve_exact, bind_tc_ok, uncurry_apply_pair]
  unfold kripke.search.Search.extract_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.limits = self.limits ∧
      q.1.statistics.work.val ≤ self.limits.work.val ∧
      q.2.2.val < q.1.nodes.val.length ∧ q.1.nodes.val.length ≤ self.nodes.val.length ∧
      (∀ k (hk : k ≤ q.2.2.val) (hk1 : k < q.1.nodes.val.length) (hk2 : k < self.nodes.val.length),
        q.1.nodes.val[k] = self.nodes.val[k]) ∧
      q.2.1.val.length + q.2.2.val ≤ end1.val ∧
      ∃ hc : q.2.2.val < self.nodes.val.length,
        Follows (enumerated MI model) self.nodes.val[q.2.2.val].state q.2.1.val.reverse ∧
        lastState self.nodes.val[q.2.2.val].state q.2.1.val.reverse = self.nodes.val[end1.val].state)
    (measure := fun q => q.2.2.val)
  · rintro ⟨self1, steps, cursor⟩ ⟨hlim, hwork, hcur, hlen, hkeep, hsteps, hc, hfollow, hlast⟩
    dsimp only at hlim hwork hcur hlen hkeep hsteps hc hfollow hlast ⊢
    rw [kripke.search.Search.extract_loop.body]
    obtain ⟨⟨r, self2⟩, hr, hp⟩ := work MI II model invariant T self1 (hlim ▸ hwork)
    rw [hr]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases r with
    | Err stop => simp only [spec_ok]
    | Ok u =>
      obtain ⟨hsame2, _⟩ := hp
      rw [hsame2.nodes]
      obtain ⟨v', hsr, hlen', hkeep'⟩ := swap_remove_spec self1.nodes cursor hcur
      rw [hsr]
      simp only [bind_tc_ok, uncurry_apply_pair]
      have hn : self1.nodes.val[cursor.val] = self.nodes.val[cursor.val] :=
        hkeep cursor.val le_rfl hcur hc
      rw [hn]
      cases hpar : self.nodes.val[cursor.val].parent with
      | none =>
        simp only [lift, bind_tc_ok]
        refine ⟨hl.root cursor.val hc hpar, ?_, ?_⟩
        · simpa [core.slice.Slice.reverse] using hfollow
        · simpa [core.slice.Slice.reverse] using hlast
      | some pa =>
        obtain ⟨p, a⟩ := pa
        obtain ⟨hpk, hstep⟩ := hl.step cursor.val hc p a hpar
        simp only [uncurry_apply_pair]
        obtain ⟨steps1, hpush, hpushval⟩ := vec_push steps ⟨a, self.nodes.val[cursor.val].state⟩
          (by have := self.nodes.len_ineq; scalar_tac)
        rw [hpush]
        simp only [bind_tc_ok, spec_ok]
        refine ⟨⟨by rw [hsame2.limits]; exact hlim,
          by have := hsame2.work_hi; rw [hlim] at this; exact this,
          by omega, by omega, ?_, by simp [hpushval]; omega, lt_trans hpk hc, ?_, ?_⟩, hpk⟩
        · intro k hk hk1 hk2
          obtain ⟨hk1', hkv⟩ := hkeep' k (lt_of_le_of_lt hk hpk)
          rw [hkv]
          exact hkeep k (le_of_lt (lt_of_le_of_lt hk hpk)) (by omega) hk2
        · simp only [hpushval, List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact ⟨hstep, hfollow⟩
        · simp only [hpushval, List.reverse_append, List.reverse_singleton, List.singleton_append]
          exact hlast
  · refine ⟨rfl, hb, hend, le_rfl, fun _ _ _ _ => rfl, by simp, hend, ?_, ?_⟩
    · simp [Follows]
    · simp [lastState]

theorem trace (T : Total MI II model invariant) (self : kripke.search.Search S A)
    (hb : self.statistics.work.val ≤ self.limits.work.val)
    (hl : Links MI model self.nodes.val) (end1 : Std.Usize)
    (hend : end1.val < self.nodes.val.length) :
    ∃ p, kripke.search.Search.trace E MI.corecmpEqInst II self invariant end1 = ok p ∧
      match p with
      | (.Ok trace, _) => TraceOf MI model self.nodes.val end1.val hend trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.trace
  obtain ⟨⟨r, self1⟩, hr, hp⟩ := measure MI II model invariant T self hb hl end1 hend
  rw [hr]
  simp only [bind_tc_ok, uncurry_apply_pair]
  cases r with
  | Err stop => exact ⟨_, rfl, trivial⟩
  | Ok length =>
    have hsame : Same self self1 := hp
    have hl1 : Links MI model self1.nodes.val := by rw [hsame.nodes]; exact hl
    have hend1 : end1.val < self1.nodes.val.length := by rw [hsame.nodes]; exact hend
    obtain ⟨⟨r2, self2⟩, hr2, hp2⟩ := extract MI II model invariant T self1
      (hsame.limits ▸ hsame.work_hi) hl1 end1 hend1 length
    refine ⟨_, hr2, ?_⟩
    cases r2 with
    | Err stop => trivial
    | Ok trace =>
      obtain ⟨hroot, hfollow, hlast⟩ := hp2
      refine ⟨hroot, hfollow, ?_⟩
      rw [hlast]
      simp only [hsame.nodes]

/-- The invariant at a stored node: acceptance leaves the table alone, a refusal
comes with a certified trace. -/
theorem examine (T : Total MI II model invariant) (self : kripke.search.Search S A)
    (hb : self.statistics.work.val ≤ self.limits.work.val)
    (hl : Links MI model self.nodes.val) (index : Std.Usize)
    (hidx : index.val < self.nodes.val.length) :
    ∃ p, kripke.search.Search.examine E MI.corecmpEqInst II self invariant index = ok p ∧
      match p with
      | (.Ok none, self') => Same self self' ∧ Holds II invariant self.nodes.val[index.val].state
      | (.Ok (some (v, trace)), _) => TraceSound MI II model invariant v trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.examine
  obtain ⟨⟨r, self1⟩, hr, hp⟩ := work MI II model invariant T self hb
  rw [hr]
  simp only [bind_tc_ok, uncurry_apply_pair]
  cases r with
  | Err stop => exact ⟨_, rfl, trivial⟩
  | Ok u =>
    obtain ⟨hsame, _⟩ := hp
    rw [hsame.nodes, vec_index _ index hidx]
    simp only [bind_tc_ok]
    obtain ⟨r1, hr1⟩ := T.holds self.nodes.val[index.val].state
    rw [hr1]
    simp only [bind_tc_ok]
    cases r1 with
    | Ok u =>
      cases u
      exact ⟨_, rfl, hsame, hr1⟩
    | Err v =>
      have hl1 : Links MI model self1.nodes.val := by rw [hsame.nodes]; exact hl
      have hidx1 : index.val < self1.nodes.val.length := by rw [hsame.nodes]; exact hidx
      obtain ⟨⟨r2, self2⟩, hr2, hp2⟩ := trace MI II model invariant T self1
        (hsame.limits ▸ hsame.work_hi) hl1 index hidx1
      rw [hr2]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases r2 with
      | Err stop => exact ⟨_, rfl, trivial⟩
      | Ok trace =>
        obtain ⟨hroot, hfollow, hlast⟩ := hp2
        refine ⟨_, rfl, hroot, hfollow, ?_⟩
        rw [hlast]
        simp only [hsame.nodes]
        exact hr1

/-- The designation at a stored node: acceptance leaves the table alone, a
refusal comes with a trace to that node. -/
theorem conclude (T : Total MI II model invariant) (answers : Answers FI terminal)
    (self : kripke.search.Search S A)
    (hb : self.statistics.work.val ≤ self.limits.work.val)
    (hl : Links MI model self.nodes.val) (index : Std.Usize)
    (hidx : index.val < self.nodes.val.length) :
    ∃ p, kripke.search.Search.conclude E MI.corecmpEqInst II FI self invariant terminal index =
        ok p ∧
      match p with
      | (.Ok none, self') => Same self self' ∧ Accepts FI terminal self.nodes.val[index.val].state
      | (.Ok (some (r, trace)), _) => TraceOf MI model self.nodes.val index.val hidx trace ∧
          FI.accepts terminal self.nodes.val[index.val].state = ok (.Err r)
      | (.Err _, _) => True := by
  unfold kripke.search.Search.conclude
  obtain ⟨⟨r, self1⟩, hr, hp⟩ := work MI II model invariant T self hb
  rw [hr]
  simp only [bind_tc_ok, uncurry_apply_pair]
  cases r with
  | Err stop => exact ⟨_, rfl, trivial⟩
  | Ok u =>
    obtain ⟨hsame, _⟩ := hp
    rw [hsame.nodes, vec_index _ index hidx]
    simp only [bind_tc_ok]
    obtain ⟨r1, hr1⟩ := answers self.nodes.val[index.val].state
    rw [hr1]
    simp only [bind_tc_ok]
    cases r1 with
    | Ok u =>
      cases u
      exact ⟨_, rfl, hsame, hr1⟩
    | Err refusal =>
      have hl1 : Links MI model self1.nodes.val := by rw [hsame.nodes]; exact hl
      have hidx1 : index.val < self1.nodes.val.length := by rw [hsame.nodes]; exact hidx
      obtain ⟨⟨r2, self2⟩, hr2, hp2⟩ := trace MI II model invariant T self1
        (hsame.limits ▸ hsame.work_hi) hl1 index hidx1
      rw [hr2]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases r2 with
      | Err stop => exact ⟨_, rfl, trivial⟩
      | Ok trace =>
        obtain ⟨hroot, hfollow, hlast⟩ := hp2
        refine ⟨_, rfl, ⟨hroot, hfollow, ?_⟩, rfl⟩
        rw [hlast]
        simp only [hsame.nodes]

/-! ## Rows -/

/-- A complete row read: the frame, the bounds, the table invariants, charged work,
and every step target of the row stored. -/
structure Expanded (before after : kripke.search.Search S A) (s : S) : Prop where
  frame : Frame before after
  bounds : Bounds after
  links : Links MI model after.nodes.val
  hold : AllHold II invariant after.nodes.val
  work : before.statistics.work.val < after.statistics.work.val
  done : RowDone MI model after.nodes.val s

/-- One retained state's complete row: every slot read, every step's target
stored, every new state checked. A stepped row has an enumerated step; a
terminal row is exhausted. -/
theorem expand (T : Total MI II model invariant) (sound : EqSound MI)
    (self : kripke.search.Search S A) (hb : Bounds self) (hl : Links MI model self.nodes.val)
    (hh : AllHold II invariant self.nodes.val) (source : Std.Usize)
    (hsrc : source.val < self.nodes.val.length) :
    ∃ p, kripke.search.Search.expand MI.corecmpEqInst MI II self model invariant source = ok p ∧
      match p with
      | (.Ok .Stepped, self') =>
          Expanded MI II model invariant self self' self.nodes.val[source.val].state ∧
            ∃ a t, (enumerated MI model).step self.nodes.val[source.val].state a t
      | (.Ok .Terminal, self') =>
          Expanded MI II model invariant self self' self.nodes.val[source.val].state ∧
            Exhausted MI model self.nodes.val[source.val].state
      | (.Ok (.Violation v trace), _) => TraceSound MI II model invariant v trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.expand kripke.search.Search.expand_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => Frame self q.1 ∧ Bounds q.1 ∧ Links MI model q.1.nodes.val ∧
      AllHold II invariant q.1.nodes.val ∧
      RowStored MI model q.1.nodes.val self.nodes.val[source.val].state q.2.1 ∧
      (q.2.2 = true ↔ SteppedBelow MI model self.nodes.val[source.val].state q.2.1))
    (measure := fun q => q.1.limits.work.val - q.1.statistics.work.val)
  · rintro ⟨self1, slot, stepped⟩ ⟨hframe, hb1, hl1, hh1, hrow, hstepped⟩
    dsimp only at hframe hb1 hl1 hh1 hrow hstepped ⊢
    rw [kripke.search.Search.expand_loop.body]
    obtain ⟨⟨r, self2⟩, hr, hp⟩ := work MI II model invariant T self1 hb1.work_le
    rw [hr]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases r with
    | Err stop => simp only [spec_ok]
    | Ok u =>
      obtain ⟨hsame2, hw2⟩ := hp
      obtain ⟨hsrc1, hs0⟩ := hframe.getElem hsrc
      rw [vec_index_eq hsame2.nodes source hsrc1]
      simp only [bind_tc_ok]
      rw [hs0]
      obtain ⟨x, hx⟩ := T.successor self.nodes.val[source.val].state slot
      rw [hx]
      simp only [bind_tc_ok]
      have hframe2 : Frame self self2 := hframe.trans hsame2.frame
      have hb2 : Bounds self2 := hsame2.bounds hb1
      have hl2 : Links MI model self2.nodes.val := by rw [hsame2.nodes]; exact hl1
      have hh2 : AllHold II invariant self2.nodes.val := by rw [hsame2.nodes]; exact hh1
      have hrow2 : RowStored MI model self2.nodes.val self.nodes.val[source.val].state slot := by
        rw [hsame2.nodes]; exact hrow
      have hlim2 : self2.limits.work.val = self1.limits.work.val := by rw [hsame2.limits]
      have hwork2 : self.statistics.work.val < self2.statistics.work.val := by
        have := hframe.work; omega
      have hhi2 := hsame2.work_hi
      cases x with
      | Err e => simp only [spec_ok]
      | Ok succ =>
        cases succ with
        | End =>
          have hexpanded : Expanded MI II model invariant self self2
              self.nodes.val[source.val].state :=
            ⟨hframe2, hb2, hl2, hh2, hwork2, slot, hx, hrow2⟩
          cases stepped with
          | true =>
            rw [if_pos rfl]
            simp only [spec_ok]
            exact ⟨hexpanded, (hstepped.mp rfl).enumerated MI model hrow2.1⟩
          | false =>
            rw [if_neg Bool.false_ne_true]
            simp only [spec_ok]
            exact ⟨hexpanded, exhausted_of_not_steppedBelow MI model
              (fun h => Bool.false_ne_true (hstepped.mpr h)) hrow2.1 hx⟩
        | Disabled =>
          simp only [lift, bind_tc_ok]
          have hca := Usize.checked_add_bv_spec slot 1#usize
          cases hnext : Usize.checked_add slot 1#usize with
          | none => simp only [spec_ok]
          | some next =>
            rw [hnext] at hca
            simp at hca
            obtain ⟨_, hnv, _⟩ := hca
            simp only [spec_ok]
            refine ⟨⟨hframe2, hb2, hl2, hh2, ?_, ?_⟩, ?_⟩
            · exact hrow2.step MI model hx (by simp) (by intro a t h; cases h) hnv
            · exact hstepped.trans (SteppedBelow.disabled MI model hx hnv).symm
            · show self2.limits.work.val - self2.statistics.work.val <
                self1.limits.work.val - self1.statistics.work.val
              omega
        | Step a t =>
          simp only []
          by_cases he : self2.statistics.edges = self2.limits.edges
          · rw [if_pos he]
            simp only [spec_ok]
          · rw [if_neg he]
            have helt : self2.statistics.edges.val < self2.limits.edges.val := by
              rcases Nat.lt_or_eq_of_le hb2.edges_le with h | h
              · exact h
              · exact absurd (UScalar.eq_of_val_eq h) he
            obtain ⟨i, hi, hiv⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := self2.statistics.edges) (y := 1#usize) (by scalar_tac))
            have hi' : i.val = self2.statistics.edges.val + 1 := by simpa using hiv
            rw [hi]
            simp only [bind_tc_ok]
            have hb3 : Bounds { self2 with statistics := { self2.statistics with edges := i } } :=
              hb2.bumpEdges i (by omega)
            have hframe3 : Frame self { self2 with statistics := { self2.statistics with edges := i } } :=
              hframe2.trans (Frame.bumpEdges self2 i (by omega))
            obtain ⟨⟨r2, self4⟩, hr2, hp2⟩ := retain MI II model invariant T sound
              { self2 with statistics := { self2.statistics with edges := i } } hb3 t
              (some (source, a))
            rw [hr2]
            simp only [bind_tc_ok, uncurry_apply_pair]
            have hstep : (enumerated MI model).step self.nodes.val[source.val].state a t :=
              ⟨slot, hx, hrow2.1⟩
            cases r2 with
            | Err stop => simp only [spec_ok]
            | Ok o =>
              cases o with
              | none =>
                obtain ⟨hsame4, hstored⟩ := hp2
                simp only [lift, bind_tc_ok]
                have hca := Usize.checked_add_bv_spec slot 1#usize
                cases hnext : Usize.checked_add slot 1#usize with
                | none => simp only [spec_ok]
                | some next =>
                  rw [hnext] at hca
                  simp at hca
                  obtain ⟨_, hnv, _⟩ := hca
                  simp only [spec_ok]
                  have hn4 : self4.nodes = self2.nodes := hsame4.nodes
                  refine ⟨⟨hframe3.trans hsame4.frame, hsame4.bounds hb3,
                    by rw [hn4]; exact hl2, by rw [hn4]; exact hh2, ?_,
                    iff_of_true (by trivial) (SteppedBelow.step MI model hx hnv)⟩, ?_⟩
                  · rw [hn4]
                    exact hrow2.step MI model hx (by simp)
                      (by intro a' t' h; cases h; exact hstored) hnv
                  · have hl4 : self4.limits.work.val = self2.limits.work.val := by
                      rw [hsame4.limits]
                    have := hsame4.work_lo
                    show self4.limits.work.val - self4.statistics.work.val <
                      self1.limits.work.val - self1.statistics.work.val
                    simp only at this
                    omega
              | some target =>
                obtain ⟨hframe4, hb4, htarget, hnodes4⟩ := hp2
                simp only at hnodes4 htarget
                simp only []
                have hl4 : Links MI model self4.nodes.val := by
                  rw [hnodes4]
                  refine hl2.push MI model ?_
                  obtain ⟨hsrc2, hs2⟩ := hframe2.getElem hsrc
                  exact ⟨hsrc2, by rw [hs2]; exact hstep⟩
                have htgt : target.val < self4.nodes.val.length := by
                  rw [hnodes4]; simp [htarget]
                obtain ⟨⟨r3, self5⟩, hr3, hp3⟩ :=
                  examine MI II model invariant T self4 hb4.work_le hl4 target htgt
                rw [hr3]
                simp only [bind_tc_ok, uncurry_apply_pair]
                cases r3 with
                | Err stop => simp only [spec_ok]
                | Ok o3 =>
                  cases o3 with
                  | none =>
                    obtain ⟨hsame5, hholds⟩ := hp3
                    simp only [lift, bind_tc_ok]
                    have hca := Usize.checked_add_bv_spec slot 1#usize
                    cases hnext : Usize.checked_add slot 1#usize with
                    | none => simp only [spec_ok]
                    | some next =>
                      rw [hnext] at hca
                      simp at hca
                      obtain ⟨_, hnv, _⟩ := hca
                      simp only [spec_ok]
                      have hn5 : self5.nodes = self4.nodes := hsame5.nodes
                      have hholds' : Holds II invariant t := by
                        have e : self4.nodes.val[target.val]'htgt = ⟨t, some (source, a)⟩ := by
                          rw [List.getElem_of_eq hnodes4 htgt,
                            List.getElem_append_right (le_of_eq htarget.symm)]
                          simp [htarget]
                        rw [e] at hholds
                        exact hholds
                      refine ⟨⟨hframe3.trans (hframe4.trans hsame5.frame), hsame5.bounds hb4,
                        by rw [hn5]; exact hl4, ?_, ?_,
                        iff_of_true (by trivial) (SteppedBelow.step MI model hx hnv)⟩, ?_⟩
                      · rw [hn5, hnodes4]
                        exact hh2.push II invariant hholds' _
                      · rw [hn5, hnodes4]
                        refine (hrow2.mono MI model (List.prefix_append _ _)).step MI model hx
                          (by simp) (by intro a' t' h; cases h; exact Stored.last _ _ _) hnv
                      · have hl5 : self5.limits.work.val = self2.limits.work.val := by
                          rw [hsame5.limits, hframe4.limits]
                        have := hsame5.work_lo
                        have := hframe4.work
                        show self5.limits.work.val - self5.statistics.work.val <
                          self1.limits.work.val - self1.statistics.work.val
                        simp only at *
                        omega
                  | some pv =>
                    obtain ⟨v, trace⟩ := pv
                    exact hp3
  · exact ⟨Frame.refl self, hb, hl, hh, ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩,
      ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h (SteppedBelow.zero MI model _)⟩⟩

/-- Every root is read, stored, and checked; the loop stops at the first `None`. -/
theorem roots (T : Total MI II model invariant) (sound : EqSound MI)
    (self : kripke.search.Search S A) (hb : Bounds self) (hl : Links MI model self.nodes.val)
    (hh : AllHold II invariant self.nodes.val) :
    ∃ p, kripke.search.Search.roots MI.corecmpEqInst MI II self model invariant = ok p ∧
      match p with
      | (.Ok none, self') => Frame self self' ∧ Bounds self' ∧ Links MI model self'.nodes.val ∧
          AllHold II invariant self'.nodes.val ∧ ∀ s, Root MI model s → Stored self'.nodes.val s
      | (.Ok (some (v, trace)), _) => TraceSound MI II model invariant v trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.roots kripke.search.Search.roots_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => Frame self q.1 ∧ Bounds q.1 ∧ Links MI model q.1.nodes.val ∧
      AllHold II invariant q.1.nodes.val ∧ RootsStored MI model q.1.nodes.val q.2)
    (measure := fun q => q.1.limits.work.val - q.1.statistics.work.val)
  · rintro ⟨self1, index⟩ ⟨hframe, hb1, hl1, hh1, hroots1⟩
    dsimp only at hframe hb1 hl1 hh1 hroots1 ⊢
    rw [kripke.search.Search.roots_loop.body]
    obtain ⟨⟨r, self2⟩, hr, hp⟩ := work MI II model invariant T self1 hb1.work_le
    rw [hr]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases r with
    | Err stop => simp only [spec_ok]
    | Ok u =>
      obtain ⟨hsame2, hw2⟩ := hp
      have hframe2 : Frame self self2 := hframe.trans hsame2.frame
      have hb2 : Bounds self2 := hsame2.bounds hb1
      have hl2 : Links MI model self2.nodes.val := by rw [hsame2.nodes]; exact hl1
      have hh2 : AllHold II invariant self2.nodes.val := by rw [hsame2.nodes]; exact hh1
      have hroots2 : RootsStored MI model self2.nodes.val index := by
        rw [hsame2.nodes]; exact hroots1
      have hlim2 : self2.limits.work.val = self1.limits.work.val := by rw [hsame2.limits]
      have hhi2 := hsame2.work_hi
      obtain ⟨x, hx⟩ := T.initial index
      rw [hx]
      simp only [bind_tc_ok]
      cases x with
      | Err e => simp only [spec_ok]
      | Ok o =>
        cases o with
        | none =>
          simp only [spec_ok]
          refine ⟨hframe2, hb2, hl2, hh2, ?_⟩
          intro s hs
          obtain ⟨i, hi, hsi⟩ := root_lt_none MI model hs hx
          obtain ⟨t, ht, hst⟩ := hroots2 i hi
          rw [hsi] at ht
          cases Option.some.inj (core.result.Result.Ok.inj (Result.ok.inj ht))
          exact hst
        | some state =>
          simp only []
          obtain ⟨⟨r2, self3⟩, hr2, hp2⟩ :=
            retain MI II model invariant T sound self2 hb2 state none
          rw [hr2]
          simp only [bind_tc_ok, uncurry_apply_pair]
          cases r2 with
          | Err stop => simp only [spec_ok]
          | Ok o2 =>
            cases o2 with
            | none =>
              obtain ⟨hsame3, hstored⟩ := hp2
              simp only [lift, bind_tc_ok]
              have hca := Usize.checked_add_bv_spec index 1#usize
              cases hnext : Usize.checked_add index 1#usize with
              | none => simp only [spec_ok]
              | some next =>
                rw [hnext] at hca
                simp at hca
                obtain ⟨_, hnv, _⟩ := hca
                simp only [spec_ok]
                have hn3 : self3.nodes = self2.nodes := hsame3.nodes
                refine ⟨⟨hframe2.trans hsame3.frame, hsame3.bounds hb2,
                  by rw [hn3]; exact hl2, by rw [hn3]; exact hh2, ?_⟩, ?_⟩
                · rw [hn3]
                  exact hroots2.step MI model hx hstored hnv
                · have hl3 : self3.limits.work.val = self2.limits.work.val := by
                    rw [hsame3.limits]
                  have := hsame3.work_lo
                  show self3.limits.work.val - self3.statistics.work.val <
                    self1.limits.work.val - self1.statistics.work.val
                  omega
            | some root =>
              obtain ⟨hframe3, hb3, hroot, hnodes3⟩ := hp2
              simp only []
              have hl3 : Links MI model self3.nodes.val := by
                rw [hnodes3]
                exact hl2.push MI model (hroots2.root MI model hx)
              have hidx : root.val < self3.nodes.val.length := by
                rw [hnodes3]; simp [hroot]
              obtain ⟨⟨r3, self4⟩, hr3, hp3⟩ :=
                examine MI II model invariant T self3 hb3.work_le hl3 root hidx
              rw [hr3]
              simp only [bind_tc_ok, uncurry_apply_pair]
              cases r3 with
              | Err stop => simp only [spec_ok]
              | Ok o3 =>
                cases o3 with
                | none =>
                  obtain ⟨hsame4, hholds⟩ := hp3
                  simp only [lift, bind_tc_ok]
                  have hca := Usize.checked_add_bv_spec index 1#usize
                  cases hnext : Usize.checked_add index 1#usize with
                  | none => simp only [spec_ok]
                  | some next =>
                    rw [hnext] at hca
                    simp at hca
                    obtain ⟨_, hnv, _⟩ := hca
                    simp only [spec_ok]
                    have hn4 : self4.nodes = self3.nodes := hsame4.nodes
                    have hholds' : Holds II invariant state := by
                      have e : self3.nodes.val[root.val]'hidx = ⟨state, none⟩ := by
                        rw [List.getElem_of_eq hnodes3 hidx,
                          List.getElem_append_right (le_of_eq hroot.symm)]
                        simp [hroot]
                      rw [e] at hholds
                      exact hholds
                    refine ⟨⟨hframe2.trans (hframe3.trans hsame4.frame), hsame4.bounds hb3,
                      by rw [hn4]; exact hl3, ?_, ?_⟩, ?_⟩
                    · rw [hn4, hnodes3]
                      exact hh2.push II invariant hholds' _
                    · rw [hn4, hnodes3]
                      exact (hroots2.mono MI model (List.prefix_append _ _)).step MI model hx
                        (Stored.last _ _ _) hnv
                    · have hl4 : self4.limits.work.val = self2.limits.work.val := by
                        rw [hsame4.limits, hframe3.limits]
                      have := hsame4.work_lo
                      have := hframe3.work
                      show self4.limits.work.val - self4.statistics.work.val <
                        self1.limits.work.val - self1.statistics.work.val
                      omega
                | some pv =>
                  obtain ⟨v, trace⟩ := pv
                  exact hp3
  · exact ⟨Frame.refl self, hb, hl, hh, fun j hj => by simp at hj⟩

/-- A settled row: expanded, counted once, classified as stepped or exhausted, and
accepted when it has no enumerated step. -/
structure Settled (before after : kripke.search.Search S A) (s : S) : Prop where
  nodes : before.nodes.val <+: after.nodes.val
  limits : after.limits = before.limits
  bounds : Bounds after
  links : Links MI model after.nodes.val
  hold : AllHold II invariant after.nodes.val
  work : before.statistics.work.val < after.statistics.work.val
  done : RowDone MI model after.nodes.val s
  expanded : after.statistics.expanded.val = before.statistics.expanded.val + 1
  terminals : (∃ a t, (enumerated MI model).step s a t) ∧
      after.statistics.terminals = before.statistics.terminals ∨
    Exhausted MI model s ∧ after.statistics.terminals.val = before.statistics.terminals.val + 1
  accepted : (enumerated MI model).Terminal s → Accepts FI terminal s

/-- One row expanded and counted once. A violation among its targets is returned;
a row without a step is accepted or returned as stuck. -/
theorem settle (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal)
    (self : kripke.search.Search S A) (hb : Bounds self) (hl : Links MI model self.nodes.val)
    (hh : AllHold II invariant self.nodes.val) (source : Std.Usize)
    (hsrc : source.val < self.nodes.val.length)
    (hexp : self.statistics.expanded.val ≤ source.val)
    (hterm : self.statistics.terminals.val ≤ self.statistics.expanded.val) :
    ∃ p, kripke.search.Search.settle MI.corecmpEqInst MI II FI self model invariant terminal
        source = ok p ∧
      match p with
      | (.Ok none, self') =>
          Settled MI II model invariant FI terminal self self' self.nodes.val[source.val].state
      | (.Ok (some (.Violation v trace)), _) => TraceSound MI II model invariant v trace
      | (.Ok (some (.Stuck r trace)), _) => StuckSound MI FI model terminal r trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.settle
  obtain ⟨⟨r, self1⟩, hr, hp⟩ := expand MI II model invariant T sound self hb hl hh source hsrc
  rw [hr]
  simp only [bind_tc_ok, uncurry_apply_pair]
  cases r with
  | Err stop => exact ⟨_, rfl, trivial⟩
  | Ok row =>
    cases row with
    | Violation v trace => exact ⟨_, rfl, hp⟩
    | Stepped =>
      obtain ⟨hexpd, hstep⟩ := hp
      have hexp1 : self1.statistics.expanded.val = self.statistics.expanded.val := by
        rw [hexpd.frame.expanded]
      obtain ⟨i, hi, hiv⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := self1.statistics.expanded) (y := 1#usize)
          (by have := self.nodes.len_ineq; scalar_tac))
      have hi' : i.val = self1.statistics.expanded.val + 1 := by simpa using hiv
      rw [hi]
      simp only [bind_tc_ok]
      obtain ⟨a, t, hat⟩ := hstep
      exact ⟨_, rfl, hexpd.frame.nodes, hexpd.frame.limits,
        ⟨hexpd.bounds.states, hexpd.bounds.states_le, hexpd.bounds.edges_le,
          hexpd.bounds.work_le, hexpd.bounds.links_le⟩,
        hexpd.links, hexpd.hold, hexpd.work, hexpd.done,
        by show i.val = self.statistics.expanded.val + 1; omega,
        Or.inl ⟨⟨a, t, hat⟩, hexpd.frame.terminals⟩, fun hterminal => absurd hat (hterminal a t)⟩
    | Terminal =>
      obtain ⟨hexpd, hexhausted⟩ := hp
      have hexp1 : self1.statistics.expanded.val = self.statistics.expanded.val := by
        rw [hexpd.frame.expanded]
      have hterm1 : self1.statistics.terminals.val = self.statistics.terminals.val := by
        rw [hexpd.frame.terminals]
      obtain ⟨i, hi, hiv⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := self1.statistics.expanded) (y := 1#usize)
          (by have := self.nodes.len_ineq; scalar_tac))
      have hi' : i.val = self1.statistics.expanded.val + 1 := by simpa using hiv
      rw [hi]
      simp only [bind_tc_ok]
      obtain ⟨i1, hi1, hi1v⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := self1.statistics.terminals) (y := 1#usize)
          (by have := self.nodes.len_ineq; scalar_tac))
      have hi1' : i1.val = self1.statistics.terminals.val + 1 := by simpa using hi1v
      rw [hi1]
      simp only [bind_tc_ok]
      obtain ⟨hsrc1, hs1⟩ := hexpd.frame.getElem hsrc
      obtain ⟨⟨r2, self2⟩, hr2, hp2⟩ := conclude MI II model invariant FI terminal T answers
        { self1 with statistics := { self1.statistics with expanded := i, terminals := i1 } }
        hexpd.bounds.work_le hexpd.links source hsrc1
      rw [hr2]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases r2 with
      | Err stop => exact ⟨_, rfl, trivial⟩
      | Ok o =>
        cases o with
        | none =>
          obtain ⟨hsame, haccepts⟩ := hp2
          have hn2 : self2.nodes = self1.nodes := hsame.nodes
          have hwork2 := hsame.work_lo
          have hexpd2 : self2.statistics.expanded = i := hsame.expanded
          have hterm2 : self2.statistics.terminals = i1 := hsame.terminals
          refine ⟨_, rfl, by rw [hn2]; exact hexpd.frame.nodes,
            by rw [hsame.limits]; exact hexpd.frame.limits,
            hsame.bounds (hexpd.bounds.bumpRows i i1), by rw [hn2]; exact hexpd.links,
            by rw [hn2]; exact hexpd.hold, ?_, by rw [hn2]; exact hexpd.done,
            by rw [hexpd2]; show i.val = self.statistics.expanded.val + 1; omega,
            Or.inr ⟨hexhausted, by rw [hterm2]; show i1.val = _; omega⟩, fun _ => ?_⟩
          · have := hexpd.work
            simp only at hwork2
            omega
          · simp only at haccepts
            rw [hs1] at haccepts
            exact haccepts
        | some p =>
          obtain ⟨refusal, trace⟩ := p
          obtain ⟨⟨hroot, hfollow, hlast⟩, hrefuses⟩ := hp2
          simp only at hlast hrefuses
          rw [hs1] at hlast hrefuses
          refine ⟨_, rfl, hroot, hfollow, ?_, ?_⟩
          · rw [hlast]; exact hexhausted
          · rw [hlast]; exact hrefuses

/-- Every stored state's row is settled in discovery order. -/
theorem rows (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal)
    (self : kripke.search.Search S A) (hb : Bounds self) (hl : Links MI model self.nodes.val)
    (hh : AllHold II invariant self.nodes.val)
    (hroots : ∀ s, Root MI model s → Stored self.nodes.val s)
    (hexp : self.statistics.expanded.val = 0) (hterm : self.statistics.terminals.val = 0) :
    ∃ p, kripke.search.Search.rows MI.corecmpEqInst MI II FI self model invariant terminal =
        ok p ∧
      match p with
      | (.Ok none, self') => AllHold II invariant self'.nodes.val ∧
          (∀ s, Root MI model s → Stored self'.nodes.val s) ∧
          (∀ k (hk : k < self'.nodes.val.length),
            RowDone MI model self'.nodes.val self'.nodes.val[k].state) ∧
          AllSettled MI FI model terminal self'.nodes.val
      | (.Ok (some (.Violation v trace)), _) => TraceSound MI II model invariant v trace
      | (.Ok (some (.Stuck r trace)), _) => StuckSound MI FI model terminal r trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.rows kripke.search.Search.rows_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => self.nodes.val <+: q.1.nodes.val ∧ q.1.limits = self.limits ∧
      Bounds q.1 ∧ Links MI model q.1.nodes.val ∧ AllHold II invariant q.1.nodes.val ∧
      (∀ s, Root MI model s → Stored q.1.nodes.val s) ∧
      q.2.val ≤ q.1.nodes.val.length ∧
      (∀ k (hk : k < q.2.val), ∃ hk' : k < q.1.nodes.val.length,
        RowDone MI model q.1.nodes.val q.1.nodes.val[k].state ∧
          ((enumerated MI model).Terminal q.1.nodes.val[k].state →
            Accepts FI terminal q.1.nodes.val[k].state)) ∧
      q.1.statistics.expanded.val = q.2.val ∧
      q.1.statistics.terminals.val ≤ q.1.statistics.expanded.val)
    (measure := fun q => q.1.limits.work.val - q.1.statistics.work.val)
  · rintro ⟨self1, source⟩ ⟨hpre, hlim, hb1, hl1, hh1, hroots1, hsrc, hrows, hexp1, hterm1⟩
    dsimp only at hpre hlim hb1 hl1 hh1 hroots1 hsrc hrows hexp1 hterm1 ⊢
    rw [kripke.search.Search.rows_loop.body]
    by_cases hlt : source.val < self1.nodes.val.length
    · have hn : source < alloc.vec.Vec.len self1.nodes := by simpa using hlt
      simp only [hn, if_pos]
      obtain ⟨⟨r, self2⟩, hr, hp⟩ := settle MI II model invariant FI terminal T sound answers
        self1 hb1 hl1 hh1 source hlt (by omega) hterm1
      rw [hr]
      simp only [bind_tc_ok, uncurry_apply_pair]
      cases r with
      | Err stop => simp only [spec_ok]
      | Ok o =>
        cases o with
        | some found =>
          cases found with
          | Violation v trace =>
            simp only [spec_ok]
            exact hp
          | Stuck refusal trace =>
            simp only [spec_ok]
            exact hp
        | none =>
          have hs : Settled MI II model invariant FI terminal self1 self2
              self1.nodes.val[source.val].state := hp
          have hlen2 : self1.nodes.val.length ≤ self2.nodes.val.length := hs.nodes.length_le
          have hexp2 := hs.expanded
          obtain ⟨source1, hsrc1, hsv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := source) (y := 1#usize)
              (by have := self1.nodes.len_ineq; scalar_tac))
          have hsv' : source1.val = source.val + 1 := by simpa using hsv
          rw [hsrc1]
          simp only [bind_tc_ok, spec_ok]
          refine ⟨⟨hpre.trans hs.nodes, by rw [hs.limits]; exact hlim, hs.bounds,
            hs.links, hs.hold, fun s h => (hroots1 s h).mono hs.nodes,
            by show source1.val ≤ self2.nodes.val.length; omega, ?_,
            by show self2.statistics.expanded.val = source1.val; omega, ?_⟩, ?_⟩
          · intro k hk
            rcases Nat.lt_or_ge k source.val with hklt | hkge
            · obtain ⟨hk1, hrow, hacc⟩ := hrows k hklt
              obtain ⟨hk2, he⟩ : ∃ hk2 : k < self2.nodes.val.length,
                  self2.nodes.val[k] = self1.nodes.val[k] :=
                ⟨lt_of_lt_of_le hk1 hlen2, (hs.nodes.getElem hk1).symm⟩
              refine ⟨hk2, ?_⟩
              rw [he]
              exact ⟨hrow.mono MI model hs.nodes, hacc⟩
            · have : k = source.val := by omega
              subst this
              obtain ⟨hk2, he⟩ : ∃ hk2 : source.val < self2.nodes.val.length,
                  self2.nodes.val[source.val] = self1.nodes.val[source.val] :=
                ⟨lt_of_lt_of_le hlt hlen2, (hs.nodes.getElem hlt).symm⟩
              exact ⟨hk2, by rw [he]; exact ⟨hs.done, hs.accepted⟩⟩
          · show self2.statistics.terminals.val ≤ self2.statistics.expanded.val
            rcases hs.terminals with ⟨_, h⟩ | ⟨_, h⟩
            · rw [h]; omega
            · omega
          · show self2.limits.work.val - self2.statistics.work.val <
              self1.limits.work.val - self1.statistics.work.val
            have hl2' : self2.limits.work.val = self1.limits.work.val := by rw [hs.limits]
            have := hs.bounds.work_le
            have := hs.work
            omega
    · have hn : ¬source < alloc.vec.Vec.len self1.nodes := by simpa using hlt
      simp only [hn, if_false, spec_ok]
      refine ⟨hh1, hroots1, ?_, ?_⟩
      · intro k hk
        obtain ⟨_, hrow, _⟩ := hrows k (by omega)
        exact hrow
      · intro k hk
        obtain ⟨_, _, hacc⟩ := hrows k (by omega)
        exact hacc
  · exact ⟨List.prefix_rfl, rfl, hb, hl, hh, hroots, by simp, fun k hk => by simp at hk,
      by simpa using hexp, by simp [hterm]⟩

/-- Roots, then rows. -/
theorem run (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal)
    (self : kripke.search.Search S A) (hb : Bounds self) (hl : Links MI model self.nodes.val)
    (hh : AllHold II invariant self.nodes.val)
    (hexp : self.statistics.expanded.val = 0) (hterm : self.statistics.terminals.val = 0) :
    ∃ p, kripke.search.Search.run MI.corecmpEqInst MI II FI self model invariant terminal =
        ok p ∧
      match p with
      | (.Ok none, self') => AllHold II invariant self'.nodes.val ∧
          (∀ s, Root MI model s → Stored self'.nodes.val s) ∧
          (∀ k (hk : k < self'.nodes.val.length),
            RowDone MI model self'.nodes.val self'.nodes.val[k].state) ∧
          AllSettled MI FI model terminal self'.nodes.val
      | (.Ok (some (.Violation v trace)), _) => TraceSound MI II model invariant v trace
      | (.Ok (some (.Stuck r trace)), _) => StuckSound MI FI model terminal r trace
      | (.Err _, _) => True := by
  unfold kripke.search.Search.run
  obtain ⟨⟨r, self1⟩, hr, hp⟩ := roots MI II model invariant T sound self hb hl hh
  rw [hr]
  simp only [bind_tc_ok, uncurry_apply_pair]
  cases r with
  | Err stop => exact ⟨_, rfl, trivial⟩
  | Ok o =>
    cases o with
    | some pv =>
      obtain ⟨v, trace⟩ := pv
      exact ⟨_, rfl, hp⟩
    | none =>
      obtain ⟨hframe1, hb1, hl1, hh1, hroots1⟩ := hp
      exact rows MI II model invariant FI terminal T sound answers self1 hb1 hl1 hh1 hroots1
        (by rw [hframe1.expanded]; exact hexp) (by rw [hframe1.terminals]; exact hterm)

/-- A complete run retains its closed-table witness and its acceptance of every
stored state without a step; a violation or a stuck state retains its trace. -/
theorem check (T : Total MI II model invariant) (sound : EqSound MI)
    (answers : Answers FI terminal) (limits : kripke.Limits) :
    ∃ o, kripke.search.check MI II FI model invariant terminal limits = ok o ∧
      match o with
      | .Complete _ => ∃ nodes, ClosedTable MI model nodes ∧ AllHold II invariant nodes ∧
          AllSettled MI FI model terminal nodes
      | .Violation v trace _ => TraceSound MI II model invariant v trace
      | .Stuck r trace _ => StuckSound MI FI model terminal r trace
      | .Incomplete _ _ => True := by
  unfold kripke.search.check
  obtain ⟨⟨r, search⟩, hr, hp⟩ := run MI II model invariant FI terminal T sound answers
    { nodes := alloc.vec.Vec.new (kripke.search.Node S A),
      limits := limits,
      statistics :=
        { states := 0#usize,
          edges := 0#usize,
          work := 0#usize,
          trace_links := 0#usize,
          expanded := 0#usize,
          terminals := 0#usize } }
    ⟨by simp, by simp, by simp, by simp, by simp⟩
    ⟨fun k hk _ => by simp at hk, fun k hk _ _ _ => by simp at hk⟩
    (fun k hk => by simp at hk) (by simp) (by simp)
  rw [hr]
  simp only [bind_tc_ok, uncurry_apply_pair]
  cases r with
  | Err reason => exact ⟨_, rfl, trivial⟩
  | Ok o =>
    cases o with
    | some found =>
      cases found with
      | Violation v trace => exact ⟨_, rfl, hp⟩
      | Stuck refusal trace => exact ⟨_, rfl, hp⟩
    | none =>
      obtain ⟨hh, hroots, hrows, hsettled⟩ := hp
      exact ⟨_, rfl, search.nodes.val, ⟨hroots, hrows⟩, hh, hsettled⟩

end Operations

end Kripke

/-- info: 'Kripke.vec_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.vec_index

/-- info: 'Kripke.vec_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.vec_index_eq

/-- info: 'Kripke.vec_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.vec_push

/-- info: 'Kripke.vec_reverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.vec_reverse

/-- info: 'Kripke.swap_remove_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.swap_remove_spec

/-- info: 'Kripke.Frame.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Frame.refl

/-- info: 'Kripke.Frame.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Frame.trans

/-- info: 'Kripke.Same.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Same.refl

/-- info: 'Kripke.Same.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Same.trans

/-- info: 'Kripke.Same.frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Same.frame

/-- info: 'Kripke.Same.bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Same.bounds

/-- info: 'Kripke.last_of_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.last_of_append

/-- info: 'Kripke.Stored.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Stored.last

/-- info: 'Kripke.Frame.getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Frame.getElem

/-- info: 'Kripke.Frame.bumpEdges' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Frame.bumpEdges

/-- info: 'Kripke.Bounds.bumpEdges' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Bounds.bumpEdges

/-- info: 'Kripke.Bounds.bumpRows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Bounds.bumpRows

/-- info: 'Kripke.AllHold.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.AllHold.push

/-- info: 'Kripke.AllHold.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.AllHold.mono

/-- info: 'Kripke.RowStored.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.RowStored.step

/-- info: 'Kripke.RootsStored.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.RootsStored.step

/-- info: 'Kripke.RootsStored.root' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.RootsStored.root

/-- info: 'Kripke.SteppedBelow.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.SteppedBelow.zero

/-- info: 'Kripke.SteppedBelow.disabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.SteppedBelow.disabled

/-- info: 'Kripke.SteppedBelow.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.SteppedBelow.step

/-- info: 'Kripke.SteppedBelow.enumerated' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.SteppedBelow.enumerated

/-- info: 'Kripke.exhausted_of_not_steppedBelow' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.exhausted_of_not_steppedBelow

/-- info: 'Kripke.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.work

/-- info: 'Kripke.Links.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Links.push

/-- info: 'Kripke.retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.retain

/-- info: 'Kripke.measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.measure

/-- info: 'Kripke.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.extract

/-- info: 'Kripke.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.trace

/-- info: 'Kripke.examine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.examine

/-- info: 'Kripke.conclude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.conclude

/-- info: 'Kripke.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.expand

/-- info: 'Kripke.settle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.settle

/-- info: 'Kripke.roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.roots

/-- info: 'Kripke.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.rows

/-- info: 'Kripke.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.run

/-- info: 'Kripke.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.check
