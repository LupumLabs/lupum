import Minerva.Affect.OnceViewSeg

set_option autoImplicit false

/-!
# The one-shot machine: a context step keeps two sides related

Two context configurations with the same registers, control, stack and cells, over equivalent
game states and with the same context entries, take the same step, unless the step is a
request of a value entry (`req_seg` covers that). The step either reads no value entry, and
then commutes with exchanging the value entries (`step_patch`, with `step_allOpen` under
`returns`), or it reads the generation of a held entry (`gen`, `rekey`, `fwd`), which the two
game states answer alike. Its heap effect (`Cfg.act`) is a move of the game on both sides.
-/

namespace Minerva.Affect.OnceEta

/-! ## Entries up to the open bit -/

/-- An entry with its open bit set. -/
private def clr (e : Entry) : Entry := { e with isOpen := true }

private theorem clr_eq {a b : Entry} (h : clr a = clr b) : a = { b with isOpen := a.isOpen } := by
  cases a; cases b; simp_all [clr]

private theorem opt_eq {a b : Option Entry} (hc : a.map clr = b.map clr)
    (ho : a.map Entry.isOpen = b.map Entry.isOpen) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some y => simp at hc
  | some x => cases b with
    | none => simp at hc
    | some y =>
        simp only [Option.map_some, Option.some.injEq] at hc ho ⊢
        rw [clr_eq hc, ho]

private theorem cfg_ext {a b : Cfg} (hh : a.heap = b.heap) (hp : a.priv = b.priv)
    (hr : a.regs = b.regs) (hc : a.ctl = b.ctl) (hs : a.stack = b.stack) : a = b := by
  rcases a with ⟨_, _, _, _, _⟩
  rcases b with ⟨_, _, _, _, _⟩
  simp only at hh hp hr hc hs
  subst hh hp hr hc hs
  rfl

/-! ## The patch on one entry -/

/-- The entry update of `patchHeap` at index `k`. -/
private def pE (f : Nat → Option Entry) (k : Nat) (e : Entry) : Entry :=
  match f k with
  | some e' => { e' with isOpen := e.isOpen }
  | none => e

private theorem getElem?_pH (f : Nat → Option Entry) (h : List Entry) (k : Nat) :
    (patchHeap f h)[k]? = h[k]?.map (pE f k) := patchHeap_getElem? f h k

private theorem pE_none {f : Nat → Option Entry} {k : Nat} (hk : f k = none) (e : Entry) :
    pE f k e = e := by
  simp [pE, hk]

private theorem pE_isOpen (f : Nat → Option Entry) (k : Nat) (e : Entry) :
    (pE f k e).isOpen = e.isOpen := by
  unfold pE; split <;> rfl

private theorem pE_shut (f : Nat → Option Entry) (k : Nat) (e : Entry) :
    pE f k { e with isOpen := false } = { pE f k e with isOpen := false } := by
  unfold pE; split <;> rfl

private theorem getElem?_pH_none {f : Nat → Option Entry} {k : Nat} (hk : f k = none)
    (h : List Entry) : (patchHeap f h)[k]? = h[k]? := by
  rw [getElem?_pH]; cases h[k]? <;> simp [pE_none hk]

private theorem pH_isOpen (f : Nat → Option Entry) (h : List Entry) (k : Nat) :
    ((patchHeap f h)[k]?).map Entry.isOpen = (h[k]?).map Entry.isOpen := by
  rw [getElem?_pH]; cases h[k]? <;> simp [pE_isOpen]

private theorem pH_set {f : Nat → Option Entry} {j : Nat} (hj : f j = none) (h : List Entry)
    (x : Entry) : patchHeap f (h.set j x) = (patchHeap f h).set j x := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_pH, List.getElem?_set, List.getElem?_set, getElem?_pH, patchHeap_length]
  by_cases hji : j = i
  · subst hji; split <;> simp [pE_none hj]
  · simp [hji]

private theorem pH_modify (f : Nat → Option Entry) (h : List Entry) (k : Nat) :
    patchHeap f (h.modify k fun e => { e with isOpen := false }) =
      (patchHeap f h).modify k fun e => { e with isOpen := false } := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_pH, List.getElem?_modify, List.getElem?_modify, getElem?_pH]
  cases h[i]? with
  | none => rfl
  | some e => by_cases hki : k = i <;> simp [hki, pE_shut]

private theorem pH_alloc {F : Nat → Option Entry} {h : List Entry} {N : Nat} (hN : h.length = N)
    {e x : Entry} (hx : x.isOpen = true) (he : e.isOpen = true) :
    patchHeap (fun j => if j = N then some e else F j) (h ++ [x]) = patchHeap F h ++ [e] := by
  subst hN
  apply List.ext_getElem?
  intro i
  rw [getElem?_pH]
  rcases Nat.lt_trichotomy i h.length with hi | rfl | hi
  · rw [List.getElem?_append_left hi,
      List.getElem?_append_left (by rw [patchHeap_length]; exact hi), getElem?_pH]
    congr 1
    funext y
    simp [pE, Nat.ne_of_lt hi]
  · rw [List.getElem?_concat_length]
    have : (patchHeap F h).length = h.length := patchHeap_length F h
    rw [← this, List.getElem?_concat_length]
    simp only [Option.map_some, pE, if_pos, hx]
    cases e; simp_all
  · rw [List.getElem?_eq_none_iff.2 (by simp; omega),
      List.getElem?_eq_none_iff.2 (by simp [patchHeap_length]; omega)]
    rfl

/-- A value label carries no context entry. -/
private theorem F_none {D : Cfg} {g : GState} {F : Nat → Option Entry} (o : Over D g F)
    {k : Nat} (hk : k ∉ g.ctx) : F k = none := by
  cases h : F k with
  | none => rfl
  | some e => exact absurd (o.dom k (by simp [h])) hk

/-! ## Well-formed game states -/

private theorem ownersOk_and {a b c : Owner → Bool}
    (habc : ∀ o, a o = true → b o = true → c o = true) :
    ∀ v : Val, v.ownersOk a = true → v.ownersOk b = true → v.ownersOk c = true
  | .unit, _, _ => rfl
  | .nat _, _, _ => rfl
  | .own o, ha, hb => habc o ha hb
  | .inl v, ha, hb => ownersOk_and habc v ha hb
  | .inr v, ha, hb => ownersOk_and habc v ha hb
  | .pair x y, ha, hb => by
      simp only [Val.ownersOk, Bool.and_eq_true] at ha hb ⊢
      exact ⟨ownersOk_and habc x ha.1 hb.1, ownersOk_and habc y ha.2 hb.2⟩
  | .gone, _, _ => rfl

/-- A heap change that keeps the public data, the codes and the environments, and keeps the
context labels dummies. -/
private theorem gwf_keep {g g' : GState} (w : GWf g) (hc : g'.ctx = g.ctx)
    (hh : g'.held = g.held) (hl : g'.heap.length = g.heap.length)
    (hd : ∀ k ∈ g.ctx, ∃ b, g'.heap[k]? = some { dummy with isOpen := b })
    (he : ∀ e ∈ g'.heap, ∃ e' ∈ g.heap,
      e.force = e'.force ∧ e.discard = e'.discard ∧ e.env = e'.env) : GWf g' where
  ctx k hk := hd k (hc ▸ hk)
  held k hk := by rw [hl, hc]; exact w.held k (hh ▸ hk)
  code e hm := by
    obtain ⟨e', hm', h1, h2, -⟩ := he e hm
    rw [h1, h2]; exact w.code e' hm'
  env M hM e hm v hv := by
    obtain ⟨e', hm', -, -, h3⟩ := he e hm
    rw [hc]; exact w.env M (hl ▸ hM) e' hm' v (h3 ▸ hv)

private theorem gwf_set {g : GState} (w : GWf g) {k : Nat} (hk : k ∉ g.ctx) {e : Entry}
    (he : g.heap[k]? = some e) :
    GWf ⟨g.heap.set k { e with gen := e.gen + 1 }, g.ctx, g.held⟩ := by
  refine gwf_keep w rfl rfl List.length_set (fun j hj => ?_) (fun e' hm => ?_)
  · have hjk : k ≠ j := fun h => hk (h ▸ hj)
    rw [List.getElem?_set_ne hjk]; exact w.ctx j hj
  · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact ⟨e', hm, rfl, rfl, rfl⟩
    · exact ⟨e, List.mem_of_getElem? he, rfl, rfl, rfl⟩

private theorem gwf_close {g : GState} (w : GWf g) (k : Nat) :
    GWf ⟨g.heap.modify k fun e => { e with isOpen := false }, g.ctx, g.held⟩ := by
  refine gwf_keep w rfl rfl (List.length_modify _ _ _) (fun j hj => ?_) (fun e' hm => ?_)
  · obtain ⟨b, hb⟩ := w.ctx j hj
    simp only [List.getElem?_modify, hb]
    by_cases hkj : k = j
    · exact ⟨false, by simp [hkj]⟩
    · exact ⟨b, by simp [hkj]⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    rw [List.getElem?_modify] at hi
    cases hgi : g.heap[i]? with
    | none => simp [hgi] at hi
    | some x =>
        refine ⟨x, List.mem_of_getElem? hgi, ?_⟩
        simp only [hgi] at hi
        by_cases hki : k = i
        · simp [hki] at hi; subst hi; exact ⟨rfl, rfl, rfl⟩
        · simp [hki] at hi; subst hi; exact ⟨rfl, rfl, rfl⟩

private theorem gwf_alloc {g : GState} (w : GWf g) :
    GWf ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩ where
  ctx k hk := by
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨true, List.getElem?_concat_length⟩
    · obtain ⟨b, hb⟩ := w.ctx k hk
      have hlt : k < g.heap.length := (List.getElem?_eq_some_iff.1 hb).1
      exact ⟨b, by rw [List.getElem?_append_left hlt, hb]⟩
  held k hk := by
    obtain ⟨h1, h2⟩ := w.held k hk
    refine ⟨by simp; omega, ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, h2⟩
  code e he := by
    rcases List.mem_append.1 he with he | he
    · exact w.code e he
    · simp at he; subst he; exact ⟨rfl, rfl⟩
  env M hM e he v hv := by
    simp only [List.length_append, List.length_singleton] at hM
    rcases List.mem_append.1 he with he | he
    · refine ownersOk_and ?_ v (w.env g.heap.length (Nat.le_refl _) e he v hv)
        (w.env M (by omega) e he v hv)
      intro o ha hb
      cases o with
      | ord j =>
          simp [okG] at ha hb ⊢
          exact ⟨⟨ha.2, ha.1⟩, hb.2⟩
      | fwd n => simp [okG] at ha
    · simp at he; subst he; simp [dummy] at hv

/-! ## Lying over a game state -/

private theorem over_same {D D' : Cfg} {g : GState} {F : Nat → Option Entry} (o : Over D g F)
    (hh : D'.heap = D.heap) (c : D'.Clean (okC g) (scC g)) : Over D' g F :=
  ⟨o.dom, hh.trans o.heap, o.wf, c⟩

private theorem over_set {D D' : Cfg} {g : GState} {F : Nat → Option Entry} (o : Over D g F)
    {k : Nat} (hk : k ∉ g.ctx) {e : Entry} (he : g.heap[k]? = some e)
    (hh : D'.heap = D.heap.set k { e with gen := e.gen + 1 })
    (c : D'.Clean (okC g) (scC g)) :
    Over D' ⟨g.heap.set k { e with gen := e.gen + 1 }, g.ctx, g.held⟩ F where
  dom := o.dom
  heap := by rw [hh, o.heap, pH_set (F_none o hk)]
  wf := gwf_set o.wf hk he
  clean := c

private theorem over_close {D D' : Cfg} {g : GState} {F : Nat → Option Entry} (o : Over D g F)
    {k : Nat} (hh : D'.heap = D.heap.modify k fun e => { e with isOpen := false })
    (c : D'.Clean (okC g) (scC g)) :
    Over D' ⟨g.heap.modify k fun e => { e with isOpen := false }, g.ctx, g.held⟩ F where
  dom := o.dom
  heap := by rw [hh, o.heap, pH_modify]
  wf := gwf_close o.wf k
  clean := c

private theorem over_alloc {D D' : Cfg} {g : GState} {F : Nat → Option Entry} (o : Over D g F)
    {N : Nat} (hN : g.heap.length = N) {e : Entry} (hh : D'.heap = D.heap ++ [e])
    (he : e.isOpen = true)
    (c : D'.Clean (okC ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩)
      (scC ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩)) :
    Over D' ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩
      (fun j => if j = N then some e else F j) where
  dom j hj := by
    by_cases hjN : j = N
    · subst hjN; rw [hN]; exact List.mem_cons_self
    · simp only [hjN, if_false] at hj; exact List.mem_cons_of_mem _ (o.dom j hj)
  heap := by rw [hh, o.heap, pH_alloc hN rfl he]
  wf := gwf_alloc o.wf
  clean := c

private theorem over_touch {D D' : Cfg} {g : GState} {F : Nat → Option Entry} (o : Over D g F)
    {k : Nat} (hk : k ∈ g.ctx) (hl : D'.heap.length = D.heap.length)
    (hj : ∀ j, j ≠ k → D'.heap[j]? = D.heap[j]?)
    (ho : (D'.heap[k]?).map Entry.isOpen = (D.heap[k]?).map Entry.isOpen)
    {E : Option Entry} (hE : (D'.heap[k]?).map clr = E.map clr)
    (c : D'.Clean (okC g) (scC g)) :
    Over D' g (fun j => if j = k then E else F j) where
  dom j hj' := by
    by_cases hjk : j = k
    · subst hjk; exact hk
    · simp only [hjk, if_false] at hj'; exact o.dom j hj'
  heap := by
    apply List.ext_getElem?
    intro j
    rw [getElem?_pH]
    by_cases hjk : j = k
    · rw [hjk]
      obtain ⟨b, hb⟩ := o.wf.ctx k hk
      have hD : D.heap[k]? = some (pE F k { dummy with isOpen := b }) := by
        rw [o.heap, getElem?_pH, hb]; rfl
      have hlt : k < D'.heap.length := by
        rw [hl, o.heap, patchHeap_length]; exact (List.getElem?_eq_some_iff.1 hb).1
      obtain ⟨d', hd'⟩ : ∃ d', D'.heap[k]? = some d' := ⟨_, List.getElem?_eq_getElem hlt⟩
      rw [hd', hD] at ho
      rw [hd'] at hE
      rw [hd', hb]
      cases E with
      | none => simp at hE
      | some e' =>
          simp only [Option.map_some, Option.some.injEq, pE_isOpen] at ho hE ⊢
          rw [clr_eq hE, ho]
          simp [pE]
    · rw [hj j hjk, o.heap, getElem?_pH]
      congr 1
      funext y
      simp [pE, hjk]
  wf := o.wf
  clean := c

/-! ## Owners stay clean -/

private theorem clean_next {V : Variant} (hV : V.mode = .reference) {D D' : Cfg} {g : GState}
    {F : Nat → Option Entry} {l : Option Lab} (o : Over D g F)
    (hreq : ∀ p k, D.ctl = .req p (.ord k) → k ∈ g.ctx) (hN : D.act V ≠ .alloc)
    (h : step V D = some (l, D')) : D'.Clean (okC g) (scC g) :=
  clean_step hV o.clean (fun ha => absurd ha hN) (fun _ _ => rfl)
    (fun p k hc _ => List.contains_iff_mem.2 (hreq p k hc)) h

private theorem clean_alloc {V : Variant} (hV : V.mode = .reference) {D D' : Cfg} {g : GState}
    {F : Nat → Option Entry} {l : Option Lab} (o : Over D g F)
    (hreq : ∀ p k, D.ctl = .req p (.ord k) → k ∈ g.ctx) (h : step V D = some (l, D')) :
    D'.Clean (okC ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩)
      (scC ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩) := by
  have hL : D.heap.length = g.heap.length := by rw [o.heap, patchHeap_length]
  have hok : ∀ o, okC g o = true →
      okC ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩ o = true := by
    intro o ho
    cases o with
    | ord j =>
        simp only [okC, Bool.or_eq_true, List.contains_iff_mem] at ho ⊢
        rcases ho with ho | ho
        · exact Or.inl (List.mem_cons_of_mem _ ho)
        · exact Or.inr ho
    | fwd n => rfl
  have hsc : ∀ k, k < D.heap.length →
      scC ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩ k = true → scC g k = true := by
    intro k hk hs
    simp only [scC, List.contains_iff_mem, List.mem_cons] at hs ⊢
    rcases hs with rfl | hs
    · omega
    · exact hs
  refine clean_step hV (o.clean.mono hok hsc) (fun _ => ?_) (fun _ _ => rfl)
    (fun p k hc _ => ?_) h
  · simp [okC, hL]
  · simp only [scC, List.contains_iff_mem, List.mem_cons]
    exact Or.inr (hreq p k hc)

/-! ## The game on both sides -/

private theorem geq_next {V : Variant} {g₁ g₂ g₁' g₂' : GState} {m : Move} {a a₂ : Answer}
    (ge : GEq V g₁ g₂) (s₁ : GStep V g₁ m a (some g₁')) (s₂ : GStep V g₂ m a₂ (some g₂')) :
    GEq V g₁' g₂' := by
  obtain ⟨og₂, s, hm⟩ := ge.step s₁
  obtain ⟨-, rfl⟩ := GStep.det s s₂
  exact hm

/-- Equivalent states give a held entry the same generation. -/
private theorem gen_eq {V : Variant} {g₁ g₂ : GState} (ge : GEq V g₁ g₂) {k : Nat}
    (hk : k ∈ g₁.held) {e₁ e₂ : Entry} (he₁ : g₁.heap[k]? = some e₁)
    (he₂ : g₂.heap[k]? = some e₂) : e₁.gen = e₂.gen := by
  obtain ⟨og₂, s, -⟩ := ge.step (gstep_gen V g₁ hk he₁)
  have := (GStep.det s (gstep_gen V g₂ (ge.held ▸ hk) he₂)).1
  simp only [Answer.ret.injEq, Val.nat.injEq] at this
  exact this.2.1

/-! ## Steps through a held owner -/

private theorem touches_cases {d : Cfg} {k : Nat} (h : d.touches k = true) :
    (∃ p, d.ctl = .req p (.ord k)) ∨ ∃ x o, d.regs[x]? = some (.own o) ∧
      root d.priv o = .ord k ∧
      (d.ctl = .eval (.gen x) ∨ d.ctl = .eval (.rekey x) ∨ d.ctl = .eval (.fwd x)) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only [Cfg.touches] at h ⊢
  cases ctl with
  | req p o =>
      cases o with
      | ord j => exact Or.inl ⟨p, by simpa using h⟩
      | fwd n => simp at h
  | eval c =>
      right
      cases c
      case gen x | rekey x | fwd x =>
        cases hx : regs[x]? with
        | none => simp [hx] at h
        | some v =>
            cases v <;> simp [hx] at h
            exact ⟨x, _, hx, h, by simp⟩
      all_goals simp at h
  | val v => simp at h
  | done a => simp at h

private theorem step_gen_eq {V : Variant} {d : Cfg} {x k : Nat} {o : Owner} {e : Entry}
    (hc : d.ctl = .eval (.gen x)) (hx : d.regs[x]? = some (.own o))
    (hr : root d.priv o = .ord k) (he : d.heap[k]? = some e) :
    step V d = tau { d with ctl := .val (.nat e.gen) } := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at hc hx hr he
  subst hc
  simp only [step, evalStep, hx, hr, he]

private theorem step_rekey_eq {V : Variant} {d : Cfg} {x k : Nat} {o : Owner} {e : Entry}
    (hc : d.ctl = .eval (.rekey x)) (hx : d.regs[x]? = some (.own o))
    (hr : root d.priv o = .ord k) (he : d.heap[k]? = some e) :
    step V d =
      tau { d with heap := d.heap.set k { e with gen := e.gen + 1 }, ctl := .val .unit } := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at hc hx hr he
  subst hc
  simp only [step, evalStep, hx, hr, he]

private theorem step_fwd_eq {V : Variant} (hV : V.mode = .reference) {d : Cfg} {x k : Nat}
    {o : Owner} {rs : List Val} {e : Entry} (hc : d.ctl = .eval (.fwd x))
    (ht : take V.share x d.regs = some (.own o, rs)) (hr : root d.priv o = .ord k)
    (he : d.heap[k]? = some e) :
    step V d =
      tau { d with priv := d.priv ++ [⟨o, .ord k, depth d.priv o + 1, true, e.gen⟩], regs := rs,
                   ctl := .val (.own (.fwd d.priv.length)) } := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at hc ht hr he
  subst hc
  simp [step, evalStep, ht, fwdHeap, hV, newCell, genAt, hr, he]

private theorem act_close_lt {V : Variant} {d : Cfg} {k : Nat} (h : d.act V = .close k) :
    k < d.heap.length := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only [Cfg.act] at h ⊢
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

/-! ## Exchanging the value entries -/

/-- The value entries of the second side, at the value labels of the first. -/
private def vf (g₁ g₂ : GState) (k : Nat) : Option Entry :=
  if k ∈ g₁.ctx then none else g₂.heap[k]?

/-- The two heaps agree up to open bits once the value entries are exchanged. -/
private theorem heap_clr {V : Variant} {D₁ D₂ : Cfg} {g₁ g₂ : GState}
    {F : Nat → Option Entry} (o₁ : Over D₁ g₁ F) (o₂ : Over D₂ g₂ F) (ge : GEq V g₁ g₂)
    (k : Nat) : (D₂.heap[k]?).map clr = ((patchHeap (vf g₁ g₂) D₁.heap)[k]?).map clr := by
  rw [o₂.heap, o₁.heap, getElem?_pH F g₂.heap k,
    getElem?_pH (vf g₁ g₂) (patchHeap F g₁.heap) k, getElem?_pH F g₁.heap k]
  by_cases hk : k ∈ g₁.ctx
  · obtain ⟨b₁, hb₁⟩ := o₁.wf.ctx k hk
    obtain ⟨b₂, hb₂⟩ := o₂.wf.ctx k (ge.ctx ▸ hk)
    rw [hb₁, hb₂]
    simp only [Option.map_some, Option.some.injEq]
    rw [pE_none (f := vf g₁ g₂) (k := k) (by simp [vf, hk])]
    unfold pE; cases F k <;> rfl
  · have hF := F_none o₁ hk
    have hv : vf g₁ g₂ k = g₂.heap[k]? := by simp [vf, hk]
    cases h₂ : g₂.heap[k]? with
    | none =>
        have : g₁.heap[k]? = none := by
          rw [List.getElem?_eq_none_iff] at h₂ ⊢; rw [ge.len]; exact h₂
        rw [this]; rfl
    | some e₂ =>
        obtain ⟨e₁, h₁⟩ : ∃ e, g₁.heap[k]? = some e := by
          refine ⟨_, List.getElem?_eq_getElem ?_⟩
          rw [ge.len]; exact (List.getElem?_eq_some_iff.1 h₂).1
        rw [h₁]
        simp only [Option.map_some, Option.some.injEq, pE_none hF]
        simp [pE, hv, h₂, clr]

/-- When the policy reports open labels, the two heaps agree exactly. -/
private theorem heap_open {V : Variant} (hP : V.policy ≠ .returns) {D₁ D₂ : Cfg}
    {g₁ g₂ : GState} {F : Nat → Option Entry} (o₁ : Over D₁ g₁ F) (o₂ : Over D₂ g₂ F)
    (ge : GEq V g₁ g₂) (f : Nat → Option Entry) (k : Nat) :
    (D₂.heap[k]?).map Entry.isOpen = ((patchHeap f D₁.heap)[k]?).map Entry.isOpen := by
  rw [o₂.heap, o₁.heap, pH_isOpen, pH_isOpen, pH_isOpen]
  exact (isOpen_of_obsOpen hP ge.len ge.opens k).symm

/-- A step that touches no exchanged entry is taken alike on the other side, up to open bits
at the entries not exchanged. -/
private theorem step_two {V : Variant} (hV : V.mode = .reference) {f : Nat → Option Entry}
    {D₁ D₂ D₁' : Cfg} {l : Option Lab}
    (hf : ∀ k, (f k).isSome → k < D₁.heap.length ∧ D₁.touches k = false)
    (h : step V D₁ = some (l, D₁')) (hA : D₂.allOpen = (D₁.patch f).allOpen)
    (hE : V.policy ≠ .returns → D₂ = D₁.patch f) :
    ∃ D₂', step V D₂ = some (l, D₂') ∧ Same D₁' D₂' ∧
      ∀ k, f k = none → (D₂'.heap[k]?).map clr = (D₁'.heap[k]?).map clr := by
  have hp : step V (D₁.patch f) = some (l, D₁'.patch f) := by
    rw [step_patch hV f D₁ hf, h]; rfl
  by_cases hP : V.policy = .returns
  · have ha := step_allOpen hP D₂
    rw [hA, ← step_allOpen hP (D₁.patch f), hp] at ha
    cases hs : step V D₂ with
    | none => rw [hs] at ha; cases ha
    | some r =>
        obtain ⟨l', D₂'⟩ := r
        rw [hs] at ha
        simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, hD⟩ := ha
        have h1 := congrArg Cfg.regs hD
        have h2 := congrArg Cfg.ctl hD
        have h3 := congrArg Cfg.stack hD
        have h4 := congrArg Cfg.priv hD
        refine ⟨D₂', rfl, ⟨h1, h2, h3, h4⟩, fun k hk => ?_⟩
        have := congrArg (fun d => d.heap[k]?) hD
        simp only [Cfg.allOpen, Cfg.patch, List.getElem?_map] at this
        rw [getElem?_pH_none hk] at this
        exact this
  · rw [hE hP]
    refine ⟨D₁'.patch f, hp, ⟨rfl, rfl, rfl, rfl⟩, fun k hk => ?_⟩
    simp only [Cfg.patch]
    rw [getElem?_pH_none hk]

/-! ## The two cases -/

/-- The step reads the generation of a held entry. -/
private theorem ctx_step_held {V : Variant} (hV : V.mode = .reference) {D₁ D₂ : Cfg}
    {g₁ g₂ : GState} {F : Nat → Option Entry} (o₁ : Over D₁ g₁ F) (o₂ : Over D₂ g₂ F)
    (ge : GEq V g₁ g₂) (sm : Same D₁ D₂) {l : Option Lab} {D₁' : Cfg}
    (h : step V D₁ = some (l, D₁')) (hreq : ∀ p k, D₁.ctl = .req p (.ord k) → k ∈ g₁.ctx)
    {k : Nat} (hkc : k ∉ g₁.ctx) (hkt : D₁.touches k = true) :
    ∃ D₂' g₁' g₂' F', step V D₂ = some (l, D₂') ∧ Over D₁' g₁' F' ∧ Over D₂' g₂' F' ∧
      GEq V g₁' g₂' ∧ Same D₁' D₂' := by
  have hreq₂ : ∀ p k, D₂.ctl = .req p (.ord k) → k ∈ g₂.ctx :=
    fun p k hc => ge.ctx ▸ hreq p k (sm.ctl ▸ hc)
  have hL : D₂.heap.length = D₁.heap.length := by
    rw [o₁.heap, o₂.heap, patchHeap_length, patchHeap_length, ge.len]
  have hact : D₁.act V = .touch k := (touches_iff_act V D₁ k).1 hkt
  have hact₂ : D₂.act V = .touch k := by rw [act_congr V sm.ctl sm.regs sm.priv hL, hact]
  have hN₁ : D₁.act V ≠ .alloc := by rw [hact]; simp
  have hN₂ : D₂.act V ≠ .alloc := by rw [hact₂]; simp
  have c₁ := clean_next hV o₁ hreq hN₁ h
  have hheld : k ∈ g₁.held := by
    by_contra hn
    have hok : okC g₁ (.ord k) = false := by simp [okC, hkc, hn]
    rw [o₁.clean.not_touches hok] at hkt
    exact absurd hkt (by simp)
  have hheld₂ : k ∈ g₂.held := ge.held ▸ hheld
  have hkc₂ : k ∉ g₂.ctx := ge.ctx ▸ hkc
  have hk₁ : k < g₁.heap.length := (o₁.wf.held k hheld).1
  have hk₂ : k < g₂.heap.length := ge.len ▸ hk₁
  obtain ⟨e₁, he₁⟩ : ∃ e, g₁.heap[k]? = some e := ⟨_, List.getElem?_eq_getElem hk₁⟩
  obtain ⟨e₂, he₂⟩ : ∃ e, g₂.heap[k]? = some e := ⟨_, List.getElem?_eq_getElem hk₂⟩
  have hF : F k = none := F_none o₁ hkc
  have hd₁ : D₁.heap[k]? = some e₁ := by rw [o₁.heap, getElem?_pH_none hF, he₁]
  have hd₂ : D₂.heap[k]? = some e₂ := by rw [o₂.heap, getElem?_pH_none hF, he₂]
  have hg : e₁.gen = e₂.gen := gen_eq ge hheld he₁ he₂
  rcases touches_cases hkt with ⟨p, hp⟩ | ⟨x, o, hx, hr, hc⟩
  · exact absurd (hreq p k hp) hkc
  have hx₂ : D₂.regs[x]? = some (.own o) := by rw [sm.regs]; exact hx
  have hr₂ : root D₂.priv o = .ord k := by rw [sm.priv]; exact hr
  rcases hc with hc | hc | hc
  · have hc₂ : D₂.ctl = .eval (.gen x) := by rw [sm.ctl]; exact hc
    have h₂ := step_gen_eq (V := V) hc₂ hx₂ hr₂ hd₂
    have c₂ := clean_next hV o₂ hreq₂ hN₂ h₂
    rw [step_gen_eq hc hx hr hd₁] at h
    simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, g₁, g₂, F, h₂, over_same o₁ rfl c₁, over_same o₂ rfl c₂, ge,
      ⟨sm.regs, by simp [hg], sm.stack, sm.priv⟩⟩
  · have hc₂ : D₂.ctl = .eval (.rekey x) := by rw [sm.ctl]; exact hc
    have h₂ := step_rekey_eq (V := V) hc₂ hx₂ hr₂ hd₂
    have c₂ := clean_next hV o₂ hreq₂ hN₂ h₂
    rw [step_rekey_eq hc hx hr hd₁] at h
    simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, F, h₂, over_set o₁ hkc he₁ rfl c₁, over_set o₂ hkc₂ he₂ rfl c₂,
      geq_next ge (gstep_rekey V g₁ hheld he₁) (gstep_rekey V g₂ hheld₂ he₂),
      ⟨sm.regs, rfl, sm.stack, sm.priv⟩⟩
  · have hc₂ : D₂.ctl = .eval (.fwd x) := by rw [sm.ctl]; exact hc
    obtain ⟨rs, ht⟩ : ∃ rs, take V.share x D₁.regs = some (.own o, rs) := by
      simp only [take, hx]; exact ⟨_, rfl⟩
    have ht₂ : take V.share x D₂.regs = some (.own o, rs) := by rw [sm.regs]; exact ht
    have h₂ := step_fwd_eq hV hc₂ ht₂ hr₂ hd₂
    have c₂ := clean_next hV o₂ hreq₂ hN₂ h₂
    rw [step_fwd_eq hV hc ht hr hd₁] at h
    simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, g₁, g₂, F, h₂, over_same o₁ rfl c₁, over_same o₂ rfl c₂, ge,
      ⟨rfl, by simp [sm.priv], sm.stack, by simp [sm.priv, hg]⟩⟩

/-- The step touches no value entry. -/
private theorem ctx_step_ctx {V : Variant} (hV : V.mode = .reference) {D₁ D₂ : Cfg}
    {g₁ g₂ : GState} {F : Nat → Option Entry} (o₁ : Over D₁ g₁ F) (o₂ : Over D₂ g₂ F)
    (ge : GEq V g₁ g₂) (sm : Same D₁ D₂) {l : Option Lab} {D₁' : Cfg}
    (h : step V D₁ = some (l, D₁')) (hreq : ∀ p k, D₁.ctl = .req p (.ord k) → k ∈ g₁.ctx)
    (hT : ∀ k, k ∉ g₁.ctx → D₁.touches k = false) :
    ∃ D₂' g₁' g₂' F', step V D₂ = some (l, D₂') ∧ Over D₁' g₁' F' ∧ Over D₂' g₂' F' ∧
      GEq V g₁' g₂' ∧ Same D₁' D₂' := by
  have hreq₂ : ∀ p k, D₂.ctl = .req p (.ord k) → k ∈ g₂.ctx :=
    fun p k hc => ge.ctx ▸ hreq p k (sm.ctl ▸ hc)
  have hL₁ : D₁.heap.length = g₁.heap.length := by rw [o₁.heap, patchHeap_length]
  have hL₂ : D₂.heap.length = g₂.heap.length := by rw [o₂.heap, patchHeap_length]
  have hact : D₂.act V = D₁.act V :=
    act_congr V sm.ctl sm.regs sm.priv (by rw [hL₁, hL₂, ge.len])
  have hf : ∀ k, (vf g₁ g₂ k).isSome → k < D₁.heap.length ∧ D₁.touches k = false := by
    intro k hk
    by_cases hkc : k ∈ g₁.ctx
    · simp [vf, hkc] at hk
    · simp only [vf, hkc, if_false] at hk
      refine ⟨?_, hT k hkc⟩
      rw [hL₁, ge.len]
      by_contra hlt
      rw [List.getElem?_eq_none_iff.2 (by omega)] at hk
      simp at hk
  have hA : D₂.allOpen = (D₁.patch (vf g₁ g₂)).allOpen := by
    refine cfg_ext ?_ sm.priv sm.regs sm.ctl sm.stack
    apply List.ext_getElem?
    intro k
    simp only [Cfg.allOpen, Cfg.patch, List.getElem?_map]
    exact heap_clr o₁ o₂ ge k
  have hE : V.policy ≠ .returns → D₂ = D₁.patch (vf g₁ g₂) := by
    intro hP
    refine cfg_ext ?_ sm.priv sm.regs sm.ctl sm.stack
    apply List.ext_getElem?
    intro k
    exact opt_eq (heap_clr o₁ o₂ ge k) (heap_open hP o₁ o₂ ge _ k)
  obtain ⟨D₂', h₂, sm', ag⟩ := step_two hV hf h hA hE
  have a₁ := step_act hV h
  have a₂ := step_act hV h₂
  rw [hact] at a₂
  cases ha : D₁.act V with
  | none =>
      rw [ha] at a₁ a₂
      have hN₁ : D₁.act V ≠ .alloc := by rw [ha]; simp
      have hN₂ : D₂.act V ≠ .alloc := by rw [hact, ha]; simp
      exact ⟨D₂', g₁, g₂, F, h₂, over_same o₁ a₁ (clean_next hV o₁ hreq hN₁ h),
        over_same o₂ a₂ (clean_next hV o₂ hreq₂ hN₂ h₂), ge, sm'⟩
  | close k =>
      rw [ha] at a₁ a₂
      have hN₁ : D₁.act V ≠ .alloc := by rw [ha]; simp
      have hN₂ : D₂.act V ≠ .alloc := by rw [hact, ha]; simp
      have hk₁ : k < g₁.heap.length := hL₁ ▸ act_close_lt ha
      have hk₂ : k < g₂.heap.length := ge.len ▸ hk₁
      exact ⟨D₂', _, _, F, h₂, over_close o₁ a₁ (clean_next hV o₁ hreq hN₁ h),
        over_close o₂ a₂ (clean_next hV o₂ hreq₂ hN₂ h₂),
        geq_next ge (gstep_close V g₁ hk₁) (gstep_close V g₂ hk₂), sm'⟩
  | touch k =>
      rw [ha] at a₁ a₂
      have hN₁ : D₁.act V ≠ .alloc := by rw [ha]; simp
      have hN₂ : D₂.act V ≠ .alloc := by rw [hact, ha]; simp
      have hk : k ∈ g₁.ctx := by
        by_contra hn
        have := hT k hn
        rw [(touches_iff_act V D₁ k).2 ha] at this
        exact absurd this (by simp)
      have hvf : vf g₁ g₂ k = none := by simp [vf, hk]
      obtain ⟨l₁, j₁, p₁⟩ := a₁
      obtain ⟨l₂, j₂, p₂⟩ := a₂
      exact ⟨D₂', g₁, g₂, fun j => if j = k then D₁'.heap[k]? else F j, h₂,
        over_touch o₁ hk l₁ j₁ p₁ rfl (clean_next hV o₁ hreq hN₁ h),
        over_touch o₂ (ge.ctx ▸ hk) l₂ j₂ p₂ (ag k hvf) (clean_next hV o₂ hreq₂ hN₂ h₂),
        ge, sm'⟩
  | alloc =>
      rw [ha] at a₁ a₂
      have hlen := ge.len
      obtain ⟨e₁, a₁h, a₁o⟩ := a₁
      obtain ⟨e₂, a₂h, a₂o⟩ := a₂
      have hvf : vf g₁ g₂ D₁.heap.length = none := by
        unfold vf
        split
        · rfl
        · exact List.getElem?_eq_none_iff.2 (by omega)
      have hag := ag _ hvf
      have hD₂L : D₂.heap.length = D₁.heap.length := by omega
      rw [a₁h, a₂h, List.getElem?_concat_length, ← hD₂L, List.getElem?_concat_length] at hag
      have he : some e₂ = some e₁ := opt_eq hag (by simp [a₁o, a₂o])
      cases he
      exact ⟨D₂', _, _, _, h₂, over_alloc o₁ rfl a₁h a₁o (clean_alloc hV o₁ hreq h),
        over_alloc o₂ ge.len.symm a₂h a₂o (clean_alloc hV o₂ hreq₂ h₂),
        geq_next ge (gstep_alloc V g₁) (gstep_alloc V g₂), sm'⟩

/-- One step of the context, not a request of a value entry, keeps the two sides related. -/
theorem ctx_step {V : Variant} (hV : V.mode = .reference) {D₁ D₂ : Cfg} {g₁ g₂ : GState}
    {F : Nat → Option Entry} (o₁ : Over D₁ g₁ F) (o₂ : Over D₂ g₂ F) (ge : GEq V g₁ g₂)
    (sm : Same D₁ D₂) {l : Option Lab} {D₁' : Cfg} (h : step V D₁ = some (l, D₁'))
    (hreq : ∀ p k, D₁.ctl = .req p (.ord k) → k ∈ g₁.ctx) :
    ∃ D₂' g₁' g₂' F', step V D₂ = some (l, D₂') ∧ Over D₁' g₁' F' ∧ Over D₂' g₂' F' ∧
      GEq V g₁' g₂' ∧ Same D₁' D₂' := by
  by_cases hT : ∃ k, k ∉ g₁.ctx ∧ D₁.touches k = true
  · obtain ⟨k, hkc, hkt⟩ := hT
    exact ctx_step_held hV o₁ o₂ ge sm h hreq hkc hkt
  · refine ctx_step_ctx hV o₁ o₂ ge sm h hreq fun k hk => ?_
    cases ht : D₁.touches k
    · rfl
    · exact absurd ⟨k, hk, ht⟩ hT

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.ctx_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.ctx_step
