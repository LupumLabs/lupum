import Minerva.Affect.OnceView

set_option autoImplicit false

/-!
# The one-shot machine: a request of a value entry is one move

A context configuration `D` lies over a game state `g` (`Over`): its heap is the game heap
with the context's own entries `F` at context labels, and the owners the context holds are of
context labels or of held labels. Then a request of a value entry runs, in `D`, exactly as the
game plays the move (`req_seg`): the body of the entry never holds an owner of a context
label, makes no cell and reads none, and never reads the frames below it, so its run in `D` is
its run in the empty context under `Cfg.patch`, `Cfg.withPriv` and `Cfg.under`
(`gok_transfer`). `start_seg` is the same for the first answer of a program.
-/

namespace Minerva.Affect.OnceEta

/-- The owners a context may hold over a game state: of context labels, of held labels, and
any cell. -/
def okC (g : GState) : Owner → Bool
  | .ord k => g.ctx.contains k || g.held.contains k
  | .fwd _ => true

/-- The entries whose environments the context owns. -/
def scC (g : GState) (k : Nat) : Bool := g.ctx.contains k

/-- `D` is a context configuration over the game state `g`, with the context's entries `F`. -/
structure Over (D : Cfg) (g : GState) (F : Nat → Option Entry) : Prop where
  dom : ∀ k, (F k).isSome → k ∈ g.ctx
  heap : D.heap = patchHeap F g.heap
  wf : GWf g
  clean : D.Clean (okC g) (scC g)

/-- Two configurations with the same registers, control, stack and cells. -/
structure Same (D₁ D₂ : Cfg) : Prop where
  regs : D₂.regs = D₁.regs
  ctl : D₂.ctl = D₁.ctl
  stack : D₂.stack = D₁.stack
  priv : D₂.priv = D₁.priv

/-! ## Value code -/

private theorem okG_ctx {ctx : List Nat} {M k : Nat} (hk : k ∈ ctx) :
    okG ctx M (.ord k) = false := by
  simp [okG, hk]

private theorem gok_lt {ctx : List Nat} {b : Cfg} (h : GOK ctx b) {k : Nat} (hk : k ∈ ctx) :
    k < b.heap.length := by
  obtain ⟨o, ho⟩ := h.dummies k hk
  exact (List.getElem?_eq_some_iff.1 ho).1

private theorem gok_not_touches {ctx : List Nat} {b : Cfg} (h : GOK ctx b) {k : Nat}
    (hk : k ∈ ctx) : b.touches k = false :=
  (h.clean _ le_rfl).not_touches (okG_ctx hk)

/-- The invariant of value code is kept by a step. -/
theorem gok_step {V : Variant} (hV : V.mode = .reference) {ctx : List Nat} {b b' : Cfg}
    {l : Option Lab} (h : GOK ctx b) (hs : step V b = some (l, b')) : GOK ctx b' := by
  have hl := step_length_le hV hs
  refine ⟨fun M hM => ?_, fwdFree_step h.ff hs, fun k hk => ?_⟩
  · refine clean_step hV (h.clean M (hl.trans hM)) (fun ha => ?_) (fun x hx => ?_)
      (fun _ _ _ _ => rfl) hs
    · have hact := step_act hV hs
      simp only [ha] at hact
      obtain ⟨e, he, -⟩ := hact
      have hM' : b.heap.length + 1 ≤ M := by simpa [he] using hM
      have hn : b.heap.length ∉ ctx := fun hc => absurd (gok_lt h hc) (lt_irrefl _)
      simp only [okG, hn, List.contains_eq_mem, decide_false, Bool.not_false, Bool.true_and,
        bne_iff_ne, ne_eq]
      omega
    · have := h.ff.ctl _ hx
      simp [Code.fwdFree] at this
  · obtain ⟨o, ho⟩ := h.dummies k hk
    obtain ⟨o', ho'⟩ := step_untouched hV hs ho (gok_not_touches h hk)
    exact ⟨o', ho'⟩

/-- A step of value code is the same step over context entries, context cells and frames. -/
theorem gok_transfer {V : Variant} (hV : V.mode = .reference) {ctx : List Nat} {b b' : Cfg}
    {l : Option Lab} (h : GOK ctx b) (F : Nat → Option Entry) (hF : ∀ k, (F k).isSome → k ∈ ctx)
    (P : List Cell) (B : List Frame) (hs : step V b = some (l, b')) :
    step V (((b.patch F).withPriv P).under B) = some (l, ((b'.patch F).withPriv P).under B) := by
  have hp := step_patch hV F b fun k hk => ⟨gok_lt h (hF k hk), gok_not_touches h (hF k hk)⟩
  rw [hs] at hp
  have hn : (b.patch F).noCell = true := by
    rw [noCell_congr (d := b) (d' := b.patch F) rfl rfl]
    exact (h.clean _ le_rfl).noCell (fun _ => rfl) h.ff
  have hw := step_withPriv hV P _ hn
  rw [hp] at hw
  exact step_under B hw

/-! ## Runs of value code -/

private theorem steps_length_le {V : Variant} (hV : V.mode = .reference) {n : Nat} {d d' : Cfg}
    {w : List Nat} (h : Steps V n d w d') : d.heap.length ≤ d'.heap.length := by
  induction h with
  | refl => exact le_rfl
  | cons hs _ ih => exact (step_length_le hV hs).trans ih

private theorem steps_gok {V : Variant} (hV : V.mode = .reference) {ctx : List Nat} {n : Nat}
    {b b' : Cfg} {w : List Nat} (h : Steps V n b w b') (hb : GOK ctx b) : GOK ctx b' := by
  induction h with
  | refl => exact hb
  | cons hs _ ih => exact ih (gok_step hV hb hs)

/-- `gok_transfer` along a run. -/
private theorem steps_transfer {V : Variant} (hV : V.mode = .reference) {ctx : List Nat}
    {n : Nat} {b b' : Cfg} {w : List Nat} (h : Steps V n b w b') (hb : GOK ctx b)
    (F : Nat → Option Entry) (hF : ∀ k, (F k).isSome → k ∈ ctx) (P : List Cell)
    (B : List Frame) :
    Steps V n (((b.patch F).withPriv P).under B) w (((b'.patch F).withPriv P).under B) := by
  induction h with
  | refl => exact Steps.refl _
  | cons hs _ ih => exact Steps.cons (gok_transfer hV hb F hF P B hs) (ih (gok_step hV hb hs))

private theorem spins_run {V : Variant} {b : Cfg} (h : Spins V b) (n : Nat) :
    ∃ w b', Steps V n b w b' := by
  induction n with
  | zero => exact ⟨[], b, Steps.refl b⟩
  | succ n ih =>
      obtain ⟨w, b', hr⟩ := ih
      obtain ⟨⟨l, b''⟩, hs⟩ := Option.ne_none_iff_exists'.1 (h n w b' hr)
      exact ⟨_, _, Steps.trans hr (Steps.one hs)⟩

/-- A run of the transformed configuration is the transform of a run, which steps on. -/
private theorem spins_transfer {V : Variant} (hV : V.mode = .reference) {ctx : List Nat}
    {b : Cfg} (h : Spins V b) (hb : GOK ctx b) (F : Nat → Option Entry)
    (hF : ∀ k, (F k).isSome → k ∈ ctx) (P : List Cell) (B : List Frame) :
    Spins V (((b.patch F).withPriv P).under B) := by
  intro n w d hd
  obtain ⟨w', b', hr⟩ := spins_run h n
  obtain ⟨-, rfl⟩ := Steps.det (steps_transfer hV hr hb F hF P B) hd
  obtain ⟨⟨l, b''⟩, hs⟩ := Option.ne_none_iff_exists'.1 (h n w' b' hr)
  rw [gok_transfer hV (steps_gok hV hr hb) F hF P B hs]
  exact Option.some_ne_none _

/-- One silent step, a run, one silent step. -/
private theorem steps_tau_tau {V : Variant} {n : Nat} {d d₁ d₂ d₃ : Cfg} {w : List Nat}
    (h₁ : step V d = some (some .tau, d₁)) (h : Steps V n d₁ w d₂)
    (h₂ : step V d₂ = some (some .tau, d₃)) : Steps V (n + 1 + 1) d w d₃ := by
  have := Steps.cons h₁ (Steps.trans h (Steps.one h₂))
  simpa [events] using this

/-! ## Returned values and game states -/

/-- The owners of a value of value code are of labels below every bound, not of the context. -/
private theorem labels_of_ok {ctx : List Nat} {N : Nat} {v : Val}
    (h : ∀ M, N ≤ M → v.ownersOk (okG ctx M) = true) : ∀ j ∈ v.labels, j < N ∧ j ∉ ctx := by
  induction v with
  | own o =>
      cases o with
      | ord i =>
          intro j hj
          simp only [Val.labels, List.mem_singleton] at hj
          subst hj
          refine ⟨?_, ?_⟩
          · by_contra hc
            have := h j (by omega)
            simp [Val.ownersOk, okG] at this
          · have := h N le_rfl
            simp only [Val.ownersOk, okG, Bool.and_eq_true, Bool.not_eq_true',
              List.contains_eq_mem, decide_eq_false_iff_not] at this
            exact this.1
      | fwd n => simp [Val.labels]
  | inl v ih => exact ih h
  | inr v ih => exact ih h
  | pair a b iha ihb =>
      intro j hj
      have h' : ∀ M, N ≤ M → a.ownersOk (okG ctx M) = true ∧ b.ownersOk (okG ctx M) = true :=
        fun M hM => by simpa [Val.ownersOk] using h M hM
      rcases List.mem_append.1 hj with hj | hj
      · exact iha (fun M hM => (h' M hM).1) j hj
      · exact ihb (fun M hM => (h' M hM).2) j hj
  | _ => simp [Val.labels]

/-- The owners of a value of value code are ordinary, of its labels. -/
private theorem ownersOk_labels {ctx : List Nat} {M : Nat} {ok : Owner → Bool} {v : Val}
    (hv : v.ownersOk (okG ctx M) = true) (h : ∀ j ∈ v.labels, ok (.ord j) = true) :
    v.ownersOk ok = true := by
  induction v with
  | own o =>
      cases o with
      | ord i => exact h i (by simp [Val.labels])
      | fwd n => simp [Val.ownersOk, okG] at hv
  | inl v ih => exact ih hv h
  | inr v ih => exact ih hv h
  | pair a b iha ihb =>
      simp only [Val.ownersOk, Bool.and_eq_true] at hv ⊢
      exact ⟨iha hv.1 fun j hj => h j (List.mem_append_left _ hj),
        ihb hv.2 fun j hj => h j (List.mem_append_right _ hj)⟩
  | _ => rfl

/-- The game state after a returned value of value code is well formed. -/
private theorem gwf_ret {g : GState} {b : Cfg} {v : Val} (hg : GWf g) (hb : GOK g.ctx b)
    (hl : g.heap.length ≤ b.heap.length) (hv : b.ctl = .val v) :
    GWf ⟨b.heap, g.ctx, v.labels ++ g.held⟩ where
  ctx := hb.dummies
  held j hj := by
    rcases List.mem_append.1 hj with hj | hj
    · refine labels_of_ok (fun M hM => ?_) j hj
      have := (hb.clean M hM).ctl
      rw [hv] at this
      exact this
    · exact ⟨(hg.held j hj).1.trans_le hl, (hg.held j hj).2⟩
  code := hb.ff.heap
  env M hM x hx u hu := by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hx
    exact (hb.clean M hM).heap j x hj rfl u hu

/-- A context configuration returning a value of value code lies over the next game state. -/
private theorem over_ret {D : Cfg} {g : GState} {F : Nat → Option Entry} {h : List Entry}
    {v : Val} (ho : Over D g F) (hw : GWf ⟨h, g.ctx, v.labels ++ g.held⟩)
    (hv : ∀ M, h.length ≤ M → v.ownersOk (okG g.ctx M) = true) :
    Over { D with heap := patchHeap F h, ctl := .val v } ⟨h, g.ctx, v.labels ++ g.held⟩ F := by
  have hok : ∀ o, okC g o = true → okC ⟨h, g.ctx, v.labels ++ g.held⟩ o = true := by
    intro o h1
    cases o with
    | ord j =>
        simp only [okC, List.contains_append, Bool.or_eq_true] at h1 ⊢
        exact h1.imp_right Or.inr
    | fwd => rfl
  have c := ho.clean.mono hok fun _ _ hj => hj
  refine ⟨ho.dom, rfl, hw, ⟨c.regs, ?_, c.stack, c.priv, ?_⟩⟩
  · exact ownersOk_labels (hv _ le_rfl) fun j hj => by simp [okC, hj]
  · intro j x hx hj u hu
    have hj' : j ∈ g.ctx := by simpa [scC] using hj
    obtain ⟨o, hho⟩ := hw.ctx j hj'
    obtain ⟨o₀, hho₀⟩ := ho.wf.ctx j hj'
    rw [patchHeap_getElem?, hho] at hx
    have hD := ho.heap ▸ (patchHeap_getElem? F g.heap j)
    rw [hho₀] at hD
    cases hF : F j with
    | none =>
        simp only [hF, Option.map_some, Option.some.injEq] at hx
        subst hx
        simp [dummy] at hu
    | some e' =>
        simp only [hF, Option.map_some, Option.some.injEq] at hx hD
        subst hx
        exact c.heap j _ hD hj u hu

private theorem patchHeap_set_free {F : Nat → Option Entry} {k : Nat} (hk : F k = none)
    (h : List Entry) (x : Entry) : patchHeap F (h.set k x) = (patchHeap F h).set k x := by
  apply List.ext_getElem?
  intro j
  rw [patchHeap_getElem?, List.getElem?_set, List.getElem?_set, patchHeap_getElem?,
    patchHeap_length]
  by_cases hj : k = j
  · subst hj
    by_cases hl : k < h.length <;> simp [hk, hl]
  · simp [hj]

private theorem patchHeap_id (h : List Entry) : patchHeap (fun _ => none) h = h := by
  apply List.ext_getElem?
  intro j
  rw [patchHeap_getElem?]
  simp

/-! ## A request of a value entry -/

/-- The step of a request of an ordinary entry. -/
private theorem step_req_ord (V : Variant) {d : Cfg} {p : Port} {k : Nat} {e : Entry}
    (hc : d.ctl = .req p (.ord k)) (he : d.heap[k]? = some e) :
    step V d = if (e.live && e.guard p) = true then
        tau { d with heap := d.heap.set k { e with live := false }, regs := .nat k :: e.env,
                     ctl := .eval (e.body p), stack := .call d.regs :: d.stack }
      else tau { d with ctl := reject (if e.live = true then 0 else 1) (.ord k) } := by
  simp only [step, hc, reqStep, he]
  by_cases hl : e.live = true <;> by_cases hg : e.guard p = true <;> simp [hl, hg]

/-- The move configuration of a request of a held label is value code. -/
private theorem gok_req {g : GState} (hg : GWf g) (p : Port) {k : Nat} (hk : k ∈ g.held) :
    GOK g.ctx ⟨g.heap, [], [], .req p (.ord k), []⟩ := by
  obtain ⟨hkl, hkc⟩ := hg.held k hk
  refine ⟨fun M hM => ⟨by simp, ?_, by simp, by simp, ?_⟩, ⟨fun c hc => ?_, by simp, hg.code⟩,
    hg.ctx⟩
  · simp only [Ctl.ownersOk, okG, List.contains_eq_mem, hkc, decide_false, Bool.not_false,
      Bool.true_and, bne_iff_ne, ne_eq]
    simp only at hM
    omega
  · exact fun j x hx _ u hu => hg.env M hM x (List.mem_of_getElem? hx) u hu
  · cases hc

/-- The body of an accepted entry of the game is value code. -/
private theorem gok_accept {g : GState} (hg : GWf g) (p : Port) {k : Nat} (hk : k ∉ g.ctx)
    {e : Entry} (he : g.heap[k]? = some e) :
    GOK g.ctx
      ⟨g.heap.set k { e with live := false }, [], .nat k :: e.env, .eval (e.body p), []⟩ := by
  have hem : e ∈ g.heap := List.mem_of_getElem? he
  have hmem : ∀ x ∈ g.heap.set k { e with live := false },
      x ∈ g.heap ∨ x = { e with live := false } := fun x hx => List.mem_or_eq_of_mem_set hx
  refine ⟨fun M hM => ⟨?_, rfl, by simp, by simp, ?_⟩, ⟨?_, by simp, ?_⟩, fun j hj => ?_⟩
  · simp only [List.length_set] at hM
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · rfl
    · exact hg.env M hM e hem u hu
  · simp only [List.length_set] at hM
    intro j x hx _ u hu
    rcases hmem x (List.mem_of_getElem? hx) with hx | rfl
    · exact hg.env M hM x hx u hu
    · exact hg.env M hM e hem u hu
  · intro c hc
    cases hc
    have := hg.code e hem
    cases p
    · exact this.1
    · exact this.2
  · intro x hx
    rcases hmem x hx with hx | rfl
    · exact hg.code x hx
    · exact hg.code e hem
  · obtain ⟨o, ho⟩ := hg.ctx j hj
    refine ⟨o, ?_⟩
    rw [List.getElem?_set_ne (by rintro rfl; exact hk hj)]
    exact ho

/-- A request of a value entry, in a context configuration, runs as the game plays it: to the
returned value over the game's next state, to the absorbing outcome, or forever. -/
theorem req_seg {V : Variant} (hV : V.mode = .reference) {D : Cfg} {g : GState}
    {F : Nat → Option Entry} {p : Port} {k : Nat} (ho : Over D g F)
    (hc : D.ctl = .req p (.ord k)) (hk : k ∉ g.ctx)
    {a : Answer} {og : Option GState} (hs : GStep V g (.req p k) a og) :
    match a, og with
    | .ret w v _ _, some g' =>
        ∃ n, 0 < n ∧ Steps V n D w { D with heap := patchHeap F g'.heap, ctl := .val v } ∧
          Over { D with heap := patchHeap F g'.heap, ctl := .val v } g' F
    | .abs w a', none => ∃ n D', Steps V n D w D' ∧ D'.ctl = .done a'
    | .div, none => Spins V D
    | _, _ => False := by
  have hl : k ∈ g.held := hs.1
  have hg := ho.wf
  obtain ⟨e, he⟩ : ∃ e, g.heap[k]? = some e :=
    ⟨_, List.getElem?_eq_getElem (hg.held k hl).1⟩
  have hFk : F k = none := by
    cases hF : F k with
    | none => rfl
    | some _ => exact absurd (ho.dom k (by simp [hF])) hk
  have hDe : D.heap[k]? = some e := by
    rw [ho.heap, patchHeap_getElem?, he]
    simp [hFk]
  have h₀ := step_req_ord V (d := ⟨g.heap, [], [], .req p (.ord k), []⟩) rfl he
  have hD := step_req_ord V hc hDe
  by_cases hacc : (e.live && e.guard p) = true
  · -- Acceptance: the body runs over the context entries, cells and frames.
    rw [if_pos hacc] at h₀ hD
    let b : Cfg :=
      ⟨g.heap.set k { e with live := false }, [], .nat k :: e.env, .eval (e.body p), []⟩
    have h₀' : step V ⟨g.heap, [], [], .req p (.ord k), []⟩ =
        some (some .tau, b.under [.call []]) := h₀
    have hD' : step V D =
        some (some .tau, ((b.patch F).withPriv D.priv).under (.call D.regs :: D.stack)) := by
      rw [hD, tau, ho.heap, ← patchHeap_set_free hFk]
      rfl
    have hb : GOK g.ctx b := gok_accept hg p hk he
    rcases stops_or_spins V b with ⟨w, b', ⟨m, hrun⟩, hhalt⟩ | hspin
    · obtain ⟨hstk, ⟨v, hv⟩ | ⟨a', ha⟩⟩ := (halt_iff V b').1 hhalt
      · have hb' := steps_gok hV hrun hb
        have hlast : step V (b'.under [.call []]) =
            some (some .tau, ⟨b'.heap, b'.priv, [], .val v, []⟩) := by
          simp [step, Cfg.under, hstk, hv, retStep, tau]
        have hgame : GStep V g (.req p k) (.ret w v b'.heap.length (obsOpen V b'.heap))
            (some ⟨b'.heap, g.ctx, v.labels ++ g.held⟩) :=
          ⟨hl, _, Outcome.ret (e := ⟨b'.heap, b'.priv, [], .val v, []⟩)
            ⟨⟨_, steps_tau_tau h₀' (Steps.under _ hrun) hlast⟩, rfl⟩ rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := GStep.det hs hgame
        have hlast' : step V (((b'.patch F).withPriv D.priv).under (.call D.regs :: D.stack)) =
            some (some .tau, { D with heap := patchHeap F b'.heap, ctl := .val v }) := by
          simp [step, Cfg.under, Cfg.withPriv, Cfg.patch, hstk, hv, retStep, tau]
        have hlen : g.heap.length ≤ b'.heap.length := by
          simpa [b] using steps_length_le hV hrun
        refine ⟨_, by omega, steps_tau_tau hD' (steps_transfer hV hrun hb F ho.dom _ _) hlast',
          over_ret ho (gwf_ret hg hb' hlen hv) fun M hM => ?_⟩
        have := (hb'.clean M hM).ctl
        rw [hv] at this
        exact this
      · have hlast : step V (b'.under [.call []]) = some (some .tau, b') := by
          obtain ⟨H, P, R, C, S⟩ := b'
          simp only at hstk ha
          subst hstk ha
          rfl
        have hgame : GStep V g (.req p k) (.abs w a') none :=
          ⟨hl, _, Outcome.abs ⟨⟨_, steps_tau_tau h₀' (Steps.under _ hrun) hlast⟩, hhalt⟩ ha, rfl⟩
        obtain ⟨rfl, rfl⟩ := GStep.det hs hgame
        exact ⟨_, _, Steps.cons hD' (steps_transfer hV hrun hb F ho.dom _ _), ha⟩
    · have hgame : GStep V g (.req p k) .div none :=
        ⟨hl, _, Outcome.div (Spins.before (Steps.one h₀') (Spins.under _ hspin)), rfl⟩
      obtain ⟨rfl, rfl⟩ := GStep.det hs hgame
      exact Spins.before (Steps.one hD') (spins_transfer hV hspin hb F ho.dom _ _)
  · -- Rejection: one step to the survivor.
    rw [if_neg hacc] at h₀ hD
    let v : Val := .inr (.pair (.nat (if e.live = true then 0 else 1)) (.own (.ord k)))
    have h₀' : step V ⟨g.heap, [], [], .req p (.ord k), []⟩ =
        some (some .tau, ⟨g.heap, [], [], .val v, []⟩) := h₀
    have hD' : step V D =
        some (some .tau, { D with heap := patchHeap F g.heap, ctl := .val v }) := by
      rw [hD, tau, ← ho.heap]
      rfl
    have hb := gok_step hV (gok_req hg p hl) h₀'
    have hgame : GStep V g (.req p k) (.ret [] v g.heap.length (obsOpen V g.heap))
        (some ⟨g.heap, g.ctx, v.labels ++ g.held⟩) :=
      ⟨hl, _, Outcome.ret ⟨⟨_, Steps.one h₀'⟩, rfl⟩ rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := GStep.det hs hgame
    exact ⟨1, Nat.one_pos, Steps.one hD',
      over_ret ho (gwf_ret hg hb le_rfl rfl) fun M hM => (hb.clean M hM).ctl⟩

/-- The closing program `seq e K` runs `e` as the game's first answer, then `K` on the
returned value over the game's first state. -/
theorem start_seg {V : Variant} (hV : V.mode = .reference) {e : Code} (he : e.fwdFree = true)
    (K : Code) {a : Answer} {og : Option GState} (hs : Start V e a og) :
    match a, og with
    | .ret w v _ _, some g =>
        ∃ n, Steps V n (init [] (.seq e K)) w ⟨g.heap, [], [v], .eval K, []⟩ ∧
          Over ⟨g.heap, [], [v], .eval K, []⟩ g (fun _ => none)
    | .abs w a', none => ∃ n D', Steps V n (init [] (.seq e K)) w D' ∧ D'.ctl = .done a'
    | .div, none => Spins V (init [] (.seq e K))
    | _, _ => False := by
  have h₀ : step V (init [] (.seq e K)) = some (some .tau, (init [] e).under [.seq K 0]) := rfl
  have hi : GOK [] (init [] e) :=
    ⟨fun _ _ => ⟨by simp [init], rfl, by simp [init], by simp [init], by simp [init]⟩,
      ⟨fun c hc => by cases hc; exact he, by simp [init], by simp [init]⟩, by simp⟩
  have hF : ∀ k, ((fun _ => none : Nat → Option Entry) k).isSome → k ∈ ([] : List Nat) := by
    simp
  rcases stops_or_spins V (init [] e) with ⟨w, b', ⟨m, hrun⟩, hhalt⟩ | hspin
  · obtain ⟨hstk, ⟨v, hv⟩ | ⟨a', ha⟩⟩ := (halt_iff V b').1 hhalt
    · have hstart : Start V e (.ret w v b'.heap.length (obsOpen V b'.heap))
          (some ⟨b'.heap, [], v.labels⟩) :=
        ⟨_, Outcome.ret ⟨⟨m, hrun⟩, hhalt⟩ hv, rfl⟩
      obtain ⟨rfl, rfl⟩ := Start.det hs hstart
      have hb' := steps_gok hV hrun hi
      have hlast : step V (((b'.patch fun _ => none).withPriv []).under [.seq K 0]) =
          some (some .tau, ⟨b'.heap, [], [v], .eval K, []⟩) := by
        simp [step, Cfg.under, Cfg.withPriv, Cfg.patch, hstk, hv, retStep, tau, patchHeap_id]
      have hv' : ∀ M, b'.heap.length ≤ M → v.ownersOk (okG [] M) = true := fun M hM => by
        have := (hb'.clean M hM).ctl
        rw [hv] at this
        exact this
      have hw : GWf ⟨b'.heap, [], v.labels⟩ := by
        have := gwf_ret (g := ⟨[], [], []⟩) ⟨by simp, by simp, by simp, by simp⟩ hb'
          (Nat.zero_le _) hv
        rwa [List.append_nil] at this
      refine ⟨_, steps_tau_tau h₀ (steps_transfer hV hrun hi _ hF [] [.seq K 0]) hlast,
        ⟨by simp, (patchHeap_id _).symm, hw, ⟨?_, rfl, by simp, by simp, ?_⟩⟩⟩
      · intro u hu
        rw [List.mem_singleton] at hu
        subst hu
        exact ownersOk_labels (hv' _ le_rfl) fun j hj => by simp [okC, hj]
      · intro j x _ hj
        simp [scC] at hj
    · have hstart : Start V e (.abs w a') none := ⟨_, Outcome.abs ⟨⟨m, hrun⟩, hhalt⟩ ha, rfl⟩
      obtain ⟨rfl, rfl⟩ := Start.det hs hstart
      exact ⟨_, _, Steps.cons h₀ (Steps.under _ hrun), ha⟩
  · have hstart : Start V e .div none := ⟨_, Outcome.div hspin, rfl⟩
    obtain ⟨rfl, rfl⟩ := Start.det hs hstart
    exact Spins.before (Steps.one h₀) (Spins.under _ hspin)

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.okC' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.okC

/-- info: 'Minerva.Affect.OnceEta.scC' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.scC

/-- info: 'Minerva.Affect.OnceEta.Over' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Over

/-- info: 'Minerva.Affect.OnceEta.Same' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Same

/-- info: 'Minerva.Affect.OnceEta.gok_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.gok_step

/-- info: 'Minerva.Affect.OnceEta.gok_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.gok_transfer

/-- info: 'Minerva.Affect.OnceEta.req_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.req_seg

/-- info: 'Minerva.Affect.OnceEta.start_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.start_seg
