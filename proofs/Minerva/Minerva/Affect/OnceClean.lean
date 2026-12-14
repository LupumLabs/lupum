import Minerva.Affect.OncePatch

set_option autoImplicit false

/-!
# The one-shot machine: owners are not forged

`Cfg.Clean ok sc d`: every owner in the registers, the control, the stack, the cells and the
environments of the entries in scope `sc` satisfies `ok`. A step keeps it (`clean_step`): the
only new owners are the label of a `make` and the cell of a `fwd`, and an accepted request
moves the environment of its entry into the registers, so that entry must be in scope. A clean
configuration does not touch an entry whose owner is not `ok` (`Cfg.Clean.not_touches`).

`Cfg.FwdFree d`: no code in the control, the stack or the heap contains `fwd`
(`fwdFree_step`). `Cfg.withPriv P` replaces the cells; a step that reads no cell commutes with
it (`Cfg.noCell`, `step_withPriv`).
-/

namespace Minerva.Affect.OnceEta

/-! ## Owners -/

/-- Every owner in the value satisfies `ok`. -/
def Val.ownersOk (ok : Owner → Bool) : Val → Bool
  | .own o => ok o
  | .inl v => v.ownersOk ok
  | .inr v => v.ownersOk ok
  | .pair a b => a.ownersOk ok && b.ownersOk ok
  | _ => true

def Frame.ownersOk (ok : Owner → Bool) : Frame → Bool
  | .seq _ _ => true
  | .call saved => saved.all fun v => v.ownersOk ok
  | .fw o => ok o

def Ctl.ownersOk (ok : Owner → Bool) : Ctl → Bool
  | .val v => v.ownersOk ok
  | .req _ o => ok o
  | _ => true

def Cell.ownersOk (ok : Owner → Bool) (c : Cell) : Bool := ok c.target && ok c.root

/-- Every owner outside the environments of the entries out of scope satisfies `ok`. -/
structure Cfg.Clean (ok : Owner → Bool) (sc : Nat → Bool) (d : Cfg) : Prop where
  regs : ∀ v ∈ d.regs, v.ownersOk ok = true
  ctl : d.ctl.ownersOk ok = true
  stack : ∀ f ∈ d.stack, f.ownersOk ok = true
  priv : ∀ c ∈ d.priv, c.ownersOk ok = true
  heap : ∀ k e, d.heap[k]? = some e → sc k = true → ∀ v ∈ e.env, v.ownersOk ok = true

private theorem val_mono {ok ok' : Owner → Bool} (h : ∀ o, ok o = true → ok' o = true)
    {v : Val} (hv : v.ownersOk ok = true) : v.ownersOk ok' = true := by
  induction v with
  | own o => exact h o hv
  | inl v ih => exact ih hv
  | inr v ih => exact ih hv
  | pair a b iha ihb =>
      simp only [Val.ownersOk, Bool.and_eq_true] at hv ⊢
      exact ⟨iha hv.1, ihb hv.2⟩
  | _ => rfl

private theorem ctl_mono {ok ok' : Owner → Bool} (h : ∀ o, ok o = true → ok' o = true)
    {t : Ctl} (ht : t.ownersOk ok = true) : t.ownersOk ok' = true := by
  cases t with
  | val v => exact val_mono h ht
  | req p o => exact h o ht
  | _ => rfl

private theorem frame_mono {ok ok' : Owner → Bool} (h : ∀ o, ok o = true → ok' o = true)
    {f : Frame} (hf : f.ownersOk ok = true) : f.ownersOk ok' = true := by
  cases f with
  | seq => rfl
  | call saved =>
      simp only [Frame.ownersOk, List.all_eq_true] at hf ⊢
      exact fun v hv => val_mono h (hf v hv)
  | fw o => exact h o hf

/-- The root of an `ok` owner is `ok`: it is the owner or the stored root of a cell. -/
private theorem root_clean {ok : Owner → Bool} {priv : List Cell}
    (hp : ∀ c ∈ priv, c.ownersOk ok = true) {o : Owner} (ho : ok o = true) :
    ok (root priv o) = true := by
  cases o with
  | ord k => exact ho
  | fwd n =>
      simp only [root]
      cases hn : priv[n]? with
      | none => exact ho
      | some c =>
          have hc := hp c (List.mem_of_getElem? hn)
          simp only [Cell.ownersOk, Bool.and_eq_true] at hc
          exact hc.2

private theorem take_clean {ok : Owner → Bool} {share : Bool} {x : Nat} {regs : List Val}
    {v : Val} {rs : List Val} (h : ∀ w ∈ regs, w.ownersOk ok = true)
    (ht : take share x regs = some (v, rs)) :
    v.ownersOk ok = true ∧ ∀ w ∈ rs, w.ownersOk ok = true := by
  unfold take at ht
  cases hx : regs[x]? with
  | none => simp [hx] at ht
  | some w =>
      simp only [hx, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      refine ⟨h _ (List.mem_of_getElem? hx), ?_⟩
      split
      · intro u hu
        rcases List.mem_or_eq_of_mem_set hu with hu | hu
        · exact h u hu
        · subst hu; rfl
      · exact h

private theorem takeMany_clean {ok : Owner → Bool} {share : Bool} :
    ∀ {xs : List Nat} {regs : List Val} {vs : List Val} {rs : List Val},
      (∀ w ∈ regs, w.ownersOk ok = true) → takeMany share xs regs = some (vs, rs) →
        (∀ w ∈ vs, w.ownersOk ok = true) ∧ ∀ w ∈ rs, w.ownersOk ok = true
  | [], regs, vs, rs, h, ht => by
      simp only [takeMany, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨fun _ hw => absurd hw List.not_mem_nil, h⟩
  | x :: xs, regs, vs, rs, h, ht => by
      simp only [takeMany] at ht
      cases h1 : take share x regs with
      | none => simp [h1] at ht
      | some q =>
          obtain ⟨v, regs'⟩ := q
          have ⟨hv, hregs'⟩ := take_clean h h1
          cases h2 : takeMany share xs regs' with
          | none => simp [h1, h2] at ht
          | some r =>
              obtain ⟨vs', rs'⟩ := r
              simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              have ⟨hvs, hrs⟩ := takeMany_clean hregs' h2
              exact ⟨List.forall_mem_cons.2 ⟨hv, hvs⟩, hrs⟩

/-- The heap clause survives replacing an entry by one with the same environment. -/
private theorem heap_set_clean {ok : Owner → Bool} {sc : Nat → Bool} {heap : List Entry}
    {j : Nat} {e e' : Entry}
    (h : ∀ k e, heap[k]? = some e → sc k = true → ∀ v ∈ e.env, v.ownersOk ok = true)
    (hj : heap[j]? = some e) (henv : e'.env = e.env) :
    ∀ k u, (heap.set j e')[k]? = some u → sc k = true → ∀ v ∈ u.env, v.ownersOk ok = true := by
  intro k u hu hk
  by_cases hjk : j = k
  · subst hjk
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hj).1, Option.some.injEq] at hu
    subst hu
    rw [henv]
    exact h j e hj hk
  · rw [List.getElem?_set_ne hjk] at hu
    exact h k u hu hk

/-- The heap clause survives appending an entry with a clean environment. -/
private theorem heap_append_clean {ok : Owner → Bool} {sc : Nat → Bool} {heap : List Entry}
    {x : Entry}
    (h : ∀ k e, heap[k]? = some e → sc k = true → ∀ v ∈ e.env, v.ownersOk ok = true)
    (hx : ∀ v ∈ x.env, v.ownersOk ok = true) :
    ∀ k u, (heap ++ [x])[k]? = some u → sc k = true → ∀ v ∈ u.env, v.ownersOk ok = true := by
  intro k u hu hk
  rw [List.getElem?_append] at hu
  split at hu
  · exact h k u hu hk
  · rw [List.getElem?_singleton] at hu
    split at hu
    · rw [← Option.some.inj hu]; exact hx
    · simp at hu

/-- Evaluation keeps a clean configuration clean. -/
private theorem clean_eval {V : Variant} (hV : V.mode = .reference) {ok : Owner → Bool}
    {sc : Nat → Bool} {heap : List Entry} {priv : List Cell} {regs : List Val}
    {stack : List Frame} {d' : Cfg} {l : Option Lab} (b : Code)
    (c : Cfg.Clean ok sc ⟨heap, priv, regs, .eval b, stack⟩)
    (hN : Cfg.act V ⟨heap, priv, regs, .eval b, stack⟩ = .alloc → ok (.ord heap.length) = true)
    (hC : ∀ x, b = .fwd x → ok (.fwd priv.length) = true)
    (h : evalStep V ⟨heap, priv, regs, .eval b, stack⟩ b = some (l, d')) : d'.Clean ok sc := by
  have keep : ∀ (ctl' : Ctl), ctl'.ownersOk ok = true →
      Cfg.Clean ok sc ⟨heap, priv, regs, ctl', stack⟩ :=
    fun ctl' hc => ⟨c.regs, hc, c.stack, c.priv, c.heap⟩
  have wrong : Cfg.Clean ok sc ⟨heap, priv, regs, .done .wrong, stack⟩ := keep _ rfl
  cases b with
  | ret x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have ⟨hv, hrs⟩ := take_clean c.regs ht
          exact ⟨hrs, hv, c.stack, c.priv, c.heap⟩
  | lit n =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ rfl
  | seq e k =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨c.regs, rfl, List.forall_mem_cons.2 ⟨rfl, c.stack⟩, c.priv, c.heap⟩
  | case x l r =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_clean c.regs ht
          cases v with
          | inl w =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨List.forall_mem_cons.2 ⟨hv, hrs⟩, rfl, c.stack, c.priv, c.heap⟩
          | inr w =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨List.forall_mem_cons.2 ⟨hv, hrs⟩, rfl, c.stack, c.priv, c.heap⟩
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | split x k =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_clean c.regs ht
          cases v with
          | pair a b =>
              simp only [Val.ownersOk, Bool.and_eq_true] at hv
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨List.forall_mem_cons.2 ⟨hv.2, List.forall_mem_cons.2 ⟨hv.1, hrs⟩⟩, rfl,
                c.stack, c.priv, c.heap⟩
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | inl x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have ⟨hv, hrs⟩ := take_clean c.regs ht
          exact ⟨hrs, hv, c.stack, c.priv, c.heap⟩
  | emit n =>
      simp only [evalStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ rfl
  | make f g cap fOk dOk =>
      simp only [evalStep] at h
      cases ht : takeMany V.share cap regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨env, rs⟩ := q
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          have ⟨henv, hrs⟩ := takeMany_clean c.regs ht
          have hl : ok (.ord heap.length) = true := hN (by simp [Cfg.act, ht])
          exact ⟨hrs, hl, c.stack, c.priv, heap_append_clean c.heap henv⟩
  | fwd x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_clean c.regs ht
          cases v with
          | own o =>
              simp only [ht, tau, fwdHeap, hV, reduceCtorEq, if_false, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              refine ⟨hrs, hC x rfl, c.stack, fun cl hcl => ?_, c.heap⟩
              rcases List.mem_append.1 hcl with hcl | hcl
              · exact c.priv cl hcl
              · rw [List.mem_singleton.1 hcl]
                simp only [Cell.ownersOk, newCell, Bool.and_eq_true]
                exact ⟨hv, root_clean c.priv hv⟩
          | _ =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨hrs, hv, c.stack, c.priv, c.heap⟩
  | req p x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          have ⟨hv, hrs⟩ := take_clean c.regs ht
          cases v with
          | own o =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨hrs, hv, c.stack, c.priv, c.heap⟩
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | close x =>
      simp only [evalStep] at h
      split at h
      · split at h
        · rename_i e hk
          simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨c.regs, rfl, c.stack, c.priv, heap_set_clean c.heap hk rfl⟩
        · simp [toWrong, tau] at h; exact h.2 ▸ wrong
      · simp [toWrong, tau] at h; exact h.2 ▸ wrong
  | gen x =>
      simp only [evalStep] at h
      repeat' split at h
      all_goals first
        | (simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨-, rfl⟩ := h
           exact keep _ rfl)
        | (simp [toWrong, tau] at h; exact h.2 ▸ wrong)
  | rekey x =>
      simp only [evalStep] at h
      split at h
      · split at h
        · split at h
          · rename_i e hk
            simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact ⟨c.regs, rfl, c.stack, c.priv, heap_set_clean c.heap hk rfl⟩
          · simp [toWrong, tau] at h; exact h.2 ▸ wrong
        · simp [toWrong, tau] at h; exact h.2 ▸ wrong
      · simp [toWrong, tau] at h; exact h.2 ▸ wrong
  | refuse =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ rfl
  | fault fp =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ rfl
  | loop =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact c

/-- A step keeps a clean configuration clean. `hN`: the label of a `make` is `ok`. `hC`: the
cell of a `fwd` is `ok`. `hA`: an accepted entry is in scope. -/
theorem clean_step {V : Variant} (hV : V.mode = .reference) {ok : Owner → Bool} {sc : Nat → Bool}
    {d d' : Cfg} {l : Option Lab} (c : d.Clean ok sc)
    (hN : d.act V = .alloc → ok (.ord d.heap.length) = true)
    (hC : ∀ x, d.ctl = .eval (.fwd x) → ok (.fwd d.priv.length) = true)
    (hA : ∀ p k, d.ctl = .req p (.ord k) → accepts d.heap p (.ord k) = true → sc k = true)
    (h : step V d = some (l, d')) : d'.Clean ok sc := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  have tail : ∀ {f : Frame} {s : List Frame}, stack = f :: s → ∀ g ∈ s, g.ownersOk ok = true :=
    fun hs g hg => c.stack g (hs ▸ List.mem_cons_of_mem _ hg)
  cases ctl with
  | eval b => exact clean_eval hV b c hN (fun x hx => hC x (by rw [hx])) h
  | val v =>
      have hv : v.ownersOk ok = true := c.ctl
      cases hs : stack with
      | nil => simp [step, retStep, hs] at h
      | cons f s =>
          have hf : f.ownersOk ok = true := c.stack f (hs ▸ List.mem_cons_self)
          cases f with
          | seq k n =>
              simp only [step, retStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨List.forall_mem_cons.2 ⟨hv, fun w hw => c.regs w (List.mem_of_mem_drop hw)⟩,
                rfl, tail hs, c.priv, c.heap⟩
          | call saved =>
              simp only [step, retStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              simp only [Frame.ownersOk, List.all_eq_true] at hf
              exact ⟨hf, hv, tail hs, c.priv, c.heap⟩
          | fw o =>
              simp only [step, retStep, hs, admin, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨c.regs, hv, tail hs, c.priv, c.heap⟩
  | done a =>
      cases hs : stack with
      | nil => simp [step, abortStep, hs] at h
      | cons f s =>
          cases f with
          | seq k n =>
              simp only [step, abortStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨c.regs, rfl, tail hs, c.priv, c.heap⟩
          | call saved =>
              simp only [step, abortStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨c.regs, rfl, tail hs, c.priv, c.heap⟩
          | fw o =>
              simp only [step, abortStep, hs, admin, unwindHeap, hV, reduceCtorEq, if_false,
                Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨c.regs, rfl, tail hs, c.priv, c.heap⟩
  | req p o =>
      have keep : ∀ (ctl' : Ctl), ctl'.ownersOk ok = true →
          Cfg.Clean ok sc ⟨heap, priv, regs, ctl', stack⟩ :=
        fun ctl' hc => ⟨c.regs, hc, c.stack, c.priv, c.heap⟩
      have ho : ok o = true := c.ctl
      cases o with
      | ord k =>
          simp only [step, reqStep] at h
          cases hk : heap[k]? with
          | none =>
              simp only [hk, toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ rfl
          | some e =>
              simp only [hk] at h
              split at h
              · split at h
                · rename_i hl hg
                  simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  have hsc : sc k = true := hA p k rfl (by simp [accepts, hk, hl, hg])
                  refine ⟨List.forall_mem_cons.2 ⟨rfl, c.heap k e hk hsc⟩, rfl,
                    List.forall_mem_cons.2 ⟨?_, c.stack⟩, c.priv, heap_set_clean c.heap hk rfl⟩
                  simp only [Frame.ownersOk, List.all_eq_true]
                  exact c.regs
                · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  exact keep _ (by simp [reject, Ctl.ownersOk, Val.ownersOk, ho])
              · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                exact keep _ (by simp [reject, Ctl.ownersOk, Val.ownersOk, ho])
      | fwd n =>
          simp only [step, reqStep] at h
          cases hn : priv[n]? with
          | none =>
              simp only [hn, toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ rfl
          | some cl =>
              simp only [hn, cellStep, hV, admin, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              have hc := c.priv cl (List.mem_of_getElem? hn)
              simp only [Cell.ownersOk, Bool.and_eq_true] at hc
              exact ⟨c.regs, hc.1, List.forall_mem_cons.2 ⟨ho, c.stack⟩, c.priv, c.heap⟩

/-- A clean configuration does not touch an entry whose owner is not `ok`. -/
theorem Cfg.Clean.not_touches {ok : Owner → Bool} {sc : Nat → Bool} {d : Cfg}
    (c : d.Clean ok sc) {k : Nat} (hk : ok (.ord k) = false) : d.touches k = false := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  unfold Cfg.touches
  cases ctl with
  | req p o =>
      cases o with
      | ord j =>
          simp only [beq_eq_false_iff_ne, ne_eq]
          rintro rfl
          have hj : ok (.ord j) = true := c.ctl
          simp [hj] at hk
      | fwd n => rfl
  | eval b =>
      cases b with
      | gen x | rekey x | fwd x =>
          dsimp only
          cases hx : regs[x]? with
          | none => rfl
          | some v =>
              cases v with
              | own o =>
                  have hr := root_clean c.priv (c.regs _ (List.mem_of_getElem? hx) :
                    ok o = true)
                  simp only [beq_eq_false_iff_ne, ne_eq]
                  intro he
                  simp [he, hk] at hr
              | _ => rfl
      | _ => rfl
  | _ => rfl

/-- Weakening. -/
theorem Cfg.Clean.mono {ok ok' : Owner → Bool} {sc sc' : Nat → Bool} {d : Cfg}
    (c : d.Clean ok sc) (hok : ∀ o, ok o = true → ok' o = true)
    (hsc : ∀ k, k < d.heap.length → sc' k = true → sc k = true) : d.Clean ok' sc' := by
  refine ⟨fun v hv => val_mono hok (c.regs v hv), ctl_mono hok c.ctl,
    fun f hf => frame_mono hok (c.stack f hf), fun cl hcl => ?_, fun k e hk hs v hv => ?_⟩
  · have hc := c.priv cl hcl
    simp only [Cell.ownersOk, Bool.and_eq_true] at hc ⊢
    exact ⟨hok _ hc.1, hok _ hc.2⟩
  · exact val_mono hok (c.heap k e hk (hsc k (List.getElem?_eq_some_iff.1 hk).1 hs) v hv)

theorem Val.ownersOk_mono {ok ok' : Owner → Bool} (h : ∀ o, ok o = true → ok' o = true)
    {v : Val} (hv : v.ownersOk ok = true) : v.ownersOk ok' = true := by
  exact val_mono h hv

/-! ## Code without `fwd` -/

/-- No `fwd` in the code. -/
def Code.fwdFree : Code → Bool
  | .seq e k => e.fwdFree && k.fwdFree
  | .case _ l r => l.fwdFree && r.fwdFree
  | .split _ k => k.fwdFree
  | .make f d _ _ _ => f.fwdFree && d.fwdFree
  | .fwd _ => false
  | _ => true

/-- No `fwd` in the control, the stack or the heap. -/
structure Cfg.FwdFree (d : Cfg) : Prop where
  ctl : ∀ c, d.ctl = .eval c → c.fwdFree = true
  stack : ∀ k n, Frame.seq k n ∈ d.stack → k.fwdFree = true
  heap : ∀ e ∈ d.heap, e.force.fwdFree = true ∧ e.discard.fwdFree = true

private theorem set_all {α : Type} {P : α → Prop} {l : List α} {k : Nat} {a : α}
    (h : ∀ x ∈ l, P x) (ha : P a) : ∀ x ∈ l.set k a, P x := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact h x hx
  · exact ha

/-- Evaluation keeps code free of `fwd`. -/
private theorem fwdFree_eval {V : Variant} {heap : List Entry} {priv : List Cell}
    {regs : List Val} {stack : List Frame} {d' : Cfg} {l : Option Lab} (b : Code)
    (c : Cfg.FwdFree ⟨heap, priv, regs, .eval b, stack⟩)
    (h : evalStep V ⟨heap, priv, regs, .eval b, stack⟩ b = some (l, d')) : d'.FwdFree := by
  have hb : b.fwdFree = true := c.ctl b rfl
  have keep : ∀ (priv' : List Cell) (regs' : List Val) (ctl' : Ctl),
      (∀ c, ctl' = .eval c → c.fwdFree = true) → Cfg.FwdFree ⟨heap, priv', regs', ctl', stack⟩ :=
    fun _ _ _ hc => ⟨hc, c.stack, c.heap⟩
  have wrong : Cfg.FwdFree ⟨heap, priv, regs, .done .wrong, stack⟩ :=
    keep _ _ _ fun _ h => by cases h
  cases b with
  | ret x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact keep _ _ _ fun _ h => by cases h
  | lit n =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ _ _ fun _ h => by cases h
  | seq e k =>
      simp only [Code.fwdFree, Bool.and_eq_true] at hb
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨fun c' hc' => by cases hc'; exact hb.1, fun k' n' hk' => ?_, c.heap⟩
      rcases List.mem_cons.1 hk' with hk' | hk'
      · cases hk'; exact hb.2
      · exact c.stack k' n' hk'
  | case x l r =>
      simp only [Code.fwdFree, Bool.and_eq_true] at hb
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v with
          | inl w =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ _ _ fun _ h => by cases h; exact hb.1
          | inr w =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ _ _ fun _ h => by cases h; exact hb.2
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | split x k =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v with
          | pair a b =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ _ _ fun _ h => by cases h; exact hb
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | inl x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact keep _ _ _ fun _ h => by cases h
  | emit n =>
      simp only [evalStep, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ _ _ fun _ h => by cases h
  | make f g cap fOk dOk =>
      simp only [Code.fwdFree, Bool.and_eq_true] at hb
      simp only [evalStep] at h
      cases ht : takeMany V.share cap regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          refine ⟨(fun _ h => by cases h),c.stack, fun e he => ?_⟩
          rcases List.mem_append.1 he with he | he
          · exact c.heap e he
          · rw [List.mem_singleton.1 he]; exact hb
  | fwd x => simp [Code.fwdFree] at hb
  | req p x =>
      simp only [evalStep] at h
      cases ht : take V.share x regs with
      | none => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v with
          | own o =>
              simp only [ht, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact keep _ _ _ fun _ h => by cases h
          | _ => simp [ht, toWrong, tau] at h; exact h.2 ▸ wrong
  | close x =>
      simp only [evalStep] at h
      split at h
      · split at h
        · rename_i e hk
          simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨(fun _ h => by cases h),c.stack,
            set_all c.heap (c.heap e (List.mem_of_getElem? hk))⟩
        · simp [toWrong, tau] at h; exact h.2 ▸ wrong
      · simp [toWrong, tau] at h; exact h.2 ▸ wrong
  | gen x =>
      simp only [evalStep] at h
      repeat' split at h
      all_goals first
        | (simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨-, rfl⟩ := h
           exact keep _ _ _ fun _ h => by cases h)
        | (simp [toWrong, tau] at h; exact h.2 ▸ wrong)
  | rekey x =>
      simp only [evalStep] at h
      split at h
      · split at h
        · split at h
          · rename_i e hk
            simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact ⟨(fun _ h => by cases h),c.stack,
              set_all c.heap (c.heap e (List.mem_of_getElem? hk))⟩
          · simp [toWrong, tau] at h; exact h.2 ▸ wrong
        · simp [toWrong, tau] at h; exact h.2 ▸ wrong
      · simp [toWrong, tau] at h; exact h.2 ▸ wrong
  | refuse =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ _ _ fun _ h => by cases h
  | fault fp =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact keep _ _ _ fun _ h => by cases h
  | loop =>
      simp only [evalStep, tau, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact c

/-- `rollback` revives an entry; the code stays. -/
private theorem unwindHeap_fwdFree (V : Variant) (d : Cfg) (a : Abs) (o : Owner)
    (h : ∀ e ∈ d.heap, e.force.fwdFree = true ∧ e.discard.fwdFree = true) :
    ∀ e ∈ unwindHeap V d a o, e.force.fwdFree = true ∧ e.discard.fwdFree = true := by
  unfold unwindHeap
  split
  · split
    · split
      · exact h
      · split
        · rename_i e he
          exact set_all h (h e (List.mem_of_getElem? he))
        · exact h
    · exact h
  · exact h

/-- A request at a cell moves no code. -/
private theorem cellStep_fwdFree (V : Variant) (d : Cfg) (p : Port) (n : Nat) (cl : Cell)
    {l : Option Lab} {d' : Cfg} (c : d.FwdFree) (h : cellStep V d p n cl = some (l, d')) :
    d'.FwdFree := by
  have hs : ∀ k m, Frame.seq k m ∈ Frame.fw (.fwd n) :: d.stack → k.fwdFree = true := by
    intro k m hk
    rcases List.mem_cons.1 hk with hk | hk
    · cases hk
    · exact c.stack k m hk
  simp only [cellStep] at h
  split at h <;> (try split at h) <;>
    simp only [admin, tau, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨-, rfl⟩ := h <;>
    first
      | exact ⟨(fun _ h => by cases h),hs, c.heap⟩
      | exact ⟨(fun _ h => by cases h),c.stack, c.heap⟩

theorem fwdFree_step {V : Variant} {d d' : Cfg} {l : Option Lab} (c : d.FwdFree)
    (h : step V d = some (l, d')) : d'.FwdFree := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  have tail : ∀ {f : Frame} {s : List Frame}, stack = f :: s →
      ∀ k n, Frame.seq k n ∈ s → k.fwdFree = true :=
    fun hs k n hk => c.stack k n (hs ▸ List.mem_cons_of_mem _ hk)
  cases ctl with
  | eval b => exact fwdFree_eval b c h
  | val v =>
      cases hs : stack with
      | nil => simp [step, retStep, hs] at h
      | cons f s =>
          cases f with
          | seq k n =>
              simp only [step, retStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨fun c' hc' => by cases hc'; exact c.stack k n (hs ▸ List.mem_cons_self),
                tail hs, c.heap⟩
          | call saved =>
              simp only [step, retStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨(fun _ h => by cases h),tail hs, c.heap⟩
          | fw o =>
              simp only [step, retStep, hs, admin, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨(fun _ h => by cases h),tail hs, c.heap⟩
  | done a =>
      cases hs : stack with
      | nil => simp [step, abortStep, hs] at h
      | cons f s =>
          cases f with
          | seq k n =>
              simp only [step, abortStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨(fun _ h => by cases h),tail hs, c.heap⟩
          | call saved =>
              simp only [step, abortStep, hs, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨(fun _ h => by cases h),tail hs, c.heap⟩
          | fw o =>
              simp only [step, abortStep, hs, admin, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨(fun _ h => by cases h),tail hs, unwindHeap_fwdFree V _ a o c.heap⟩
  | req p o =>
      cases o with
      | ord k =>
          simp only [step, reqStep] at h
          cases hk : heap[k]? with
          | none =>
              simp only [hk, toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨(fun _ h => by cases h),c.stack, c.heap⟩
          | some e =>
              simp only [hk] at h
              have he := c.heap e (List.mem_of_getElem? hk)
              split at h
              · split at h
                · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  refine ⟨fun c' hc' => ?_, fun k' n' hk' => ?_, set_all c.heap he⟩
                  · cases hc'
                    cases p with
                    | force => exact he.1
                    | discard => exact he.2
                  · rcases List.mem_cons.1 hk' with hk' | hk'
                    · cases hk'
                    · exact c.stack k' n' hk'
                · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  exact ⟨(fun _ h => by cases h),c.stack, c.heap⟩
              · simp only [tau, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                exact ⟨(fun _ h => by cases h),c.stack, c.heap⟩
      | fwd n =>
          simp only [step, reqStep] at h
          cases hn : priv[n]? with
          | none =>
              simp only [hn, toWrong, tau, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact ⟨(fun _ h => by cases h),c.stack, c.heap⟩
          | some cl =>
              simp only [hn] at h
              exact cellStep_fwdFree V _ p n cl c h

/-! ## Cells -/

/-- Replace the cells. -/
def Cfg.withPriv (P : List Cell) (d : Cfg) : Cfg := { d with priv := P }

/-- The step of `d` reads no cell and makes none. -/
def Cfg.noCell (d : Cfg) : Bool :=
  match d.ctl with
  | .req _ (.fwd _) => false
  | .eval (.fwd _) => false
  | .eval (.gen x) | .eval (.rekey x) =>
      match d.regs[x]? with
      | some (.own (.fwd _)) => false
      | _ => true
  | _ => true

/-- Evaluation that reads no cell commutes with replacing the cells. -/
private theorem evalStep_withPriv {V : Variant} (P : List Cell) {heap : List Entry}
    {priv : List Cell} {regs : List Val} {stack : List Frame} (b : Code)
    (h : Cfg.noCell ⟨heap, priv, regs, .eval b, stack⟩ = true) :
    evalStep V ⟨heap, P, regs, .eval b, stack⟩ b =
      (evalStep V ⟨heap, priv, regs, .eval b, stack⟩ b).map (Prod.map id (Cfg.withPriv P)) := by
  cases b with
  | ret x => simp only [evalStep]; cases take V.share x regs <;> rfl
  | lit n => rfl
  | seq e b => rfl
  | case x l r =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => rfl
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> rfl
  | split x b =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => rfl
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> rfl
  | inl x => simp only [evalStep]; cases take V.share x regs <;> rfl
  | emit n => rfl
  | make f g cap fOk dOk => simp only [evalStep]; cases takeMany V.share cap regs <;> rfl
  | fwd x => simp [Cfg.noCell] at h
  | req q x =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => rfl
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> rfl
  | close x =>
      simp only [evalStep]
      cases regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | nat k => dsimp only; cases heap[k]? <;> rfl
          | _ => rfl
  | gen x =>
      simp only [evalStep]
      cases hx : regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              cases o with
              | ord k => simp only [root]; cases heap[k]? <;> rfl
              | fwd n => simp [Cfg.noCell, hx] at h
          | _ => rfl
  | rekey x =>
      simp only [evalStep]
      cases hx : regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              cases o with
              | ord k => simp only [root]; cases heap[k]? <;> rfl
              | fwd n => simp [Cfg.noCell, hx] at h
          | _ => rfl
  | refuse => rfl
  | fault fp => rfl
  | loop => rfl

/-- In reference mode a step that reads no cell commutes with replacing the cells. -/
theorem step_withPriv {V : Variant} (hV : V.mode = .reference) (P : List Cell) (d : Cfg)
    (h : d.noCell = true) :
    step V (d.withPriv P) = (step V d).map (Prod.map id (Cfg.withPriv P)) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  show step V ⟨heap, P, regs, ctl, stack⟩ = _
  cases ctl with
  | eval b => exact evalStep_withPriv P b h
  | val v =>
      cases stack with
      | nil => rfl
      | cons f s => cases f <;> rfl
  | done a =>
      cases stack with
      | nil => rfl
      | cons f s =>
          cases f with
          | seq => rfl
          | call => rfl
          | fw o => simp [step, abortStep, admin, unwindHeap, hV, Cfg.withPriv]
  | req p o =>
      cases o with
      | ord k =>
          simp only [step, reqStep]
          cases heap[k]? with
          | none => rfl
          | some e =>
              simp only
              cases e.live <;> cases e.guard p <;> rfl
      | fwd n => simp [Cfg.noCell] at h

/-- A configuration without `fwd` code whose owners are ordinary reads no cell. -/
theorem Cfg.Clean.noCell {ok : Owner → Bool} {sc : Nat → Bool} {d : Cfg} (c : d.Clean ok sc)
    (hok : ∀ n, ok (.fwd n) = false) (hf : d.FwdFree) : d.noCell = true := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  unfold Cfg.noCell
  cases ctl with
  | req p o =>
      cases o with
      | fwd n =>
          have h1 : ok (.fwd n) = true := c.ctl
          simp [hok] at h1
      | ord k => rfl
  | eval b =>
      cases b with
      | fwd x =>
          have h1 := hf.ctl _ rfl
          simp [Code.fwdFree] at h1
      | gen x | rekey x =>
          dsimp only
          cases hx : regs[x]? with
          | none => rfl
          | some v =>
              cases v with
              | own o =>
                  cases o with
                  | fwd n =>
                      have h1 : ok (.fwd n) = true := c.regs _ (List.mem_of_getElem? hx)
                      simp [hok] at h1
                  | ord k => rfl
              | _ => rfl
      | _ => rfl
  | _ => rfl

/-- `noCell` and `touches` on a configuration with ordinary owners do not depend on the cells
or the heap. -/
theorem noCell_congr {d d' : Cfg} (hc : d'.ctl = d.ctl) (hr : d'.regs = d.regs) :
    d'.noCell = d.noCell := by
  simp only [Cfg.noCell, hc, hr]

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.Val.ownersOk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Val.ownersOk

/-- info: 'Minerva.Affect.OnceEta.Frame.ownersOk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Frame.ownersOk

/-- info: 'Minerva.Affect.OnceEta.Ctl.ownersOk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Ctl.ownersOk

/-- info: 'Minerva.Affect.OnceEta.Cell.ownersOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cell.ownersOk

/-- info: 'Minerva.Affect.OnceEta.Cfg.Clean' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.Clean

/-- info: 'Minerva.Affect.OnceEta.clean_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.clean_step

/-- info: 'Minerva.Affect.OnceEta.Cfg.Clean.not_touches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.Clean.not_touches

/-- info: 'Minerva.Affect.OnceEta.Cfg.Clean.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.Clean.mono

/-- info: 'Minerva.Affect.OnceEta.Val.ownersOk_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Val.ownersOk_mono

/-- info: 'Minerva.Affect.OnceEta.Code.fwdFree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Code.fwdFree

/-- info: 'Minerva.Affect.OnceEta.Cfg.FwdFree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.FwdFree

/-- info: 'Minerva.Affect.OnceEta.fwdFree_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.fwdFree_step

/-- info: 'Minerva.Affect.OnceEta.Cfg.withPriv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.withPriv

/-- info: 'Minerva.Affect.OnceEta.Cfg.noCell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.noCell

/-- info: 'Minerva.Affect.OnceEta.step_withPriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_withPriv

/-- info: 'Minerva.Affect.OnceEta.Cfg.Clean.noCell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.Clean.noCell

/-- info: 'Minerva.Affect.OnceEta.noCell_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.noCell_congr
