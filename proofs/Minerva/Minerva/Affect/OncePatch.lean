import Minerva.Affect.OnceEta

set_option autoImplicit false

/-!
# The one-shot machine: a step reads an entry only through an owner

`Cfg.patch f` replaces every entry `k` with `f k = some e'` by `e'`, keeping the open bit.
In reference mode a step commutes with it unless the step touches a patched entry
(`step_patch`): a step reads the generation, the live bit, the guards, the bodies and the
environment of entry `k` only through an owner of `k` (`Cfg.touches`): a request of `k`, or
`gen`, `rekey` or `fwd` of a register whose owner has root `k`. The open bit is read by label
(`close`, `fault`), so the patch keeps it.

`Cfg.act` classifies the heap effect of a step from the control, the registers, the cells and
the heap length: nothing, one appended open entry, one open bit cleared, or a change of one
touched entry that keeps its open bit (`step_act`).
-/

namespace Minerva.Affect.OnceEta

/-- Replace entry `k` by `e'` when `f k = some e'`, keeping its open bit. -/
def patchHeap (f : Nat → Option Entry) (h : List Entry) : List Entry :=
  h.mapIdx fun k e =>
    match f k with
    | some e' => { e' with isOpen := e.isOpen }
    | none => e

/-- `patchHeap` on the heap of a configuration. -/
def Cfg.patch (f : Nat → Option Entry) (d : Cfg) : Cfg := { d with heap := patchHeap f d.heap }

/-- The step of `d` reads or writes entry `k` through an owner (reference mode). -/
def Cfg.touches (d : Cfg) (k : Nat) : Bool :=
  match d.ctl with
  | .req _ (.ord j) => j == k
  | .eval (.gen x) | .eval (.rekey x) | .eval (.fwd x) =>
      match d.regs[x]? with
      | some (.own o) => root d.priv o == .ord k
      | _ => false
  | _ => false

/-- The heap effect of a step. -/
inductive Act where
  | none
  | alloc
  | close (k : Nat)
  | touch (k : Nat)
  deriving DecidableEq, Repr

/-- The heap effect of the step of `d`, read from the control, the registers, the cells and
the heap length. -/
def Cfg.act (V : Variant) (d : Cfg) : Act :=
  match d.ctl with
  | .eval (.make _ _ cap _ _) => if (takeMany V.share cap d.regs).isSome then .alloc else .none
  | .eval (.close x) =>
      match d.regs[x]? with
      | some (.nat k) => if k < d.heap.length then .close k else .none
      | _ => .none
  | .eval (.gen x) | .eval (.rekey x) | .eval (.fwd x) =>
      match d.regs[x]? with
      | some (.own o) =>
          match root d.priv o with
          | .ord k => .touch k
          | .fwd _ => .none
      | _ => .none
  | .req _ (.ord k) => .touch k
  | _ => .none

theorem patchHeap_length (f : Nat → Option Entry) (h : List Entry) :
    (patchHeap f h).length = h.length := by
  simp [patchHeap]

theorem patchHeap_getElem? (f : Nat → Option Entry) (h : List Entry) (k : Nat) :
    (patchHeap f h)[k]? = (h[k]?).map fun e =>
      match f k with
      | some e' => { e' with isOpen := e.isOpen }
      | none => e := by
  simp [patchHeap, List.getElem?_mapIdx]

/-! ## The patch on one entry -/

/-- The entry update of `patchHeap` at index `k`. -/
private def pe (f : Nat → Option Entry) (k : Nat) (e : Entry) : Entry :=
  match f k with
  | some e' => { e' with isOpen := e.isOpen }
  | none => e

private theorem patch_eq (f : Nat → Option Entry) :
    Cfg.patch f = fun d => { d with heap := patchHeap f d.heap } := rfl

private theorem getElem?_patch (f : Nat → Option Entry) (h : List Entry) (k : Nat) :
    (patchHeap f h)[k]? = h[k]?.map (pe f k) := patchHeap_getElem? f h k

private theorem pe_none {f : Nat → Option Entry} {k : Nat} (hk : f k = none) (e : Entry) :
    pe f k e = e := by
  simp [pe, hk]

private theorem pe_isOpen (f : Nat → Option Entry) (k : Nat) (e : Entry) :
    (pe f k e).isOpen = e.isOpen := by
  unfold pe; split <;> rfl

private theorem pe_setOpen (f : Nat → Option Entry) (k : Nat) (e : Entry) (b : Bool) :
    pe f k { e with isOpen := b } = { pe f k e with isOpen := b } := by
  unfold pe; split <;> rfl

private theorem getElem?_patch_none {f : Nat → Option Entry} {k : Nat} (hk : f k = none)
    (h : List Entry) : (patchHeap f h)[k]? = h[k]? := by
  rw [getElem?_patch]; cases h[k]? <;> simp [pe_none hk]

private theorem patchHeap_set (f : Nat → Option Entry) (h : List Entry) (j : Nat) (x : Entry) :
    patchHeap f (h.set j x) = (patchHeap f h).set j (pe f j x) := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_patch, List.getElem?_set, List.getElem?_set, getElem?_patch, patchHeap_length]
  by_cases hji : j = i
  · subst hji; split <;> simp
  · simp [hji]

private theorem patchHeap_append {f : Nat → Option Entry} {h : List Entry}
    (hl : f h.length = none) (x : Entry) : patchHeap f (h ++ [x]) = patchHeap f h ++ [x] := by
  simp [patchHeap, List.mapIdx_append, hl]

private theorem openKeys_patch (f : Nat → Option Entry) (h : List Entry) :
    openKeys (patchHeap f h) = openKeys h := by
  unfold openKeys
  rw [patchHeap_length]
  apply List.filter_congr
  intro j _
  rw [getElem?_patch]
  cases h[j]? with
  | none => rfl
  | some e => simp [pe_isOpen]

private theorem genAt_patch {f : Nat → Option Entry} (heap : List Entry) (priv : List Cell)
    (o : Owner) (h : ∀ j, root priv o = .ord j → f j = none) :
    genAt (patchHeap f heap) priv o = genAt heap priv o := by
  unfold genAt
  split
  · rename_i j hj
    rw [getElem?_patch_none (h j hj)]
  · rfl

/-! ## The touched entry -/

/-- The touched entry is the one `act` names. -/
theorem touches_iff_act (V : Variant) (d : Cfg) (k : Nat) :
    d.touches k = true ↔ d.act V = .touch k := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval c =>
      cases c <;> simp only [Cfg.touches, Cfg.act] <;> (repeat' split) <;> simp_all
  | req p o => cases o <;> simp [Cfg.touches, Cfg.act]
  | _ => simp [Cfg.touches, Cfg.act]

/-- `act` reads the control, the registers, the cells and the heap length only. -/
theorem act_congr (V : Variant) {d d' : Cfg} (hc : d'.ctl = d.ctl) (hr : d'.regs = d.regs)
    (hp : d'.priv = d.priv) (hl : d'.heap.length = d.heap.length) : d'.act V = d.act V := by
  unfold Cfg.act
  rw [hc, hr, hp, hl]

private theorem evalStep_patch {V : Variant} (hV : V.mode = .reference) (f : Nat → Option Entry)
    (d : Cfg) (b : Code) (hc : d.ctl = .eval b) (hl : f d.heap.length = none)
    (hn : ∀ k, d.touches k = true → f k = none) :
    evalStep V (d.patch f) b = (evalStep V d b).map (Prod.map id (Cfg.patch f)) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at hc hl
  subst hc
  rw [patch_eq]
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
  | make c₁ c₂ cap fOk dOk =>
      simp only [evalStep]
      cases takeMany V.share cap regs with
      | none => rfl
      | some q => simp [tau, patchHeap_append hl, patchHeap_length]
  | fwd x =>
      simp only [evalStep]
      cases hx : regs[x]? with
      | none => simp [take, hx, toWrong, tau]
      | some v =>
          cases v with
          | own o =>
              have hr : ∀ j, root priv o = .ord j → f j = none := fun j hj =>
                hn j (by simp [Cfg.touches, hx, hj])
              simp [take, hx, tau, fwdHeap, hV, newCell, genAt_patch heap priv o hr]
          | _ => simp [take, hx, tau]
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
          | nat j =>
              simp only [getElem?_patch]
              cases heap[j]? with
              | none => rfl
              | some e => simp [tau, patchHeap_set, pe_setOpen]
          | _ => rfl
  | gen x =>
      simp only [evalStep]
      cases hx : regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              simp only
              cases hr : root priv o with
              | fwd => rfl
              | ord j =>
                  have hj : f j = none := hn j (by simp [Cfg.touches, hx, hr])
                  simp only [getElem?_patch_none hj]
                  cases heap[j]? <;> rfl
          | _ => rfl
  | rekey x =>
      simp only [evalStep]
      cases hx : regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              simp only
              cases hr : root priv o with
              | fwd => rfl
              | ord j =>
                  have hj : f j = none := hn j (by simp [Cfg.touches, hx, hr])
                  simp only [getElem?_patch_none hj]
                  cases heap[j]? with
                  | none => rfl
                  | some e => simp [tau, patchHeap_set, pe_none hj]
          | _ => rfl
  | refuse => rfl
  | fault fp => simp [evalStep, tau, openKeys_patch]
  | loop => rfl

/-- In reference mode a step commutes with a patch of entries it does not touch. The bound
keeps a patched label from being the next allocation. -/
theorem step_patch {V : Variant} (hV : V.mode = .reference) (f : Nat → Option Entry) (d : Cfg)
    (hf : ∀ k, (f k).isSome → k < d.heap.length ∧ d.touches k = false) :
    step V (d.patch f) = (step V d).map (Prod.map id (Cfg.patch f)) := by
  have hn : ∀ k, d.touches k = true → f k = none := by
    intro k hk
    cases hfk : f k with
    | none => rfl
    | some e => have := (hf k (by simp [hfk])).2; simp [hk] at this
  have hl : f d.heap.length = none := by
    cases hfk : f d.heap.length with
    | none => rfl
    | some e => have := (hf d.heap.length (by simp [hfk])).1; omega
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval b => exact evalStep_patch hV f _ b rfl hl hn
  | val v =>
      rw [patch_eq]
      cases stack with
      | nil => rfl
      | cons fr s => cases fr <;> rfl
  | done a =>
      rw [patch_eq]
      cases stack with
      | nil => rfl
      | cons fr s =>
          cases fr with
          | seq => rfl
          | call => rfl
          | fw o => simp [step, abortStep, admin, unwindHeap, hV]
  | req q o =>
      rw [patch_eq]
      cases o with
      | ord j =>
          have hj : f j = none := hn j (by simp [Cfg.touches])
          simp only [step, reqStep, getElem?_patch_none hj]
          cases heap[j]? with
          | none => rfl
          | some e =>
              simp only
              split_ifs <;> simp [tau, reject, patchHeap_set, pe_none hj]
      | fwd n =>
          simp only [step, reqStep]
          cases priv[n]? with
          | none => rfl
          | some cl => simp [cellStep, hV, admin]

/-! ## The heap effect -/

private theorem res_heap {a l : Option Lab} {d d' : Cfg} (h : some (a, d) = some (l, d')) :
    d'.heap = d.heap := by
  cases h; rfl

private theorem touch_refl {H H' : List Entry} (k : Nat) (h : H' = H) :
    H'.length = H.length ∧ (∀ j, j ≠ k → H'[j]? = H[j]?) ∧
      (H'[k]?).map Entry.isOpen = (H[k]?).map Entry.isOpen := by
  subst h; exact ⟨rfl, fun _ _ => rfl, rfl⟩

private theorem touch_set {H : List Entry} {k : Nat} {e : Entry} (he : H[k]? = some e)
    (e' : Entry) (ho : e'.isOpen = e.isOpen) :
    (H.set k e').length = H.length ∧ (∀ j, j ≠ k → (H.set k e')[j]? = H[j]?) ∧
      ((H.set k e')[k]?).map Entry.isOpen = (H[k]?).map Entry.isOpen := by
  have hk : k < H.length := (List.getElem?_eq_some_iff.1 he).1
  refine ⟨List.length_set .., fun j hj => List.getElem?_set_ne (Ne.symm hj), ?_⟩
  simp [List.getElem?_set_self hk, he, ho]

private theorem set_eq_modify {H : List Entry} {k : Nat} {e : Entry} (he : H[k]? = some e)
    (g : Entry → Entry) : H.set k (g e) = H.modify k g := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set, List.getElem?_modify]
  by_cases hki : k = i
  · subst hki
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 he
    simp [hk]
  · simp [hki]

/-- The heap effect of a step in reference mode. -/
theorem step_act {V : Variant} (hV : V.mode = .reference) {d d' : Cfg} {l : Option Lab}
    (h : step V d = some (l, d')) :
    match d.act V with
    | .none => d'.heap = d.heap
    | .alloc => ∃ e, d'.heap = d.heap ++ [e] ∧ e.isOpen = true
    | .close k => d'.heap = d.heap.modify k fun e => { e with isOpen := false }
    | .touch k => d'.heap.length = d.heap.length ∧ (∀ j, j ≠ k → d'.heap[j]? = d.heap[j]?) ∧
        (d'.heap[k]?).map Entry.isOpen = (d.heap[k]?).map Entry.isOpen := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval c =>
      cases c with
      | make c₁ c₂ cap fOk dOk =>
          simp only [step, evalStep] at h
          simp only [Cfg.act]
          cases hm : takeMany V.share cap regs with
          | none => rw [hm] at h; simp only [Option.isSome_none]; exact res_heap h
          | some q =>
              rw [hm] at h
              obtain ⟨env, rs⟩ := q
              simp only [Option.isSome_some, if_true]
              exact ⟨_, res_heap h, rfl⟩
      | close x =>
          simp only [step, evalStep] at h
          simp only [Cfg.act]
          cases hx : regs[x]? with
          | none => rw [hx] at h; exact res_heap h
          | some v =>
              rw [hx] at h
              cases v with
              | nat k =>
                  simp only at h ⊢
                  cases he : heap[k]? with
                  | none =>
                      rw [he] at h
                      have hk : ¬ k < heap.length := by simpa using he
                      simp only [hk, if_false]
                      exact res_heap h
                  | some e =>
                      rw [he] at h
                      have hk : k < heap.length := (List.getElem?_eq_some_iff.1 he).1
                      simp only [hk, if_true]
                      rw [res_heap h]
                      exact set_eq_modify he (fun e => { e with isOpen := false })
              | _ => exact res_heap h
      | rekey x =>
          simp only [step, evalStep] at h
          simp only [Cfg.act]
          cases hx : regs[x]? with
          | none => rw [hx] at h; exact res_heap h
          | some v =>
              rw [hx] at h
              cases v with
              | own o =>
                  simp only at h ⊢
                  cases hr : root priv o with
                  | fwd => rw [hr] at h; exact res_heap h
                  | ord k =>
                      rw [hr] at h
                      simp only at h ⊢
                      split at h
                      · rename_i e he
                        rw [res_heap h]
                        exact touch_set he _ rfl
                      · exact touch_refl k (res_heap h)
              | _ => exact res_heap h
      | gen x =>
          have hh : d'.heap = heap := by
            simp only [step, evalStep] at h
            repeat' split at h
            all_goals exact res_heap h
          simp only [Cfg.act]
          cases regs[x]? with
          | none => exact hh
          | some v =>
              cases v with
              | own o =>
                  simp only
                  cases root priv o with
                  | fwd => exact hh
                  | ord k => exact touch_refl k hh
              | _ => exact hh
      | fwd x =>
          have hh : d'.heap = heap := by
            simp only [step, evalStep] at h
            split at h
            · rw [res_heap h]; simp [fwdHeap, hV]
            · exact res_heap h
            · exact res_heap h
          simp only [Cfg.act]
          cases regs[x]? with
          | none => exact hh
          | some v =>
              cases v with
              | own o =>
                  simp only
                  cases root priv o with
                  | fwd => exact hh
                  | ord k => exact touch_refl k hh
              | _ => exact hh
      | _ =>
          simp only [step, evalStep] at h
          simp only [Cfg.act]
          repeat' split at h
          all_goals exact res_heap h
  | val v =>
      simp only [step, retStep] at h
      simp only [Cfg.act]
      split at h
      · cases h
      all_goals exact res_heap h
  | done a =>
      simp only [step, abortStep] at h
      simp only [Cfg.act]
      split at h
      · cases h
      · exact res_heap h
      · exact res_heap h
      · rw [res_heap h]; simp [unwindHeap, hV]
  | req p o =>
      cases o with
      | ord k =>
          simp only [step, reqStep] at h
          simp only [Cfg.act]
          split at h
          · exact touch_refl k (res_heap h)
          · rename_i e he
            split_ifs at h
            · rw [res_heap h]; exact touch_set he _ rfl
            · exact touch_refl k (res_heap h)
            · exact touch_refl k (res_heap h)
      | fwd n =>
          simp only [step, reqStep] at h
          simp only [Cfg.act]
          split at h
          · exact res_heap h
          · simp only [cellStep, hV] at h
            exact res_heap h

/-- An entry the step does not touch changes at most in its open bit. -/
theorem step_untouched {V : Variant} (hV : V.mode = .reference) {d d' : Cfg} {l : Option Lab}
    (h : step V d = some (l, d')) {k : Nat} {e : Entry} (hk : d.heap[k]? = some e)
    (ht : d.touches k = false) :
    ∃ b, d'.heap[k]? = some { e with isOpen := b } := by
  have hA := step_act hV h
  have hk' : k < d.heap.length := (List.getElem?_eq_some_iff.1 hk).1
  split at hA
  · exact ⟨e.isOpen, by rw [hA, hk]⟩
  · obtain ⟨e0, he0, -⟩ := hA
    exact ⟨e.isOpen, by rw [he0, List.getElem?_append_left hk', hk]⟩
  · rename_i j _
    rw [hA, List.getElem?_modify, hk]
    by_cases hjk : j = k
    · exact ⟨false, by simp [hjk]⟩
    · exact ⟨e.isOpen, by simp [hjk]⟩
  · rename_i j hj
    have hjk : j ≠ k := by
      rintro rfl
      rw [(touches_iff_act V d j).2 hj] at ht
      cases ht
    exact ⟨e.isOpen, by rw [hA.2.1 k (Ne.symm hjk), hk]⟩

/-- The heap never shrinks. -/
theorem step_length_le {V : Variant} (hV : V.mode = .reference) {d d' : Cfg} {l : Option Lab}
    (h : step V d = some (l, d')) : d.heap.length ≤ d'.heap.length := by
  have hA := step_act hV h
  split at hA
  · rw [hA]
  · obtain ⟨e0, he0, -⟩ := hA
    rw [he0, List.length_append]
    omega
  · rw [hA, List.length_modify]
  · omega

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.patchHeap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.patchHeap

/-- info: 'Minerva.Affect.OnceEta.Cfg.patch' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.patch

/-- info: 'Minerva.Affect.OnceEta.Cfg.touches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.touches

/-- info: 'Minerva.Affect.OnceEta.Cfg.act' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.act

/-- info: 'Minerva.Affect.OnceEta.patchHeap_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.patchHeap_length

/-- info: 'Minerva.Affect.OnceEta.patchHeap_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.patchHeap_getElem?

/-- info: 'Minerva.Affect.OnceEta.touches_iff_act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.touches_iff_act

/-- info: 'Minerva.Affect.OnceEta.act_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.act_congr

/-- info: 'Minerva.Affect.OnceEta.step_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_patch

/-- info: 'Minerva.Affect.OnceEta.step_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_act

/-- info: 'Minerva.Affect.OnceEta.step_untouched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_untouched

/-- info: 'Minerva.Affect.OnceEta.step_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_length_le
