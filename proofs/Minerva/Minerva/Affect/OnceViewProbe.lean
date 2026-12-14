import Minerva.Affect.OnceViewSound

set_option autoImplicit false

/-!
# The one-shot machine: unequal view trees are separated by a context

The discriminator. Two programs with unequal view trees have a first difference: a common
trace of returned moves, then a move the two sides answer differently (or already the first
answers differ). `probe` plays the common trace and the last move, then tests the answer. It
keeps every returned value in the registers, flattened so that each returned owner sits in a
register of its own (`flat`), allocates nothing but the dummies of the trace, and stops at the
first difference: a different value, event word or outcome shows in the halting observation;
a different count is tested by closing the smaller count as a label; a different open set by
a fault that names a label in the difference (`viewTest`).

`view_complete` is for registers that share (`V.share = true`): there a context keeps every
owner it was given. Without sharing an accepted request consumes the owner, so a context
cannot play a move on that label again; that such moves are never needed is a FINITE CHECK
(`docs/miscellany/2026-11-17-once-view/explore/ProbeCheck.lean`: on 1,659 programs the first
difference among playable traces exists for every pair of tree classes) and is not proved here.

Proof. Contraposition: unequal trees give a first difference (`first_diff`), and the probe of
it separates the two programs (`tree_sep`). At every point where the probe has control its
configuration is the game heap with no cells and an empty stack, its registers hold owners of
context or held labels, and every held label has a register with its owner (`PInv`). A move in
`seq` position then runs as the game plays it (`move_run`: the probe's own steps for `alloc`,
`close`, `gen` and `rekey`, `req_seg` for a request); `flat` runs silently (`flat_run`); the
common trace runs with the same events on both sides (`play_run`); the test turns two different
answers into two different halting observations (`test_sep`).
-/

namespace Minerva.Affect.OnceEta

/-- Code that flattens the value `v` held in register `x` into registers of its own, then
continues with the register file. `Γ` mirrors the registers. -/
def flat (share : Bool) : Val → Nat → List Val → (List Val → Code) → Code
  | .pair a b, x, Γ, κ =>
      let Γ₁ := ((take share x Γ).map (·.2)).getD Γ
      .split x (flat share b 0 (b :: a :: Γ₁) fun Γ₂ =>
        flat share a (Γ₂.length - 1 - Γ₁.length) Γ₂ κ)
  | .inl a, x, Γ, κ =>
      let Γ₁ := ((take share x Γ).map (·.2)).getD Γ
      .case x (flat share a 0 (a :: Γ₁) κ) .loop
  | .inr a, x, Γ, κ =>
      let Γ₁ := ((take share x Γ).map (·.2)).getD Γ
      .case x .loop (flat share a 0 (a :: Γ₁) κ)
  | _, _, Γ, κ => κ Γ

/-- A register that holds the owner of `k` itself. -/
def findOwn (Γ : List Val) (k : Nat) : Option Nat :=
  let i := Γ.findIdx (· == .own (.ord k))
  if i < Γ.length then some i else none

/-- The code of a move over the register file, with the file after it (before the result). -/
def moveCode (share : Bool) (Γ : List Val) : Move → Option (Code × List Val)
  | .alloc => some (dummyMake, Γ)
  | .close k => some (.seq (.lit k) (.close 0), Γ)
  | .req p k => (findOwn Γ k).map fun x => (.req p x, ((take share x Γ).map (·.2)).getD Γ)
  | .gen k => (findOwn Γ k).map fun x => (.gen x, Γ)
  | .rekey k => (findOwn Γ k).map fun x => (.rekey x, Γ)

/-- Play a trace of moves with the values they return, then `fin`. -/
def play (share : Bool) : List (Move × Val) → List Val → (List Val → Code) → Code
  | [], Γ, fin => fin Γ
  | (m, v) :: t, Γ, fin =>
      match moveCode share Γ m with
      | none => .loop
      | some (c, Γ₁) => .seq c (flat share v 0 (v :: Γ₁) fun Γ₂ => play share t Γ₂ fin)

/-- The test after two answers that differ: return the value; or close the smaller count; or
fault on a label in the difference of the open sets. -/
def viewTest : Answer → Answer → Code
  | .ret w₁ v₁ N₁ O₁, .ret w₂ v₂ N₂ O₂ =>
      if w₁ = w₂ ∧ v₁ = v₂ then
        if N₁ ≠ N₂ then .seq (.lit (min N₁ N₂)) (.close 0)
        else
          match O₁.filter (fun k => k ∉ O₂) ++ O₂.filter (fun k => k ∉ O₁) with
          | k :: _ => .seq (.lit k) (.fault [0])
          | [] => .ret 0
      else .ret 0
  | _, _ => .ret 0

/-- The discriminating continuation: flatten the first value, play the common trace, play the
last move, test. -/
def probe (share : Bool) (v₀ : Val) (path : List (Move × Val)) (m : Move) (tst : Code) : Code :=
  flat share v₀ 0 [v₀] fun Γ₀ => play share path Γ₀ fun Γ =>
    match moveCode share Γ m with
    | some (c, _) => .seq c tst
    | none => .loop

/-! ## Runs and separation -/

/-- Some run from `d` to `d'` with events `w`. -/
private def Reach (V : Variant) (d : Cfg) (w : List Nat) (d' : Cfg) : Prop := ∃ n, Steps V n d w d'

private theorem Reach.refl (V : Variant) (d : Cfg) : Reach V d [] d := ⟨0, Steps.refl d⟩

private theorem Reach.trans {V : Variant} {d d' d'' : Cfg} {w₁ w₂ : List Nat}
    (h₁ : Reach V d w₁ d') (h₂ : Reach V d' w₂ d'') : Reach V d (w₁ ++ w₂) d'' := by
  obtain ⟨m, h₁⟩ := h₁
  obtain ⟨n, h₂⟩ := h₂
  exact ⟨m + n, h₁.trans h₂⟩

private theorem Reach.tau {V : Variant} {d d' d'' : Cfg} {w : List Nat}
    (h : step V d = some (some .tau, d')) (h' : Reach V d' w d'') : Reach V d w d'' := by
  obtain ⟨n, h'⟩ := h'
  exact ⟨n + 1, by simpa [events] using Steps.cons h h'⟩

/-- The halting observation of a configuration. -/
private def Obs (V : Variant) (d : Cfg) (o : Ctl × List Nat) : Prop :=
  ∃ w e, Stops V d w e ∧ ((qerase e).ctl, w) = o

/-- Two configurations with different halting observations. -/
private def Sep (V : Variant) (d₁ d₂ : Cfg) : Prop := ¬ ∀ o, Obs V d₁ o ↔ Obs V d₂ o

private theorem Obs.unique {V : Variant} {d : Cfg} {o o' : Ctl × List Nat} (h : Obs V d o)
    (h' : Obs V d o') : o = o' := by
  obtain ⟨w, e, hs, rfl⟩ := h
  obtain ⟨w', e', hs', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := Stops.unique hs hs'
  rfl

private theorem Obs.not_spins {V : Variant} {d : Cfg} {o : Ctl × List Nat} (h : Obs V d o) :
    ¬ Spins V d := by
  obtain ⟨w, e, hs, -⟩ := h
  exact hs.not_spins

private theorem Obs.prepend {V : Variant} {d d' : Cfg} {w w' : List Nat} {c : Ctl}
    (h : Reach V d w d') (h' : Obs V d' (c, w')) : Obs V d (c, w ++ w') := by
  obtain ⟨n, h⟩ := h
  obtain ⟨w₁, e, hs, he⟩ := h'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨w ++ w₁, e, Stops.prepend h hs, rfl⟩

private theorem Obs.prepend_nil {V : Variant} {d d' : Cfg} {w : List Nat} {c : Ctl}
    (h : Reach V d w d') (h' : Obs V d' (c, [])) : Obs V d (c, w) := by
  have := Obs.prepend h h'
  rwa [List.append_nil] at this

private theorem Obs.after {V : Variant} {d d' : Cfg} {w w' : List Nat} {c : Ctl}
    (h : Reach V d w d') (h' : Obs V d (c, w ++ w')) : Obs V d' (c, w') := by
  obtain ⟨n, h⟩ := h
  obtain ⟨w₁, e, hs, he⟩ := h'
  simp only [Prod.mk.injEq] at he
  obtain ⟨hc, rfl⟩ := he
  obtain ⟨w'', hs', hw⟩ := Stops.after hs h
  exact ⟨w'', e, hs', by rw [hc, List.append_cancel_left hw]⟩

/-- A common prefix keeps a separation. -/
private theorem Sep.prefix {V : Variant} {d₁ d₂ d₁' d₂' : Cfg} {w : List Nat}
    (h₁ : Reach V d₁ w d₁') (h₂ : Reach V d₂ w d₂') (h : Sep V d₁' d₂') : Sep V d₁ d₂ := by
  intro H
  apply h
  rintro ⟨c, w'⟩
  exact ⟨fun o => Obs.after h₂ ((H _).1 (Obs.prepend h₁ o)),
    fun o => Obs.after h₁ ((H _).2 (Obs.prepend h₂ o))⟩

private theorem Sep.symm {V : Variant} {d₁ d₂ : Cfg} (h : Sep V d₁ d₂) : Sep V d₂ d₁ :=
  fun H => h fun o => (H o).symm

private theorem sep_obs {V : Variant} {d₁ d₂ : Cfg} {o₁ o₂ : Ctl × List Nat} (h₁ : Obs V d₁ o₁)
    (h₂ : Obs V d₂ o₂) (ho : o₁ ≠ o₂) : Sep V d₁ d₂ :=
  fun H => ho (Obs.unique ((H o₁).1 h₁) h₂)

private theorem sep_spins {V : Variant} {d₁ d₂ : Cfg} {o : Ctl × List Nat} (h₁ : Obs V d₁ o)
    (h₂ : Spins V d₂) : Sep V d₁ d₂ :=
  fun H => Obs.not_spins ((H o).1 h₁) h₂

/-- An absorbing outcome is observed after draining. -/
private theorem obs_done {V : Variant} {d D : Cfg} {w : List Nat} {a : Abs} (h : Reach V d w D)
    (hc : D.ctl = .done a) : Obs V d (.done a, w) := by
  obtain ⟨E, st, hE⟩ := drain V hc
  refine Obs.prepend_nil h ⟨[], E, st, ?_⟩
  simp only [qerase, hE, Ctl.erase]

/-! ## Registers that share -/

private theorem take_true (x : Nat) (Γ : List Val) : take true x Γ = Γ[x]?.map fun v => (v, Γ) := by
  unfold take
  cases Γ[x]? <;> simp

private theorem take_true_snd (x : Nat) (Γ : List Val) :
    ((take true x Γ).map (·.2)).getD Γ = Γ := by
  rw [take_true]
  cases Γ[x]? <;> rfl

private theorem patchHeap_none (h : List Entry) : patchHeap (fun _ => none) h = h := by
  apply List.ext_getElem?
  intro k
  rw [patchHeap_getElem?]
  cases h[k]? <;> rfl

private theorem findOwn_spec {Γ : List Val} {k x : Nat} (h : findOwn Γ k = some x) :
    Γ[x]? = some (.own (.ord k)) := by
  simp only [findOwn] at h
  split_ifs at h with hi
  cases h
  rw [List.getElem?_eq_getElem hi]
  have := List.findIdx_getElem (w := hi)
  simpa using this

private theorem findOwn_some {Γ : List Val} {k : Nat} (h : Val.own (.ord k) ∈ Γ) :
    ∃ x, findOwn Γ k = some x := by
  have hi := List.findIdx_lt_length_of_exists (p := (· == Val.own (.ord k))) ⟨_, h, by simp⟩
  exact ⟨_, by simp only [findOwn]; rw [if_pos hi]⟩

/-! ## Flatten -/

/-- The register file after `flat`. -/
private def flatRegs : Val → List Val → List Val
  | .pair a b, Γ => flatRegs a (flatRegs b (b :: a :: Γ))
  | .inl a, Γ => flatRegs a (a :: Γ)
  | .inr a, Γ => flatRegs a (a :: Γ)
  | _, Γ => Γ

private theorem flatRegs_suffix : ∀ (v : Val) (Γ : List Val), ∃ pre, flatRegs v Γ = pre ++ Γ
  | .pair a b, Γ => by
      obtain ⟨p₁, h₁⟩ := flatRegs_suffix b (b :: a :: Γ)
      obtain ⟨p₂, h₂⟩ := flatRegs_suffix a (flatRegs b (b :: a :: Γ))
      refine ⟨p₂ ++ p₁ ++ [b, a], ?_⟩
      show flatRegs a (flatRegs b (b :: a :: Γ)) = _
      rw [h₂, h₁]
      simp
  | .inl a, Γ => by
      obtain ⟨p, h⟩ := flatRegs_suffix a (a :: Γ)
      exact ⟨p ++ [a], by show flatRegs a (a :: Γ) = _; rw [h]; simp⟩
  | .inr a, Γ => by
      obtain ⟨p, h⟩ := flatRegs_suffix a (a :: Γ)
      exact ⟨p ++ [a], by show flatRegs a (a :: Γ) = _; rw [h]; simp⟩
  | .unit, _ => ⟨[], rfl⟩
  | .nat _, _ => ⟨[], rfl⟩
  | .own _, _ => ⟨[], rfl⟩
  | .gone, _ => ⟨[], rfl⟩

private theorem flatRegs_mem {v u : Val} {Γ : List Val} (h : u ∈ Γ) : u ∈ flatRegs v Γ := by
  obtain ⟨pre, hp⟩ := flatRegs_suffix v Γ
  rw [hp]
  exact List.mem_append_right _ h

/-- Every label of the flattened value has a register holding its owner. -/
private theorem flatRegs_labels : ∀ (v : Val) (Γ : List Val), v ∈ Γ →
    ∀ j ∈ v.labels, Val.own (.ord j) ∈ flatRegs v Γ
  | .pair a b, Γ, _ => by
      intro j hj
      show Val.own (.ord j) ∈ flatRegs a (flatRegs b (b :: a :: Γ))
      simp only [Val.labels, List.mem_append] at hj
      rcases hj with hj | hj
      · refine flatRegs_labels a _ ?_ j hj
        exact flatRegs_mem (by simp)
      · exact flatRegs_mem (flatRegs_labels b _ (by simp) j hj)
  | .inl a, Γ, _ => fun j hj => flatRegs_labels a (a :: Γ) (by simp) j hj
  | .inr a, Γ, _ => fun j hj => flatRegs_labels a (a :: Γ) (by simp) j hj
  | .own (.ord k), Γ, h => by
      intro j hj
      simp only [Val.labels, List.mem_singleton] at hj
      subst hj
      exact h
  | .own (.fwd _), _, _ => fun j hj => by simp [Val.labels] at hj
  | .unit, _, _ => fun j hj => by simp [Val.labels] at hj
  | .nat _, _, _ => fun j hj => by simp [Val.labels] at hj
  | .gone, _, _ => fun j hj => by simp [Val.labels] at hj

/-- Flattening keeps the owners `ok`. -/
private theorem flatRegs_ok {ok : Owner → Bool} : ∀ (v : Val) (Γ : List Val),
    v.ownersOk ok = true → (∀ u ∈ Γ, u.ownersOk ok = true) →
      ∀ u ∈ flatRegs v Γ, u.ownersOk ok = true
  | .pair a b, Γ, hv, hΓ => by
      simp only [Val.ownersOk, Bool.and_eq_true] at hv
      refine flatRegs_ok a _ hv.1 (flatRegs_ok b _ hv.2 ?_)
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · exact hv.2
      · exact hv.1
      · exact hΓ u hu
  | .inl a, Γ, hv, hΓ => flatRegs_ok a _ hv (List.forall_mem_cons.2 ⟨hv, hΓ⟩)
  | .inr a, Γ, hv, hΓ => flatRegs_ok a _ hv (List.forall_mem_cons.2 ⟨hv, hΓ⟩)
  | .unit, _, _, hΓ => hΓ
  | .nat _, _, _, hΓ => hΓ
  | .own _, _, _, hΓ => hΓ
  | .gone, _, _, hΓ => hΓ

private theorem flat_pair (a b : Val) (x : Nat) (Γ : List Val) (κ : List Val → Code) :
    flat true (.pair a b) x Γ κ = .split x (flat true b 0 (b :: a :: Γ) fun Γ₂ =>
      flat true a (Γ₂.length - 1 - Γ.length) Γ₂ κ) := by
  simp only [flat, take_true_snd]

private theorem flat_inl (a : Val) (x : Nat) (Γ : List Val) (κ : List Val → Code) :
    flat true (.inl a) x Γ κ = .case x (flat true a 0 (a :: Γ) κ) .loop := by
  simp only [flat, take_true_snd]

private theorem flat_inr (a : Val) (x : Nat) (Γ : List Val) (κ : List Val → Code) :
    flat true (.inr a) x Γ κ = .case x .loop (flat true a 0 (a :: Γ) κ) := by
  simp only [flat, take_true_snd]

private theorem step_split {V : Variant} (hS : V.share = true) {H : List Entry} {P : List Cell}
    {Γ : List Val} {S : List Frame} {x : Nat} {a b : Val} {k : Code}
    (hx : Γ[x]? = some (.pair a b)) :
    step V ⟨H, P, Γ, .eval (.split x k), S⟩ =
      some (some .tau, ⟨H, P, b :: a :: Γ, .eval k, S⟩) := by
  simp [step, evalStep, hS, take_true, hx, tau]

private theorem step_case_inl {V : Variant} (hS : V.share = true) {H : List Entry} {P : List Cell}
    {Γ : List Val} {S : List Frame} {x : Nat} {a : Val} {l r : Code} (hx : Γ[x]? = some (.inl a)) :
    step V ⟨H, P, Γ, .eval (.case x l r), S⟩ = some (some .tau, ⟨H, P, a :: Γ, .eval l, S⟩) := by
  simp [step, evalStep, hS, take_true, hx, tau]

private theorem step_case_inr {V : Variant} (hS : V.share = true) {H : List Entry} {P : List Cell}
    {Γ : List Val} {S : List Frame} {x : Nat} {a : Val} {l r : Code} (hx : Γ[x]? = some (.inr a)) :
    step V ⟨H, P, Γ, .eval (.case x l r), S⟩ = some (some .tau, ⟨H, P, a :: Γ, .eval r, S⟩) := by
  simp [step, evalStep, hS, take_true, hx, tau]

/-- `flat` runs silently to its continuation over the flattened registers. -/
private theorem flat_run {V : Variant} (hS : V.share = true) :
    ∀ (v : Val) (x : Nat) (Γ : List Val) (κ : List Val → Code) (H : List Entry) (P : List Cell)
      (S : List Frame), Γ[x]? = some v →
      Reach V ⟨H, P, Γ, .eval (flat true v x Γ κ), S⟩ []
        ⟨H, P, flatRegs v Γ, .eval (κ (flatRegs v Γ)), S⟩
  | .pair a b, x, Γ, κ, H, P, S, hx => by
      rw [flat_pair]
      obtain ⟨pre, hpre⟩ := flatRegs_suffix b (b :: a :: Γ)
      have ha : (flatRegs b (b :: a :: Γ))[(flatRegs b (b :: a :: Γ)).length - 1 - Γ.length]? =
          some a := by
        have hi : (pre ++ b :: a :: Γ).length - 1 - Γ.length = pre.length + 1 := by
          simp only [List.length_append, List.length_cons]
          omega
        rw [hpre, hi, List.getElem?_append_right (by omega)]
        simp
      exact Reach.tau (step_split hS hx)
        ((flat_run hS b 0 (b :: a :: Γ) _ H P S rfl).trans (flat_run hS a _ _ κ H P S ha))
  | .inl a, x, Γ, κ, H, P, S, hx => by
      rw [flat_inl]
      exact Reach.tau (step_case_inl hS hx) (flat_run hS a 0 (a :: Γ) κ H P S rfl)
  | .inr a, x, Γ, κ, H, P, S, hx => by
      rw [flat_inr]
      exact Reach.tau (step_case_inr hS hx) (flat_run hS a 0 (a :: Γ) κ H P S rfl)
  | .unit, _, _, _, _, _, _, _ => Reach.refl _ _
  | .nat _, _, _, _, _, _, _, _ => Reach.refl _ _
  | .own _, _, _, _, _, _, _, _ => Reach.refl _ _
  | .gone, _, _, _, _, _, _, _ => Reach.refl _ _

/-! ## Game difference -/

private theorem gstep_isSome {V : Variant} {g : GState} {m : Move} {a : Answer}
    {og : Option GState} (s : GStep V g m a og) :
    og.isSome = true ↔ ∃ w v N O, a = Answer.ret w v N O := by
  obtain ⟨-, r, ho, rfl⟩ := s
  cases ho <;> simp

private theorem gstep_some {V : Variant} {g g' : GState} {m : Move} {a : Answer}
    (s : GStep V g m a (some g')) :
    ∃ w hp v, a = .ret w v hp.length (obsOpen V hp) ∧ g' = g.next m hp v := by
  obtain ⟨-, r, ho, hr⟩ := s
  cases ho with
  | ret _ _ => exact ⟨_, _, _, rfl, Option.some.inj hr⟩
  | abs _ _ => simp at hr
  | div _ => simp at hr

/-- A returned move: the view of the next heap, and the held labels it adds. -/
private theorem gstep_ret {V : Variant} {g g' : GState} {m : Move} {w : List Nat} {v : Val}
    {N : Nat} {O : List Nat} (s : GStep V g m (.ret w v N O) (some g')) :
    g'.heap.length = N ∧ obsOpen V g'.heap = O ∧ ∀ k ∈ g'.held, k ∈ v.labels ∨ k ∈ g.held := by
  obtain ⟨w', hp, v', ha, rfl⟩ := gstep_some s
  simp only [Answer.ret.injEq] at ha
  obtain ⟨-, rfl, rfl, rfl⟩ := ha
  cases m <;>
    exact ⟨rfl, rfl, fun k hk => by first | exact Or.inr hk | exact List.mem_append.1 hk⟩

private theorem start_some {V : Variant} {e : Code} {a : Answer} {g : GState}
    (s : Start V e a (some g)) :
    ∃ w hp v, a = .ret w v hp.length (obsOpen V hp) ∧ g = ⟨hp, [], v.labels⟩ := by
  obtain ⟨r, ho, hr⟩ := s
  cases ho with
  | ret _ _ => exact ⟨_, _, _, rfl, Option.some.inj hr⟩
  | abs _ _ => simp at hr
  | div _ => simp at hr

private theorem start_isSome {V : Variant} {e : Code} {a : Answer} {og : Option GState}
    (s : Start V e a og) : og.isSome = true ↔ ∃ w v N O, a = Answer.ret w v N O := by
  obtain ⟨r, ho, rfl⟩ := s
  cases ho <;> simp

private theorem mem_viewTree_none {V : Variant} {e : Code} {a : Answer} (s : Start V e a none)
    (x : Answer × List (Move × Answer)) : x ∈ viewTree V e ↔ x.1 = a ∧ x.2 = [] := by
  constructor
  · rintro ⟨og', s', hx⟩
    obtain ⟨rfl, rfl⟩ := Start.det s s'
    exact ⟨rfl, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨none, h ▸ s, hx⟩

private theorem mem_viewTree_some {V : Variant} {e : Code} {a : Answer} {g : GState}
    (s : Start V e a (some g)) (x : Answer × List (Move × Answer)) :
    x ∈ viewTree V e ↔ x.1 = a ∧ Tr V g x.2 := by
  constructor
  · rintro ⟨og', s', hx⟩
    obtain ⟨rfl, rfl⟩ := Start.det s s'
    exact ⟨rfl, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨some g, h ▸ s, hx⟩

/-- A trace of returned moves from `g` to `g'`. -/
private inductive MPath (V : Variant) : GState → List (Move × Answer) → GState → Prop
  | nil (g : GState) : MPath V g [] g
  | cons {g g' g'' : GState} {m : Move} {a : Answer} {t : List (Move × Answer)} :
      GStep V g m a (some g') → MPath V g' t g'' → MPath V g ((m, a) :: t) g''

private theorem legal_of_held {g₁ g₂ : GState} (h : g₁.held = g₂.held) {m : Move}
    (hl : m.legal g₁) : m.legal g₂ := by
  cases m with
  | alloc => trivial
  | close k => trivial
  | req p k => show k ∈ g₂.held; rw [← h]; exact hl
  | gen k => show k ∈ g₂.held; rw [← h]; exact hl
  | rekey k => show k ∈ g₂.held; rw [← h]; exact hl

private theorem tr_head {V : Variant} {g : GState} {m : Move} {a : Answer}
    {t : List (Move × Answer)} (h : Tr V g ((m, a) :: t)) : ∃ og, GStep V g m a og := by
  cases h with
  | last s => exact ⟨_, s⟩
  | cons s _ => exact ⟨_, s⟩

/-- A trace of one state that the other lacks has a first difference: a common trace of
returned moves, then a move the two sides answer differently. -/
private theorem first_diff {V : Variant} (t : List (Move × Answer)) :
    ∀ {g₁ g₂ : GState}, g₁.held = g₂.held → Tr V g₁ t → ¬ Tr V g₂ t →
      ∃ pre g₁' g₂' m b₁ b₂ og₁ og₂, MPath V g₁ pre g₁' ∧ MPath V g₂ pre g₂' ∧
        GStep V g₁' m b₁ og₁ ∧ GStep V g₂' m b₂ og₂ ∧ b₁ ≠ b₂ := by
  induction t with
  | nil => intro g₁ g₂ _ _ h₂; exact absurd (Tr.nil _) h₂
  | cons p t ih =>
      intro g₁ g₂ hh h₁ h₂
      obtain ⟨m, a⟩ := p
      obtain ⟨og₁, s₁⟩ := tr_head h₁
      obtain ⟨a₂, og₂, s₂⟩ := GStep.total V (legal_of_held hh s₁.1)
      by_cases ha : a = a₂
      · subst ha
        have e₁ := gstep_isSome s₁
        have e₂ := gstep_isSome s₂
        cases h₁ with
        | last s₁' =>
            cases og₂ with
            | none => exact absurd (Tr.last s₂) h₂
            | some g₂' =>
                obtain ⟨-, rfl⟩ := GStep.det s₁ s₁'
                have := e₁.2 (e₂.1 rfl)
                simp at this
        | cons s₁' h₁' =>
            obtain ⟨-, rfl⟩ := GStep.det s₁ s₁'
            cases og₂ with
            | none =>
                have := e₂.2 (e₁.1 rfl)
                simp at this
            | some g₂' =>
                obtain ⟨w₁, hp₁, v₁, ha₁, rfl⟩ := gstep_some s₁'
                obtain ⟨w₂, hp₂, v₂, ha₂, rfl⟩ := gstep_some s₂
                have hv : v₁ = v₂ := by
                  have := ha₁.symm.trans ha₂
                  simp only [Answer.ret.injEq] at this
                  exact this.2.1
                subst hv
                have hh' : (g₁.next m hp₁ v₁).held = (g₂.next m hp₂ v₁).held := by
                  cases m <;> simp [GState.next, hh]
                obtain ⟨pre, g₁'', g₂'', m', b₁, b₂, og₁', og₂', p₁, p₂, t₁, t₂, hb⟩ :=
                  ih hh' h₁' fun h => h₂ (Tr.cons s₂ h)
                exact ⟨(m, a) :: pre, g₁'', g₂'', m', b₁, b₂, og₁', og₂', MPath.cons s₁' p₁,
                  MPath.cons s₂ p₂, t₁, t₂, hb⟩
      · exact ⟨[], g₁, g₂, m, a, a₂, og₁, og₂, MPath.nil _, MPath.nil _, s₁, s₂, ha⟩

/-! ## Game states of the probe -/

private theorem ownersOk_and {ok₁ ok₂ : Owner → Bool} : ∀ {v : Val}, v.ownersOk ok₁ = true →
    v.ownersOk ok₂ = true → v.ownersOk (fun o => ok₁ o && ok₂ o) = true
  | .own o, h₁, h₂ => by simp only [Val.ownersOk] at *; simp [h₁, h₂]
  | .inl v, h₁, h₂ => ownersOk_and (v := v) h₁ h₂
  | .inr v, h₁, h₂ => ownersOk_and (v := v) h₁ h₂
  | .pair a b, h₁, h₂ => by
      simp only [Val.ownersOk, Bool.and_eq_true] at *
      exact ⟨ownersOk_and h₁.1 h₂.1, ownersOk_and h₁.2 h₂.2⟩
  | .unit, _, _ => rfl
  | .nat _, _, _ => rfl
  | .gone, _, _ => rfl

/-- A dummy allocation keeps the game state well formed. -/
private theorem gwf_alloc {g : GState} (wf : GWf g) :
    GWf ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩ := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun e he => ?_, fun M hM e he v hv => ?_⟩
  · dsimp only at hk ⊢
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨true, by simp [dummy]⟩
    · obtain ⟨b, hb⟩ := wf.ctx k hk
      exact ⟨b, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1, hb]⟩
  · dsimp only at hk ⊢
    obtain ⟨hl, hc⟩ := wf.held k hk
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, hc⟩
  · dsimp only at he
    rcases List.mem_append.1 he with he | he
    · exact wf.code e he
    · rw [List.mem_singleton.1 he]
      exact ⟨rfl, rfl⟩
  · dsimp only at hM he ⊢
    simp only [List.length_append, List.length_singleton] at hM
    rcases List.mem_append.1 he with he | he
    · have h₁ := wf.env M (by omega) e he v hv
      have h₂ := wf.env g.heap.length le_rfl e he v hv
      refine Val.ownersOk_mono ?_ (ownersOk_and h₁ h₂)
      intro o ho
      cases o with
      | ord k =>
          simp only [okG, Bool.and_eq_true, Bool.not_eq_true', List.contains_cons,
            Bool.or_eq_false_iff, bne_iff_ne, ne_eq, beq_eq_false_iff_ne] at ho ⊢
          exact ⟨⟨ho.2.2, ho.1.1⟩, ho.1.2⟩
      | fwd n => simp [okG] at ho
    · rw [List.mem_singleton.1 he] at hv
      simp [dummy] at hv

/-- Replacing a value entry, or a dummy by a dummy, by an entry with the same code and
environment keeps the game state well formed. -/
private theorem gwf_set {g : GState} (wf : GWf g) {k : Nat} {e : Entry}
    (hk : g.heap[k]? = some e) (e' : Entry) (hf : e'.force = e.force)
    (hd : e'.discard = e.discard) (he : e'.env = e.env)
    (hc : k ∈ g.ctx → ∃ b, e' = { dummy with isOpen := b }) :
    GWf ⟨g.heap.set k e', g.ctx, g.held⟩ := by
  have hk' : k < g.heap.length := (List.getElem?_eq_some_iff.1 hk).1
  have he₀ : e ∈ g.heap := List.mem_of_getElem? hk
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun x hx => ?_, fun M hM x hx v hv => ?_⟩
  · dsimp only at hj ⊢
    by_cases hjk : k = j
    · subst hjk
      obtain ⟨b, rfl⟩ := hc hj
      exact ⟨b, List.getElem?_set_self hk'⟩
    · rw [List.getElem?_set_ne hjk]
      exact wf.ctx j hj
  · dsimp only at hj ⊢
    rw [List.length_set]
    exact wf.held j hj
  · dsimp only at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact wf.code x hx
    · rw [hf, hd]
      exact wf.code e he₀
  · dsimp only at hM hx ⊢
    rw [List.length_set] at hM
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact wf.env M hM x hx v hv
    · rw [he] at hv
      exact wf.env M hM e he₀ v hv

private theorem gwf_close {g : GState} (wf : GWf g) {k : Nat} (hk : k < g.heap.length) :
    GWf ⟨g.heap.modify k fun e => { e with isOpen := false }, g.ctx, g.held⟩ := by
  rw [List.modify_eq_set_get _ hk]
  refine gwf_set wf (List.getElem?_eq_getElem hk) _ rfl rfl rfl fun hc => ?_
  obtain ⟨b, hb⟩ := wf.ctx k hc
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hb
  exact ⟨false, by simp only [List.get_eq_getElem, hb]⟩

private theorem gwf_rekey {g : GState} (wf : GWf g) {k : Nat} (hk : k ∈ g.held) {e : Entry}
    (he : g.heap[k]? = some e) : GWf ⟨g.heap.set k { e with gen := e.gen + 1 }, g.ctx, g.held⟩ :=
  gwf_set wf he _ rfl rfl rfl fun hc => absurd hc (wf.held k hk).2

private theorem okC_alloc {g : GState} (o : Owner) (h : okC g o = true) :
    okC ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩ o = true := by
  cases o with
  | ord k =>
      simp only [okC, Bool.or_eq_true, List.contains_cons] at h ⊢
      rcases h with h | h
      · exact Or.inl (by simp [List.contains_iff_mem.1 h])
      · exact Or.inr h
  | fwd n => rfl

/-- The probe's invariant where it has control: a well-formed game state, registers with
owners of context or held labels, and a register for the owner of every held label. -/
private structure PInv (g : GState) (Γ : List Val) : Prop where
  wf : GWf g
  regs : ∀ u ∈ Γ, u.ownersOk (okC g) = true
  holds : ∀ k ∈ g.held, Val.own (.ord k) ∈ Γ

private theorem clean_heap {g : GState} (wf : GWf g) :
    ∀ j e, g.heap[j]? = some e → scC g j = true → ∀ v ∈ e.env, v.ownersOk (okC g) = true := by
  intro j e he hj v hv
  obtain ⟨b, hb⟩ := wf.ctx j (by simpa [scC] using hj)
  rw [hb, Option.some.injEq] at he
  subst he
  simp [dummy] at hv

/-- The probe's request of a held label lies over the game state. -/
private theorem over_req {g : GState} {Γ : List Val} (inv : PInv g Γ) {p : Port} {k : Nat}
    (hk : k ∈ g.held) (K : Code) :
    Over ⟨g.heap, [], Γ, .req p (.ord k), [.seq K Γ.length]⟩ g (fun _ => none) :=
  ⟨fun _ h => by simp at h, (patchHeap_none g.heap).symm, inv.wf,
    ⟨inv.regs, by simp [Ctl.ownersOk, okC, hk], by simp [Frame.ownersOk], by simp,
      clean_heap inv.wf⟩⟩

/-! ## Moves -/

private theorem Reach.snoc {V : Variant} {d d' d'' : Cfg} {w : List Nat} (h : Reach V d w d')
    (h' : step V d' = some (some .tau, d'')) : Reach V d w d'' := by
  have := h.trans (Reach.tau h' (Reach.refl V d''))
  rwa [List.append_nil] at this

private theorem step_seq (V : Variant) (H : List Entry) (P : List Cell) (Γ : List Val)
    (e k : Code) (S : List Frame) :
    step V ⟨H, P, Γ, .eval (.seq e k), S⟩ =
      some (some .tau, ⟨H, P, Γ, .eval e, .seq k Γ.length :: S⟩) := rfl

private theorem step_lit (V : Variant) (H : List Entry) (P : List Cell) (Γ : List Val) (n : Nat)
    (S : List Frame) :
    step V ⟨H, P, Γ, .eval (.lit n), S⟩ = some (some .tau, ⟨H, P, Γ, .val (.nat n), S⟩) := rfl

private theorem step_back (V : Variant) (H : List Entry) (P : List Cell) (Γ : List Val) (v : Val)
    (k : Code) (S : List Frame) :
    step V ⟨H, P, Γ, .val v, .seq k Γ.length :: S⟩ =
      some (some .tau, ⟨H, P, v :: Γ, .eval k, S⟩) := by
  simp [step, retStep, tau]

private theorem step_back₁ (V : Variant) (H : List Entry) (P : List Cell) (u : Val)
    (Γ : List Val) (v : Val) (k : Code) (S : List Frame) :
    step V ⟨H, P, u :: Γ, .val v, .seq k Γ.length :: S⟩ =
      some (some .tau, ⟨H, P, v :: Γ, .eval k, S⟩) := by
  simp [step, retStep, tau]

/-- One move of the probe in `seq` position over the game heap: a return comes back into `K`
over the next state; an absorbing answer and divergence are the same in the run. -/
private theorem move_run {V : Variant} (hV : V.mode = .reference) (hS : V.share = true)
    {g : GState} {Γ : List Val} (inv : PInv g Γ) {m : Move} {c : Code}
    (hm : moveCode true Γ m = some (c, Γ)) (K : Code) {a : Answer} {og : Option GState}
    (hs : GStep V g m a og) :
    match a, og with
    | .ret w v _ _, some g' =>
        Reach V ⟨g.heap, [], Γ, .eval (.seq c K), []⟩ w ⟨g'.heap, [], v :: Γ, .eval K, []⟩ ∧
          GWf g' ∧ v.ownersOk (okC g') = true ∧ ∀ u ∈ Γ, u.ownersOk (okC g') = true
    | .abs w a', none =>
        ∃ D, Reach V ⟨g.heap, [], Γ, .eval (.seq c K), []⟩ w D ∧ D.ctl = .done a'
    | .div, none => Spins V ⟨g.heap, [], Γ, .eval (.seq c K), []⟩
    | _, _ => False := by
  cases m with
  | alloc =>
      simp only [moveCode, Option.some.injEq, Prod.mk.injEq, and_true] at hm
      subst hm
      obtain ⟨rfl, rfl⟩ := GStep.det hs (gstep_alloc V g)
      have h₂ : step V ⟨g.heap, [], Γ, .eval dummyMake, [.seq K Γ.length]⟩ =
          some (some .tau, ⟨g.heap ++ [dummy], [], Γ, .val (.own (.ord g.heap.length)),
            [.seq K Γ.length]⟩) := rfl
      exact ⟨Reach.tau (step_seq ..) (Reach.tau h₂ (Reach.tau (step_back ..) (Reach.refl _ _))),
        gwf_alloc inv.wf, by simp [Val.ownersOk, okC],
        fun u hu => Val.ownersOk_mono okC_alloc (inv.regs u hu)⟩
  | close k =>
      simp only [moveCode, Option.some.injEq, Prod.mk.injEq, and_true] at hm
      subst hm
      have r₄ : Reach V ⟨g.heap, [], Γ, .eval (.seq (.seq (.lit k) (.close 0)) K), []⟩ []
          ⟨g.heap, [], .nat k :: Γ, .eval (.close 0), [.seq K Γ.length]⟩ :=
        Reach.tau (step_seq ..) (Reach.tau (step_seq ..) (Reach.tau (step_lit ..)
          (Reach.tau (step_back ..) (Reach.refl _ _))))
      by_cases hk : k < g.heap.length
      · obtain ⟨rfl, rfl⟩ := GStep.det hs (gstep_close V g hk)
        have h₅ : step V ⟨g.heap, [], .nat k :: Γ, .eval (.close 0), [.seq K Γ.length]⟩ =
            some (some .tau, ⟨g.heap.modify k fun e => { e with isOpen := false }, [],
              .nat k :: Γ, .val .unit, [.seq K Γ.length]⟩) := by
          rw [List.modify_eq_set_get _ hk]
          simp [step, evalStep, List.getElem?_eq_getElem hk, tau]
        exact ⟨(r₄.snoc h₅).snoc (step_back₁ ..), gwf_close inv.wf hk, rfl, inv.regs⟩
      · have hg : GStep V g (.close k) (.abs [] .wrong) none := by
          have h₁ : step V (Move.cfg g.heap (.close k)) =
              some (some .tau, ⟨g.heap, [], [.nat k], .done .wrong, []⟩) := by
            simp [Move.cfg, step, evalStep, List.getElem?_eq_none (Nat.le_of_not_lt hk),
              toWrong, tau]
          exact ⟨trivial, none, .abs ⟨⟨1, Steps.one h₁⟩, rfl⟩ rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := GStep.det hs hg
        have h₅ : step V ⟨g.heap, [], .nat k :: Γ, .eval (.close 0), [.seq K Γ.length]⟩ =
            some (some .tau, ⟨g.heap, [], .nat k :: Γ, .done .wrong, [.seq K Γ.length]⟩) := by
          simp [step, evalStep, List.getElem?_eq_none (Nat.le_of_not_lt hk), toWrong, tau]
        exact ⟨_, r₄.snoc h₅, rfl⟩
  | gen k =>
      simp only [moveCode, Option.map_eq_some_iff, Prod.mk.injEq, and_true] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      have hk : k ∈ g.held := hs.1
      have hΓ := findOwn_spec hx
      obtain ⟨e, he⟩ : ∃ e, g.heap[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (inv.wf.held k hk).1⟩
      obtain ⟨rfl, rfl⟩ := GStep.det hs (gstep_gen V g hk he)
      have h₂ : step V ⟨g.heap, [], Γ, .eval (.gen x), [.seq K Γ.length]⟩ =
          some (some .tau, ⟨g.heap, [], Γ, .val (.nat e.gen), [.seq K Γ.length]⟩) := by
        simp [step, evalStep, hΓ, root, he, tau]
      exact ⟨Reach.tau (step_seq ..) (Reach.tau h₂ (Reach.tau (step_back ..) (Reach.refl _ _))),
        inv.wf, rfl, inv.regs⟩
  | rekey k =>
      simp only [moveCode, Option.map_eq_some_iff, Prod.mk.injEq, and_true] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      have hk : k ∈ g.held := hs.1
      have hΓ := findOwn_spec hx
      obtain ⟨e, he⟩ : ∃ e, g.heap[k]? = some e :=
        ⟨_, List.getElem?_eq_getElem (inv.wf.held k hk).1⟩
      obtain ⟨rfl, rfl⟩ := GStep.det hs (gstep_rekey V g hk he)
      have h₂ : step V ⟨g.heap, [], Γ, .eval (.rekey x), [.seq K Γ.length]⟩ =
          some (some .tau, ⟨g.heap.set k { e with gen := e.gen + 1 }, [], Γ, .val .unit,
            [.seq K Γ.length]⟩) := by
        simp [step, evalStep, hΓ, root, he, tau]
      exact ⟨Reach.tau (step_seq ..) (Reach.tau h₂ (Reach.tau (step_back ..) (Reach.refl _ _))),
        gwf_rekey inv.wf hk he, rfl, inv.regs⟩
  | req p k =>
      simp only [moveCode, take_true_snd, Option.map_eq_some_iff, Prod.mk.injEq, and_true] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      have hk : k ∈ g.held := hs.1
      have hΓ := findOwn_spec hx
      have h₂ : step V ⟨g.heap, [], Γ, .eval (.req p x), [.seq K Γ.length]⟩ =
          some (some .tau, ⟨g.heap, [], Γ, .req p (.ord k), [.seq K Γ.length]⟩) := by
        simp [step, evalStep, hS, take_true, hΓ, tau]
      have r₂ : Reach V ⟨g.heap, [], Γ, .eval (.seq (.req p x) K), []⟩ []
          ⟨g.heap, [], Γ, .req p (.ord k), [.seq K Γ.length]⟩ :=
        Reach.tau (step_seq ..) (Reach.tau h₂ (Reach.refl _ _))
      have r := req_seg hV (over_req inv hk K) rfl (inv.wf.held k hk).2 hs
      rcases a with ⟨w, v, N, O⟩ | ⟨w, a'⟩ | _ <;> rcases og with _ | g'
      · exact r.elim
      · obtain ⟨n, -, run, ov⟩ := r
        simp only [patchHeap_none] at run ov
        have r₃ : Reach V ⟨g.heap, [], Γ, .req p (.ord k), [.seq K Γ.length]⟩ w
            ⟨g'.heap, [], Γ, .val v, [.seq K Γ.length]⟩ := ⟨n, run⟩
        exact ⟨(r₂.trans r₃).snoc (step_back ..), ov.wf, ov.clean.ctl, ov.clean.regs⟩
      · obtain ⟨n, D, run, hc⟩ := r
        exact ⟨D, r₂.trans ⟨n, run⟩, hc⟩
      · exact r.elim
      · obtain ⟨n, hn⟩ := r₂
        exact Spins.before hn r
      · exact r.elim

/-! ## Tests -/

/-- One side after the last move: the test runs on the returned value over a heap with the
answer's view; or the move was absorbing; or it diverged. -/
private def After (V : Variant) (d : Cfg) (tst : Code) : Answer → Prop
  | .ret w v N O =>
      ∃ H Γ, Reach V d w ⟨H, [], v :: Γ, .eval tst, []⟩ ∧ H.length = N ∧ obsOpen V H = O
  | .abs w a => ∃ D, Reach V d w D ∧ D.ctl = .done a
  | .div => Spins V d

private theorem obs_ret0 {V : Variant} (hS : V.share = true) (H : List Entry) (v : Val)
    (Γ : List Val) : Obs V ⟨H, [], v :: Γ, .eval (.ret 0), []⟩ (.val v, []) := by
  have h : step V ⟨H, [], v :: Γ, .eval (.ret 0), []⟩ =
      some (some .tau, ⟨H, [], v :: Γ, .val v, []⟩) := by
    simp [step, evalStep, hS, take_true, tau]
  exact ⟨[], _, ⟨⟨1, Steps.one h⟩, rfl⟩, by simp [qerase, Ctl.erase, erase_nil]⟩

private theorem obs_close (V : Variant) (H : List Entry) (v : Val) (Γ : List Val) (n : Nat) :
    Obs V ⟨H, [], v :: Γ, .eval (.seq (.lit n) (.close 0)), []⟩
      ((if n < H.length then .val .unit else .done .wrong), []) := by
  have r : Reach V ⟨H, [], v :: Γ, .eval (.seq (.lit n) (.close 0)), []⟩ []
      ⟨H, [], .nat n :: v :: Γ, .eval (.close 0), []⟩ :=
    Reach.tau (step_seq ..) (Reach.tau (step_lit ..) (Reach.tau (step_back ..) (Reach.refl _ _)))
  by_cases hn : n < H.length
  · rw [if_pos hn]
    have h : step V ⟨H, [], .nat n :: v :: Γ, .eval (.close 0), []⟩ =
        some (some .tau, ⟨H.set n { H[n] with isOpen := false }, [], .nat n :: v :: Γ, .val .unit,
          []⟩) := by
      simp [step, evalStep, List.getElem?_eq_getElem hn, tau]
    exact Obs.prepend_nil r ⟨[], _, ⟨⟨1, Steps.one h⟩, rfl⟩, by simp [qerase, Ctl.erase, Val.erase]⟩
  · rw [if_neg hn]
    have h : step V ⟨H, [], .nat n :: v :: Γ, .eval (.close 0), []⟩ =
        some (some .tau, ⟨H, [], .nat n :: v :: Γ, .done .wrong, []⟩) := by
      simp [step, evalStep, List.getElem?_eq_none (Nat.le_of_not_lt hn), toWrong, tau]
    exact Obs.prepend_nil r ⟨[], _, ⟨⟨1, Steps.one h⟩, rfl⟩, rfl⟩

private theorem obs_fault (V : Variant) (H : List Entry) (v : Val) (Γ : List Val) (k : Nat) :
    Obs V ⟨H, [], v :: Γ, .eval (.seq (.lit k) (.fault [0])), []⟩
      (.done (.faulted (V.policy.strand (openKeys H) [k])), []) := by
  have r : Reach V ⟨H, [], v :: Γ, .eval (.seq (.lit k) (.fault [0])), []⟩ []
      ⟨H, [], .nat k :: v :: Γ, .eval (.fault [0]), []⟩ :=
    Reach.tau (step_seq ..) (Reach.tau (step_lit ..) (Reach.tau (step_back ..) (Reach.refl _ _)))
  have h : step V ⟨H, [], .nat k :: v :: Γ, .eval (.fault [0]), []⟩ =
      some (some .tau, ⟨H, [], .nat k :: v :: Γ,
        .done (.faulted (V.policy.strand (openKeys H) [k])), []⟩) := rfl
  exact Obs.prepend_nil r ⟨[], _, ⟨⟨1, Steps.one h⟩, rfl⟩, rfl⟩

private theorem strand_obsOpen (V : Variant) (H : List Entry) (fp : List Nat) :
    V.policy.strand (openKeys H) fp = V.policy.strand (obsOpen V H) fp := by
  unfold obsOpen
  split
  · rename_i h
    rw [h]
    rfl
  · rfl

private theorem after_ret0 {V : Variant} (hS : V.share = true) {d : Cfg} {w : List Nat} {v : Val}
    {N : Nat} {O : List Nat} (h : After V d (.ret 0) (.ret w v N O)) : Obs V d (.val v, w) := by
  obtain ⟨H, Γ, r, -, -⟩ := h
  exact Obs.prepend_nil r (obs_ret0 hS H v Γ)

private theorem after_abs {V : Variant} {d : Cfg} {tst : Code} {w : List Nat} {a : Abs}
    (h : After V d tst (.abs w a)) : Obs V d (.done a, w) := by
  obtain ⟨D, r, hc⟩ := h
  exact obs_done r hc

private theorem after_close {V : Variant} {d : Cfg} {n : Nat} {w : List Nat} {v : Val} {N : Nat}
    {O : List Nat} (h : After V d (.seq (.lit n) (.close 0)) (.ret w v N O)) :
    Obs V d ((if n < N then .val .unit else .done .wrong), w) := by
  obtain ⟨H, Γ, r, hl, -⟩ := h
  have := obs_close V H v Γ n
  rw [hl] at this
  exact Obs.prepend_nil r this

private theorem after_fault {V : Variant} {d : Cfg} {k : Nat} {w : List Nat} {v : Val} {N : Nat}
    {O : List Nat} (h : After V d (.seq (.lit k) (.fault [0])) (.ret w v N O)) :
    Obs V d (.done (.faulted (V.policy.strand O [k])), w) := by
  obtain ⟨H, Γ, r, -, ho⟩ := h
  have := obs_fault V H v Γ k
  rw [strand_obsOpen, ho] at this
  exact Obs.prepend_nil r this

/-- Open labels with the same members over heaps of the same length are the same list. -/
private theorem obsOpen_ext (V : Variant) {H₁ H₂ : List Entry} (hl : H₁.length = H₂.length)
    (h₁ : ∀ j ∈ obsOpen V H₁, j ∈ obsOpen V H₂) (h₂ : ∀ j ∈ obsOpen V H₂, j ∈ obsOpen V H₁) :
    obsOpen V H₁ = obsOpen V H₂ := by
  by_cases hP : V.policy = .returns
  · simp [obsOpen, hP]
  · simp only [obsOpen, if_neg hP] at h₁ h₂ ⊢
    unfold openKeys at h₁ h₂ ⊢
    rw [hl]
    apply List.filter_congr
    intro j hj
    rw [List.mem_range] at hj
    apply Bool.eq_iff_iff.2
    constructor
    · intro h
      exact (List.mem_filter.1 (h₁ j (List.mem_filter.2 ⟨List.mem_range.2 (by omega), h⟩))).2
    · intro h
      exact (List.mem_filter.1 (h₂ j (List.mem_filter.2 ⟨List.mem_range.2 hj, h⟩))).2

private theorem sep_ret_ret {V : Variant} (hS : V.share = true) {d₁ d₂ : Cfg} {w₁ w₂ : List Nat}
    {v₁ v₂ : Val} {N₁ N₂ : Nat} {O₁ O₂ : List Nat}
    (hb : Answer.ret w₁ v₁ N₁ O₁ ≠ .ret w₂ v₂ N₂ O₂)
    (h₁ : After V d₁ (viewTest (.ret w₁ v₁ N₁ O₁) (.ret w₂ v₂ N₂ O₂)) (.ret w₁ v₁ N₁ O₁))
    (h₂ : After V d₂ (viewTest (.ret w₁ v₁ N₁ O₁) (.ret w₂ v₂ N₂ O₂)) (.ret w₂ v₂ N₂ O₂)) :
    Sep V d₁ d₂ := by
  by_cases hwv : w₁ = w₂ ∧ v₁ = v₂
  · obtain ⟨rfl, rfl⟩ := hwv
    by_cases hN : N₁ = N₂
    · subst hN
      cases hL : O₁.filter (fun k => k ∉ O₂) ++ O₂.filter (fun k => k ∉ O₁) with
      | nil =>
          exfalso
          apply hb
          obtain ⟨H₁, Γ₁, -, hl₁, rfl⟩ := h₁
          obtain ⟨H₂, Γ₂, -, hl₂, rfl⟩ := h₂
          rw [List.append_eq_nil_iff, List.filter_eq_nil_iff, List.filter_eq_nil_iff] at hL
          rw [obsOpen_ext V (hl₁.trans hl₂.symm) (fun j hj => by simpa using hL.1 j hj)
            (fun j hj => by simpa using hL.2 j hj)]
      | cons k L =>
          have ht : viewTest (.ret w₁ v₁ N₁ O₁) (.ret w₁ v₁ N₁ O₂) =
              .seq (.lit k) (.fault [0]) := by
            rw [viewTest.eq_1]
            rw [if_pos (show w₁ = w₁ ∧ v₁ = v₁ from ⟨rfl, rfl⟩),
              if_neg (show ¬ (N₁ ≠ N₁) from not_not.2 rfl), hL]
          rw [ht] at h₁ h₂
          have hk : k ∈ O₁.filter (fun k => k ∉ O₂) ++ O₂.filter (fun k => k ∉ O₁) := by
            rw [hL]
            exact List.mem_cons_self
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hk
          have hne : V.policy.strand O₁ [k] ≠ V.policy.strand O₂ [k] := by
            obtain ⟨H₁, Γ₁, -, -, ho₁⟩ := h₁
            obtain ⟨H₂, Γ₂, -, -, ho₂⟩ := h₂
            cases hP : V.policy with
            | returns =>
                exfalso
                have e₁ : O₁ = [] := by rw [← ho₁]; simp [obsOpen, hP]
                have e₂ : O₂ = [] := by rw [← ho₂]; simp [obsOpen, hP]
                subst e₁ e₂
                simp at hL
            | strands =>
                simp only [Policy.strand]
                intro h
                have e : k ∈ O₁.filter (fun j => decide (j ∈ [k])) ↔
                    k ∈ O₂.filter (fun j => decide (j ∈ [k])) := by rw [h]
                simp only [List.mem_filter, List.mem_singleton, decide_true, and_true] at e
                tauto
            | strandsAll =>
                simp only [Policy.strand]
                rintro rfl
                tauto
          refine sep_obs (after_fault h₁) (after_fault h₂) fun h => hne ?_
          simp only [Prod.mk.injEq, Ctl.done.injEq, Abs.faulted.injEq] at h
          exact h.1
    · have ht : viewTest (.ret w₁ v₁ N₁ O₁) (.ret w₁ v₁ N₂ O₂) =
          .seq (.lit (min N₁ N₂)) (.close 0) := by
        rw [viewTest.eq_1]
        rw [if_pos (show w₁ = w₁ ∧ v₁ = v₁ from ⟨rfl, rfl⟩), if_pos hN]
      rw [ht] at h₁ h₂
      refine sep_obs (after_close h₁) (after_close h₂) fun h => ?_
      simp only [Prod.mk.injEq] at h
      rcases Nat.lt_or_gt_of_ne hN with hlt | hlt
      · rw [min_eq_left hlt.le, if_neg (lt_irrefl _), if_pos hlt] at h
        cases h.1
      · rw [min_eq_right hlt.le, if_pos hlt, if_neg (lt_irrefl _)] at h
        cases h.1
  · have ht : viewTest (.ret w₁ v₁ N₁ O₁) (.ret w₂ v₂ N₂ O₂) = .ret 0 := by
      rw [viewTest.eq_1]
      rw [if_neg hwv]
    rw [ht] at h₁ h₂
    refine sep_obs (after_ret0 hS h₁) (after_ret0 hS h₂) fun h => hwv ?_
    simp only [Prod.mk.injEq, Ctl.val.injEq] at h
    exact ⟨h.2, h.1⟩

/-- The test separates two different answers. -/
private theorem test_sep {V : Variant} (hS : V.share = true) {d₁ d₂ : Cfg} {b₁ b₂ : Answer}
    (hb : b₁ ≠ b₂) (h₁ : After V d₁ (viewTest b₁ b₂) b₁) (h₂ : After V d₂ (viewTest b₁ b₂) b₂) :
    Sep V d₁ d₂ := by
  rcases b₁ with ⟨w₁, v₁, N₁, O₁⟩ | ⟨w₁, a₁⟩ | _ <;>
    rcases b₂ with ⟨w₂, v₂, N₂, O₂⟩ | ⟨w₂, a₂⟩ | _
  · exact sep_ret_ret hS hb h₁ h₂
  · exact sep_obs (after_ret0 hS h₁) (after_abs h₂) (by simp)
  · exact sep_spins (after_ret0 hS h₁) h₂
  · exact sep_obs (after_abs h₁) (after_ret0 hS h₂) (by simp)
  · refine sep_obs (after_abs h₁) (after_abs h₂) fun h => hb ?_
    simp only [Prod.mk.injEq, Ctl.done.injEq] at h
    rw [h.1, h.2]
  · exact sep_spins (after_abs h₁) h₂
  · exact (sep_spins (after_ret0 hS h₂) h₁).symm
  · exact (sep_spins (after_abs h₂) h₁).symm
  · exact absurd rfl hb

/-! ## Play -/

private def retVal : Answer → Val
  | .ret _ v _ _ => v
  | _ => .unit

private def ansWord : Answer → List Nat
  | .ret w _ _ _ => w
  | _ => []

private def pathVals (t : List (Move × Answer)) : List (Move × Val) :=
  t.map fun p => (p.1, retVal p.2)

private def pathWord : List (Move × Answer) → List Nat
  | [] => []
  | (_, a) :: t => ansWord a ++ pathWord t

private def playRegs : List (Move × Answer) → List Val → List Val
  | [], Γ => Γ
  | (_, a) :: t, Γ => playRegs t (flatRegs (retVal a) (retVal a :: Γ))

private theorem moveCode_some {g : GState} {Γ : List Val} {m : Move} (hl : m.legal g)
    (hh : ∀ k ∈ g.held, Val.own (.ord k) ∈ Γ) : ∃ c, moveCode true Γ m = some (c, Γ) := by
  cases m with
  | alloc => exact ⟨_, rfl⟩
  | close k => exact ⟨_, rfl⟩
  | req p k =>
      obtain ⟨x, hx⟩ := findOwn_some (hh k hl)
      exact ⟨.req p x, by simp [moveCode, hx, take_true_snd]⟩
  | gen k =>
      obtain ⟨x, hx⟩ := findOwn_some (hh k hl)
      exact ⟨.gen x, by simp [moveCode, hx]⟩
  | rekey k =>
      obtain ⟨x, hx⟩ := findOwn_some (hh k hl)
      exact ⟨.rekey x, by simp [moveCode, hx]⟩

private theorem pinv_next {g g' : GState} {Γ : List Val} {v : Val} (inv : PInv g Γ)
    (wf : GWf g') (hv : v.ownersOk (okC g') = true) (hΓ : ∀ u ∈ Γ, u.ownersOk (okC g') = true)
    (hh : ∀ k ∈ g'.held, k ∈ v.labels ∨ k ∈ g.held) : PInv g' (flatRegs v (v :: Γ)) := by
  refine ⟨wf, flatRegs_ok v _ hv (List.forall_mem_cons.2 ⟨hv, hΓ⟩), fun k hk => ?_⟩
  rcases hh k hk with hk | hk
  · exact flatRegs_labels v _ List.mem_cons_self k hk
  · exact flatRegs_mem (List.mem_cons_of_mem _ (inv.holds k hk))

/-- The probe plays a common trace: each move, then the flattening of its value. -/
private theorem play_run {V : Variant} (hV : V.mode = .reference) (hS : V.share = true)
    (fin : List Val → Code) {g g' : GState} {t : List (Move × Answer)} (hp : MPath V g t g') :
    ∀ {Γ : List Val}, PInv g Γ →
      Reach V ⟨g.heap, [], Γ, .eval (play true (pathVals t) Γ fin), []⟩ (pathWord t)
        ⟨g'.heap, [], playRegs t Γ, .eval (fin (playRegs t Γ)), []⟩ ∧
      PInv g' (playRegs t Γ) := by
  induction hp with
  | nil g => exact fun inv => ⟨Reach.refl _ _, inv⟩
  | @cons g g₁ g'' m a t s _ ih =>
      intro Γ inv
      obtain ⟨w, v, N, O, rfl⟩ := (gstep_isSome s).1 rfl
      obtain ⟨c, hc⟩ := moveCode_some s.1 inv.holds
      obtain ⟨r₁, wf, hv, hΓ⟩ := move_run hV hS inv hc
        (flat true v 0 (v :: Γ) fun Γ₂ => play true (pathVals t) Γ₂ fin) s
      have inv₁ := pinv_next inv wf hv hΓ (gstep_ret s).2.2
      obtain ⟨r₃, inv₂⟩ := ih inv₁
      have hplay : play true (pathVals ((m, .ret w v N O) :: t)) Γ fin =
          .seq c (flat true v 0 (v :: Γ) fun Γ₂ => play true (pathVals t) Γ₂ fin) := by
        simp only [pathVals, List.map_cons, retVal, play, hc]
      rw [hplay]
      exact ⟨r₁.trans ((flat_run hS v 0 (v :: Γ) _ g₁.heap [] [] rfl).trans r₃), inv₂⟩

/-- The last move and the test, as `probe` writes them. -/
private def finCode (m : Move) (tst : Code) (Γ : List Val) : Code :=
  match moveCode true Γ m with
  | some (c, _) => .seq c tst
  | none => .loop

private theorem finCode_eq {m : Move} {tst : Code} {Γ Γ₁ : List Val} {c : Code}
    (h : moveCode true Γ m = some (c, Γ₁)) : finCode m tst Γ = .seq c tst := by
  simp [finCode, h]

/-- One side of the probe: the first answer, the common trace, the last move. -/
private theorem probe_side {V : Variant} (hV : V.mode = .reference) (hS : V.share = true)
    {e : Code} (he : e.fwdFree = true) {w₀ : List Nat} {v₀ : Val} {N₀ : Nat} {O₀ : List Nat}
    {g : GState} (s : Start V e (.ret w₀ v₀ N₀ O₀) (some g)) {t : List (Move × Answer)}
    {g' : GState} (hp : MPath V g t g') {m : Move} {b : Answer} {og : Option GState}
    (hs : GStep V g' m b og) (tst : Code) :
    ∃ d', Reach V (init [] (.seq e (probe true v₀ (pathVals t) m tst))) (w₀ ++ pathWord t) d' ∧
      After V d' tst b := by
  obtain ⟨n₀, run₀, ov⟩ := start_seg hV he (probe true v₀ (pathVals t) m tst) s
  obtain ⟨w', hp₀, v', ha, rfl⟩ := start_some s
  simp only [Answer.ret.injEq] at ha
  obtain ⟨-, rfl, -, -⟩ := ha
  have hreg : ∀ u ∈ [v₀], u.ownersOk (okC ⟨hp₀, [], v₀.labels⟩) = true := ov.clean.regs
  have inv₀ : PInv ⟨hp₀, [], v₀.labels⟩ (flatRegs v₀ [v₀]) :=
    ⟨ov.wf, flatRegs_ok v₀ _ (hreg v₀ (List.mem_singleton_self _)) hreg,
      fun k hk => flatRegs_labels v₀ _ (List.mem_singleton_self _) k hk⟩
  have r₀ : Reach V (init [] (.seq e (probe true v₀ (pathVals t) m tst))) w₀
      ⟨hp₀, [], [v₀], .eval (flat true v₀ 0 [v₀] fun Γ₀ =>
        play true (pathVals t) Γ₀ (finCode m tst)), []⟩ := ⟨n₀, run₀⟩
  have r₁ := flat_run hS v₀ 0 [v₀] (fun Γ₀ => play true (pathVals t) Γ₀ (finCode m tst)) hp₀
    [] [] rfl
  obtain ⟨r₂, inv⟩ := play_run hV hS (finCode m tst) hp inv₀
  obtain ⟨c, hc⟩ := moveCode_some hs.1 inv.holds
  rw [finCode_eq hc] at r₂
  refine ⟨_, r₀.trans (r₁.trans r₂), ?_⟩
  have mv := move_run hV hS inv hc tst hs
  rcases b with ⟨w, v, N, O⟩ | ⟨w, a'⟩ | _ <;> rcases og with _ | g''
  · exact mv.elim
  · obtain ⟨r, -, -, -⟩ := mv
    obtain ⟨hl, ho, -⟩ := gstep_ret hs
    exact ⟨g''.heap, _, r, hl, ho⟩
  · exact mv
  · exact mv.elim
  · exact mv
  · exact mv.elim

/-! ## Completeness -/

private theorem start_after {V : Variant} (hV : V.mode = .reference) {e : Code}
    (he : e.fwdFree = true) (K : Code) {a : Answer} {og : Option GState} (s : Start V e a og) :
    After V (init [] (.seq e K)) K a := by
  have r := start_seg hV he K s
  rcases a with ⟨w, v, N, O⟩ | ⟨w, a'⟩ | _ <;> rcases og with _ | g
  · exact r.elim
  · obtain ⟨n, run, -⟩ := r
    obtain ⟨w', hp, v', ha, rfl⟩ := start_some s
    simp only [Answer.ret.injEq] at ha
    obtain ⟨-, rfl, rfl, rfl⟩ := ha
    exact ⟨hp, [], ⟨n, run⟩, rfl, rfl⟩
  · obtain ⟨n, D, run, hc⟩ := r
    exact ⟨D, ⟨n, run⟩, hc⟩
  · exact r.elim
  · exact r
  · exact r.elim

private theorem probe_sep {V : Variant} (hV : V.mode = .reference) (hS : V.share = true)
    {e₁ e₂ : Code} (h₁ : e₁.fwdFree = true) (h₂ : e₂.fwdFree = true) {w₀ : List Nat} {v₀ : Val}
    {N₀ : Nat} {O₀ : List Nat} {g₁ g₂ : GState}
    (s₁ : Start V e₁ (.ret w₀ v₀ N₀ O₀) (some g₁)) (s₂ : Start V e₂ (.ret w₀ v₀ N₀ O₀) (some g₂))
    {t : List (Move × Answer)} {g₁' g₂' : GState} (p₁ : MPath V g₁ t g₁')
    (p₂ : MPath V g₂ t g₂') {m : Move} {b₁ b₂ : Answer} {og₁ og₂ : Option GState}
    (t₁ : GStep V g₁' m b₁ og₁) (t₂ : GStep V g₂' m b₂ og₂) (hb : b₁ ≠ b₂) :
    ∃ K, Sep V (init [] (.seq e₁ K)) (init [] (.seq e₂ K)) := by
  obtain ⟨d₁, r₁, a₁⟩ := probe_side hV hS h₁ s₁ p₁ t₁ (viewTest b₁ b₂)
  obtain ⟨d₂, r₂, a₂⟩ := probe_side hV hS h₂ s₂ p₂ t₂ (viewTest b₁ b₂)
  exact ⟨_, Sep.prefix r₁ r₂ (test_sep hS hb a₁ a₂)⟩

/-- Unequal view trees are separated by a continuation. -/
private theorem tree_sep {V : Variant} (hV : V.mode = .reference) (hS : V.share = true)
    {e₁ e₂ : Code} (h₁ : e₁.fwdFree = true) (h₂ : e₂.fwdFree = true)
    (hne : viewTree V e₁ ≠ viewTree V e₂) :
    ∃ K, Sep V (init [] (.seq e₁ K)) (init [] (.seq e₂ K)) := by
  obtain ⟨a₁, og₁, s₁⟩ := Start.total V e₁
  obtain ⟨a₂, og₂, s₂⟩ := Start.total V e₂
  by_cases ha : a₁ = a₂
  · subst ha
    have i₁ := start_isSome s₁
    have i₂ := start_isSome s₂
    rcases og₁ with _ | g₁ <;> rcases og₂ with _ | g₂
    · exfalso
      apply hne
      ext x
      rw [mem_viewTree_none s₁, mem_viewTree_none s₂]
    · exact absurd (i₁.2 (i₂.1 rfl)) (by simp)
    · exact absurd (i₂.2 (i₁.1 rfl)) (by simp)
    · obtain ⟨w, hp₁, v, ha₁, rfl⟩ := start_some s₁
      obtain ⟨w', hp₂, v', ha₂, rfl⟩ := start_some s₂
      have hv : v' = v := by
        have := ha₂.symm.trans ha₁
        simp only [Answer.ret.injEq] at this
        exact this.2.1
      subst hv ha₁
      have hd : ∃ t, ¬ (Tr V ⟨hp₁, [], v'.labels⟩ t ↔ Tr V ⟨hp₂, [], v'.labels⟩ t) := by
        by_contra hc
        apply hne
        ext x
        rw [mem_viewTree_some s₁, mem_viewTree_some s₂]
        exact and_congr_right fun _ => not_not.1 fun hn => hc ⟨x.2, hn⟩
      obtain ⟨t, ht⟩ := hd
      by_cases ht₁ : Tr V ⟨hp₁, [], v'.labels⟩ t
      · obtain ⟨pre, g₁', g₂', m, b₁, b₂, og₁, og₂, p₁, p₂, t₁, t₂, hb⟩ :=
          first_diff (g₁ := ⟨hp₁, [], v'.labels⟩) (g₂ := ⟨hp₂, [], v'.labels⟩) t rfl ht₁
            fun h => ht ⟨fun _ => h, fun _ => ht₁⟩
        exact probe_sep hV hS h₁ h₂ s₁ s₂ p₁ p₂ t₁ t₂ hb
      · have ht₂ : Tr V ⟨hp₂, [], v'.labels⟩ t := by
          by_contra ht₂
          exact ht ⟨fun h => absurd h ht₁, fun h => absurd h ht₂⟩
        obtain ⟨pre, g₂', g₁', m, b₂, b₁, og₂, og₁, p₂, p₁, t₂, t₁, hb⟩ :=
          first_diff (g₁ := ⟨hp₂, [], v'.labels⟩) (g₂ := ⟨hp₁, [], v'.labels⟩) t rfl ht₂ ht₁
        exact probe_sep hV hS h₁ h₂ s₁ s₂ p₁ p₂ t₁ t₂ (Ne.symm hb)
  · exact ⟨viewTest a₁ a₂, test_sep hS ha (start_after hV h₁ _ s₁) (start_after hV h₂ _ s₂)⟩

/-- Completeness of the view tree with sharing registers: in reference mode, contextually
equivalent programs without `fwd` have equal view trees. -/
theorem view_complete {V : Variant} (hV : V.mode = .reference) (hS : V.share = true)
    {e₁ e₂ : Code} (h₁ : e₁.fwdFree = true) (h₂ : e₂.fwdFree = true)
    (h : CtxEquiv V e₁ e₂) : viewTree V e₁ = viewTree V e₂ := by
  by_contra hne
  obtain ⟨K, hK⟩ := tree_sep hV hS h₁ h₂ hne
  apply hK
  intro o
  have := h K o
  rw [halts_iff, halts_iff] at this
  exact this

/-- Full abstraction of the view tree with sharing registers: in reference mode, programs
without `fwd` are contextually equivalent exactly when their view trees are equal. -/
theorem view_full_abstraction {V : Variant} (hV : V.mode = .reference) (hS : V.share = true)
    {e₁ e₂ : Code} (h₁ : e₁.fwdFree = true) (h₂ : e₂.fwdFree = true) :
    CtxEquiv V e₁ e₂ ↔ viewTree V e₁ = viewTree V e₂ :=
  ⟨view_complete hV hS h₁ h₂, view_sound hV h₁ h₂⟩

/-- Full abstraction for every program, with sharing registers: in reference mode, two
programs are contextually equivalent exactly when their erasures have equal view trees.
Forwarding is invisible to halting observations (`ctxEquiv_erase`). -/
theorem view_full_abstraction_all {V : Variant} (hV : V.mode = .reference)
    (hS : V.share = true) (e₁ e₂ : Code) :
    CtxEquiv V e₁ e₂ ↔ viewTree V e₁.erase = viewTree V e₂.erase :=
  (ctxEquiv_erase hV e₁ e₂).trans
    (view_full_abstraction hV hS (fwdFree_erase e₁) (fwdFree_erase e₂))

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.flat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.flat

/-- info: 'Minerva.Affect.OnceEta.findOwn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.findOwn

/-- info: 'Minerva.Affect.OnceEta.moveCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.moveCode

/-- info: 'Minerva.Affect.OnceEta.play' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.play

/-- info: 'Minerva.Affect.OnceEta.viewTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.viewTest

/-- info: 'Minerva.Affect.OnceEta.probe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.probe

/-- info: 'Minerva.Affect.OnceEta.view_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.view_complete

/-- info: 'Minerva.Affect.OnceEta.view_full_abstraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.view_full_abstraction

/-- info: 'Minerva.Affect.OnceEta.view_full_abstraction_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.view_full_abstraction_all
