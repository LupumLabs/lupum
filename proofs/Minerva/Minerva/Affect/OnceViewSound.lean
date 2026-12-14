import Minerva.Affect.OnceErase
import Minerva.Affect.OnceViewCtx

set_option autoImplicit false

/-!
# The one-shot machine: equal view trees give contextual equivalence

`view_sound`: in reference mode, two programs without `fwd` whose view trees are equal have
the same halting observation under every continuation. `view_sound_all` drops the condition:
for any two programs, equal view trees of their erasures suffice (`ctxEquiv_erase`). The proof follows the run of one side
and builds the run of the other. At a configuration where the context has control, the two
sides have the same registers, control, stack and cells and lie over equivalent game states
(`Over`, `GEq`). A context step keeps this (`ctx_step`). A request of a value entry is one
move of the game on each side (`req_seg`); equivalent states answer it alike (`GEq.step`): a
return leads back to related configurations, an absorbing outcome ends both runs with the same
observation (`drain`), and divergence contradicts the given halting run. Induction on the
length of the given run. `start_seg` supplies the first related pair.

Method in print: interface preservation at the points where the context has control
(Patrignani and Clarke, Computer Languages, Systems and Structures 42 (2015), Lemma 1; cited).
The game, its view and this proof are for this machine: not found in print; ours.
-/

namespace Minerva.Affect.OnceEta

private theorem halt_same {V : Variant} {D₁ D₂ : Cfg} (sm : Same D₁ D₂) (h : step V D₁ = none) :
    step V D₂ = none := by
  rw [halt_iff] at h ⊢
  rw [sm.stack, sm.ctl]
  exact h

private theorem qerase_ctl_same {D₁ D₂ : Cfg} (sm : Same D₁ D₂) :
    (qerase D₂).ctl = (qerase D₁).ctl := by
  simp only [qerase, sm.ctl, sm.priv]

private theorem qerase_ctl_done {d : Cfg} {a : Abs} (h : d.ctl = .done a) :
    (qerase d).ctl = .done a := by
  simp only [qerase, h, Ctl.erase]

/-- Both sides reach the same absorbing outcome after the same events: the given halting run
of the first side has that observation, and the second side halts with it. -/
private theorem abs_end {V : Variant} {D₁ D₂ X₁ X₂ E₁ : Cfg} {n n₁ n₂ : Nat} {w w₁ : List Nat}
    {a : Abs} (run : Steps V n D₁ w E₁) (halt : step V E₁ = none)
    (r₁ : Steps V n₁ D₁ w₁ X₁) (c₁ : X₁.ctl = .done a)
    (r₂ : Steps V n₂ D₂ w₁ X₂) (c₂ : X₂.ctl = .done a) :
    ∃ E₂, Stops V D₂ w E₂ ∧ (qerase E₂).ctl = (qerase E₁).ctl := by
  obtain ⟨Y₁, st₁, hY₁⟩ := drain V c₁
  obtain ⟨Y₂, st₂, hY₂⟩ := drain V c₂
  obtain ⟨hw, hE⟩ := Stops.unique ⟨⟨n, run⟩, halt⟩ (Stops.prepend r₁ st₁)
  subst hE
  refine ⟨Y₂, ?_, ?_⟩
  · rw [hw]
    exact Stops.prepend r₂ st₂
  · rw [qerase_ctl_done hY₁, qerase_ctl_done hY₂]

/-- The run of one side, from related configurations, is matched by the other side. -/
theorem sound_run {V : Variant} (hV : V.mode = .reference) :
    ∀ (n : Nat) {D₁ D₂ : Cfg} {g₁ g₂ : GState} {F : Nat → Option Entry} {w : List Nat}
      {E₁ : Cfg}, Over D₁ g₁ F → Over D₂ g₂ F → GEq V g₁ g₂ → Same D₁ D₂ →
      Steps V n D₁ w E₁ → step V E₁ = none →
      ∃ E₂, Stops V D₂ w E₂ ∧ (qerase E₂).ctl = (qerase E₁).ctl := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D₁ D₂ g₁ g₂ F w E₁ o₁ o₂ ge sm run halt
    cases hs : step V D₁ with
    | none =>
        cases run with
        | refl => exact ⟨D₂, ⟨⟨0, Steps.refl _⟩, halt_same sm hs⟩, qerase_ctl_same sm⟩
        | cons h _ => rw [hs] at h; cases h
    | some r =>
        obtain ⟨l, D₁'⟩ := r
        by_cases hv : ∃ p k, D₁.ctl = .req p (.ord k) ∧ k ∉ g₁.ctx
        · -- a request of a value entry: one move of the game on each side
          obtain ⟨p, k, hc, hk⟩ := hv
          have hheld : k ∈ g₁.held := by
            have := o₁.clean.ctl
            rw [hc] at this
            simp only [Ctl.ownersOk, okC, Bool.or_eq_true, List.contains_iff_mem] at this
            exact this.resolve_left hk
          obtain ⟨a, og₁, s₁⟩ := GStep.total V (g := g₁) (m := .req p k) hheld
          obtain ⟨og₂, s₂, hge⟩ := ge.step s₁
          have r₁ := req_seg hV o₁ hc hk s₁
          have r₂ := req_seg hV o₂ (sm.ctl.trans hc) (ge.ctx ▸ hk) s₂
          rcases a with ⟨w₁, v, N, O⟩ | ⟨w₁, a'⟩ | _
          · rcases og₁ with _ | g₁'
            · exact r₁.elim
            · rcases og₂ with _ | g₂'
              · exact hge.elim
              · obtain ⟨n₁, hn₁, run₁, o₁'⟩ := r₁
                obtain ⟨n₂, _, run₂, o₂'⟩ := r₂
                obtain ⟨hle, w', rest, hw⟩ := Steps.rest run halt run₁
                have sm' : Same { D₁ with heap := patchHeap F g₁'.heap, ctl := .val v }
                    { D₂ with heap := patchHeap F g₂'.heap, ctl := .val v } :=
                  ⟨sm.regs, rfl, sm.stack, sm.priv⟩
                obtain ⟨E₂, st, hq⟩ := ih (n - n₁) (by omega) o₁' o₂' hge sm' rest halt
                exact ⟨E₂, hw ▸ Stops.prepend run₂ st, hq⟩
          · rcases og₁ with _ | g₁'
            · rcases og₂ with _ | g₂'
              · obtain ⟨n₁, X₁, run₁, c₁⟩ := r₁
                obtain ⟨n₂, X₂, run₂, c₂⟩ := r₂
                exact abs_end run halt run₁ c₁ run₂ c₂
              · exact hge.elim
            · exact r₁.elim
          · rcases og₁ with _ | g₁'
            · exact (r₁ n w E₁ run halt).elim
            · exact r₁.elim
        · -- a step of the context
          have hreq : ∀ p k, D₁.ctl = .req p (.ord k) → k ∈ g₁.ctx := by
            intro p k hc
            by_contra hk
            exact hv ⟨p, k, hc, hk⟩
          obtain ⟨D₂', g₁', g₂', F', s₂, o₁', o₂', ge', sm'⟩ := ctx_step hV o₁ o₂ ge sm hs hreq
          cases run with
          | refl => rw [hs] at halt; cases halt
          | cons h rest =>
              rw [hs] at h
              cases h
              obtain ⟨E₂, st, hq⟩ := ih _ (Nat.lt_succ_self _) o₁' o₂' ge' sm' rest halt
              exact ⟨E₂, Stops.prepend (Steps.one s₂) st, hq⟩

/-- One direction of the equivalence, for one continuation. -/
theorem view_sound_halts {V : Variant} (hV : V.mode = .reference) {e₁ e₂ : Code}
    (h₁ : e₁.fwdFree = true) (h₂ : e₂.fwdFree = true) (h : viewTree V e₁ = viewTree V e₂)
    (K : Code) (o : Ctl × List Nat) : Halts V (.seq e₁ K) o → Halts V (.seq e₂ K) o := by
  rw [halts_iff, halts_iff]
  rintro ⟨w, E₁, st, rfl⟩
  obtain ⟨a, og₁, s₁⟩ := Start.total V e₁
  obtain ⟨og₂, s₂, hge⟩ := viewTree_start h s₁
  have r₁ := start_seg hV h₁ K s₁
  have r₂ := start_seg hV h₂ K s₂
  obtain ⟨⟨n, run⟩, halt⟩ := st
  rcases a with ⟨w₁, v, N, O⟩ | ⟨w₁, a'⟩ | _
  · rcases og₁ with _ | g₁
    · exact r₁.elim
    · rcases og₂ with _ | g₂
      · exact hge.elim
      · obtain ⟨n₁, run₁, o₁⟩ := r₁
        obtain ⟨n₂, run₂, o₂⟩ := r₂
        obtain ⟨_, w', rest, hw⟩ := Steps.rest run halt run₁
        obtain ⟨E₂, st₂, hq⟩ :=
          sound_run hV (n - n₁) o₁ o₂ hge ⟨rfl, rfl, rfl, rfl⟩ rest halt
        exact ⟨w, E₂, hw ▸ Stops.prepend run₂ st₂, by rw [hq]⟩
  · rcases og₁ with _ | g₁
    · rcases og₂ with _ | g₂
      · obtain ⟨n₁, X₁, run₁, c₁⟩ := r₁
        obtain ⟨n₂, X₂, run₂, c₂⟩ := r₂
        obtain ⟨E₂, st₂, hq⟩ := abs_end run halt run₁ c₁ run₂ c₂
        exact ⟨w, E₂, st₂, by rw [hq]⟩
      · exact hge.elim
    · exact r₁.elim
  · rcases og₁ with _ | g₁
    · exact (r₁ n w E₁ run halt).elim
    · exact r₁.elim

/-- Soundness of the view tree: in reference mode, programs without `fwd` that have equal view
trees are contextually equivalent. -/
theorem view_sound {V : Variant} (hV : V.mode = .reference) {e₁ e₂ : Code}
    (h₁ : e₁.fwdFree = true) (h₂ : e₂.fwdFree = true) (h : viewTree V e₁ = viewTree V e₂) :
    CtxEquiv V e₁ e₂ :=
  fun K o => ⟨view_sound_halts hV h₁ h₂ h K o, view_sound_halts hV h₂ h₁ h.symm K o⟩

/-- Soundness for every program: in reference mode, programs whose erasures have equal view
trees are contextually equivalent. Forwarding is invisible to halting observations
(`ctxEquiv_erase`), so no condition on the programs remains. -/
theorem view_sound_all {V : Variant} (hV : V.mode = .reference) {e₁ e₂ : Code}
    (h : viewTree V e₁.erase = viewTree V e₂.erase) : CtxEquiv V e₁ e₂ :=
  (ctxEquiv_erase hV e₁ e₂).2 (view_sound hV (fwdFree_erase e₁) (fwdFree_erase e₂) h)

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.sound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.sound_run

/-- info: 'Minerva.Affect.OnceEta.view_sound_halts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.view_sound_halts

/-- info: 'Minerva.Affect.OnceEta.view_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.view_sound

/-- info: 'Minerva.Affect.OnceEta.view_sound_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.view_sound_all
