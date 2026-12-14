import Minerva.Affect.OnceRun
import Minerva.Affect.OnceClean

set_option autoImplicit false

/-!
# The one-shot machine: halting observations do not see forwarding

`halts_erase`: in reference mode a closing program and its erasure (`Code.erase`: every
`fwd x` becomes `ret x`) have the same halting observations. This is the landed `eta_obs`
(`OnceEta.lean`) read through `Halts`: the finite runs of the two correspond with the same
visible word and the erased endpoint, a halted configuration erases to a halted one, and the
observation already erases its end control. Hence contextual equivalence of two programs is
contextual equivalence of their erasures (`ctxEquiv_erase`), and erased code has no `fwd`
(`fwdFree_erase`).
-/

namespace Minerva.Affect.OnceEta

open MinervaOrder.Spine
open Minerva.Transition.RankedProjection

theorem fwdFree_erase (c : Code) : c.erase.fwdFree = true := by
  induction c <;> simp_all [Code.erase, Code.fwdFree]

theorem erase_of_fwdFree {c : Code} (h : c.fwdFree = true) : c.erase = c := by
  induction c <;> simp_all [Code.erase, Code.fwdFree]

theorem erase_erase (c : Code) : c.erase.erase = c.erase :=
  erase_of_fwdFree (fwdFree_erase c)

/-! ## Label words and runs -/

/-- The public events of a concrete label word. -/
private def evs : List (Option Lab) → List Nat
  | [] => []
  | l :: ls => events l ++ evs ls

/-- The public events of a semantic label word. -/
private def evsL : List Lab → List Nat
  | [] => []
  | a :: ls => events (some a) ++ evsL ls

private theorem evsL_visible (ls : List (Option Lab)) : evsL (visible ls) = evs ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      cases l with
      | none => rw [visible_cons_none, ih]; rfl
      | some a => rw [visible_cons_some]; simp only [evsL, evs, ih]

/-- A run from a well-formed configuration is a concrete path with the same events. -/
private theorem steps_path {V : Variant} (hV : V.mode = .reference) {n : Nat} {d d' : Cfg}
    {w : List Nat} (h : Steps V n d w d') :
    ∀ hd : WF d, ∃ (ls : List (Option Lab)) (hd' : WF d'),
      (concrete V).Path ls ⟨d, hd⟩ ⟨d', hd'⟩ ∧ evs ls = w := by
  induction h with
  | refl d => exact fun hd => ⟨[], hd, LTS.Path.nil _, rfl⟩
  | @cons k d₀ d₁ d₂ l w hs _ ih =>
      intro hd
      obtain ⟨ls, hd₂, p, rfl⟩ := ih (wf_step hV hd hs)
      exact ⟨l :: ls, hd₂,
        LTS.Path.cons (T := concrete V) (q := ⟨d₁, wf_step hV hd hs⟩) hs p, rfl⟩

/-- A concrete path is a run. -/
private theorem path_steps {V : Variant} {ls : List (Option Lab)} {d e : Good}
    (p : (concrete V).Path ls d e) : Steps V ls.length d.1 (evs ls) e.1 := by
  induction p with
  | nil => exact Steps.refl _
  | cons h _ ih => exact Steps.cons h ih

/-- A source path is a run. -/
private theorem spath_steps {V : Variant} {ls : List Lab} {c c' : Cfg}
    (p : (source V).Path ls c c') : Steps V ls.length c (evsL ls) c' := by
  induction p with
  | nil => exact Steps.refl _
  | cons h _ ih => exact Steps.cons h ih

/-! ## Halted configurations -/

/-- A halted configuration erases to a halted one. -/
private theorem halt_qerase {V : Variant} {e : Cfg} (h : step V e = none) :
    step V (qerase e) = none := by
  obtain ⟨hs, hc⟩ := (halt_iff V e).1 h
  refine (halt_iff V _).2 ⟨by simp [qerase, hs, eraseStack], ?_⟩
  rcases hc with ⟨v, hv⟩ | ⟨a, ha⟩
  · exact Or.inl ⟨v.erase e.priv, by simp [qerase, hv, Ctl.erase]⟩
  · exact Or.inr ⟨a, by simp [qerase, ha, Ctl.erase]⟩

/-- The observed control is already erased. -/
private theorem qerase_qerase_ctl (d : Cfg) : (qerase (qerase d)).ctl = (qerase d).ctl := by
  change (d.ctl.erase d.priv).erase [] = d.ctl.erase d.priv
  cases d.ctl <;> simp [Ctl.erase, erase_erase, erase_nil, root_nil]

private theorem step_none_of_terminal {V : Variant} (hV : V.mode = .reference) {e : Good}
    (h : (concrete V).Terminal e) : step V e.1 = none := by
  cases hs : step V e.1 with
  | none => rfl
  | some q => exact (h q.1 ⟨q.2, wf_step hV e.2 hs⟩ hs).elim

private theorem terminal_source {V : Variant} {c : Cfg} (h : step V c = none) :
    (source V).Terminal c := by
  intro a c' hc
  change step V c = _ at hc
  rw [h] at hc
  cases hc

private theorem nil_ok : ∀ x ∈ ([] : List Entry), ∀ v ∈ x.env, v.Ok 0 := by simp

/-! ## Halting runs -/

/-- A halting run of a program erases to a halting run of its erasure. -/
private theorem stops_erase {V : Variant} (hV : V.mode = .reference) {K : Code} {w : List Nat}
    {e : Cfg} (h : Stops V (init [] K) w e) : Stops V (init [] K.erase) w (qerase e) := by
  obtain ⟨⟨n, hn⟩, he⟩ := h
  obtain ⟨ls, hd, p, rfl⟩ := steps_path hV hn (init_wf nil_ok K)
  have sp := (eta_obs hV nil_ok K).1 p
  refine ⟨⟨(visible ls).length, ?_⟩, halt_qerase he⟩
  rw [← evsL_visible]
  exact spath_steps sp

/-- A halting run of the erasure is the erasure of a halting run of the program. -/
private theorem stops_of_erase {V : Variant} (hV : V.mode = .reference) {K : Code}
    {w : List Nat} {c : Cfg} (h : Stops V (init [] K.erase) w c) :
    ∃ e, Stops V (init [] K) w e ∧ qerase e = c := by
  obtain ⟨⟨n, hn⟩, hc⟩ := h
  obtain ⟨ls, hd, p, rfl⟩ := steps_path hV hn (init_wf nil_ok K.erase)
  have sp := (eta_obs hV nil_ok K.erase).1 p
  rw [erase_erase] at sp
  obtain ⟨ls', e, p', he⟩ :=
    (eta_obs hV nil_ok K).2.2.1.2 ⟨_, _, sp, terminal_source (halt_qerase hc)⟩
  have hst : Stops V (init [] K) (evs ls') e.1 :=
    ⟨⟨_, path_steps p'⟩, step_none_of_terminal hV he⟩
  obtain ⟨hw, hce⟩ := Stops.unique ⟨⟨n, hn⟩, hc⟩ (stops_erase hV hst)
  exact ⟨e.1, by rw [hw]; exact hst, hce.symm⟩

/-- In reference mode a closing program and its erasure have the same halting observations. -/
theorem halts_erase {V : Variant} (hV : V.mode = .reference) (K : Code) (o : Ctl × List Nat) :
    Halts V K o ↔ Halts V K.erase o := by
  rw [halts_iff, halts_iff]
  constructor
  · rintro ⟨w, e, h, rfl⟩
    exact ⟨w, qerase e, stops_erase hV h, by rw [qerase_qerase_ctl]⟩
  · rintro ⟨w, c, h, rfl⟩
    obtain ⟨e, h', rfl⟩ := stops_of_erase hV h
    exact ⟨w, e, h', by rw [qerase_qerase_ctl]⟩

/-- In reference mode two programs are contextually equivalent exactly when their erasures
are. -/
theorem ctxEquiv_erase {V : Variant} (hV : V.mode = .reference) (e₁ e₂ : Code) :
    CtxEquiv V e₁ e₂ ↔ CtxEquiv V e₁.erase e₂.erase := by
  have key : ∀ e K o, Halts V (.seq e K) o ↔ Halts V (.seq e.erase K.erase) o :=
    fun e K o => halts_erase hV (.seq e K) o
  have key' : ∀ e K o, Halts V (.seq e.erase K) o ↔ Halts V (.seq e K.erase) o := by
    intro e K o
    rw [key e.erase K o, key e K.erase o]
    simp only [erase_erase]
  constructor
  · intro h K o
    rw [key' e₁ K o, key' e₂ K o]
    exact h K.erase o
  · intro h K o
    rw [key e₁ K o, key e₂ K o]
    exact h K.erase o

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.fwdFree_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.fwdFree_erase

/-- info: 'Minerva.Affect.OnceEta.erase_of_fwdFree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.erase_of_fwdFree

/-- info: 'Minerva.Affect.OnceEta.erase_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.erase_erase

/-- info: 'Minerva.Affect.OnceEta.halts_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.halts_erase

/-- info: 'Minerva.Affect.OnceEta.ctxEquiv_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.ctxEquiv_erase
