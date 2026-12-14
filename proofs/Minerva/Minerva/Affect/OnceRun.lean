import Minerva.Affect.OnceEta
import Minerva.Affect.OnceTree

set_option autoImplicit false

/-!
# The one-shot machine: finite runs, halting observation and contextual equivalence

`Steps V n d w d'` is the graph of `n` steps of the landed `step` with the word of public
events. `Halts` is the fuel-free halting observation stated through the landed fuelled run
`Examples.runT`: some fuel makes the run stop. `halts_iff` is the bridge to `Steps`.
`CtxEquiv` compares two programs under every closing continuation. `Cfg.under` appends frames
below the stack; a run does not read them (`step_under`).
-/

namespace Minerva.Affect.OnceEta

/-- The public events of a step label. -/
def events : Option Lab → List Nat
  | some (.emit n) => [n]
  | _ => []

/-- `n` steps from `d` reach `d'` and emit the word `w`. -/
inductive Steps (V : Variant) : Nat → Cfg → List Nat → Cfg → Prop
  | refl (d : Cfg) : Steps V 0 d [] d
  | cons {n : Nat} {d d' d'' : Cfg} {l : Option Lab} {w : List Nat} :
      step V d = some (l, d') → Steps V n d' w d'' → Steps V (n + 1) d (events l ++ w) d''

/-- `d` runs to the halted configuration `e` with events `w`. -/
def Stops (V : Variant) (d : Cfg) (w : List Nat) (e : Cfg) : Prop :=
  (∃ n, Steps V n d w e) ∧ step V e = none

/-- `d` never halts. -/
def Spins (V : Variant) (d : Cfg) : Prop :=
  ∀ n w d', Steps V n d w d' → step V d' ≠ none

/-- Halting ground observation of a closing program: some fuel makes the fuelled run stop
with end control and events `o`. No step bound enters the observation. -/
def Halts (V : Variant) (K : Code) (o : Ctl × List Nat) : Prop :=
  ∃ n, step V (Examples.runT V n (init [] K) []).1 = none ∧
    ((qerase (Examples.runT V n (init [] K) []).1).ctl, (Examples.runT V n (init [] K) []).2) = o

/-- Contextual equivalence of two programs: equal halting observations under every
continuation `K`, which receives the result in register 0. -/
def CtxEquiv (V : Variant) (e₁ e₂ : Code) : Prop :=
  ∀ K o, Halts V (.seq e₁ K) o ↔ Halts V (.seq e₂ K) o

/-- Append frames below the stack. -/
def Cfg.under (B : List Frame) (d : Cfg) : Cfg := { d with stack := d.stack ++ B }

/-! ## Runs -/

theorem Steps.one {V : Variant} {d d' : Cfg} {l : Option Lab} (h : step V d = some (l, d')) :
    Steps V 1 d (events l) d' := by
  simpa using Steps.cons h (Steps.refl d')

theorem Steps.trans {V : Variant} {m n : Nat} {d d' d'' : Cfg} {w₁ w₂ : List Nat}
    (h₁ : Steps V m d w₁ d') (h₂ : Steps V n d' w₂ d'') : Steps V (m + n) d (w₁ ++ w₂) d'' := by
  induction h₁ with
  | refl => simpa using h₂
  | @cons k d₀ d₁ d₂ l w hs _ ih =>
      rw [show k + 1 + n = k + n + 1 by omega, List.append_assoc]
      exact Steps.cons hs (ih h₂)

/-- Runs are deterministic. -/
theorem Steps.det {V : Variant} {n : Nat} {d d₁ d₂ : Cfg} {w₁ w₂ : List Nat}
    (h₁ : Steps V n d w₁ d₁) (h₂ : Steps V n d w₂ d₂) : w₁ = w₂ ∧ d₁ = d₂ := by
  induction h₁ generalizing w₂ d₂ with
  | refl => cases h₂; exact ⟨rfl, rfl⟩
  | cons hs _ ih =>
      cases h₂ with
      | cons hs' h' =>
          rw [hs] at hs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
          obtain ⟨rfl, rfl⟩ := ih h'
          exact ⟨rfl, rfl⟩

theorem Steps.split {V : Variant} {m n : Nat} {d d'' : Cfg} {w : List Nat}
    (h : Steps V (m + n) d w d'') :
    ∃ w₁ w₂ d', Steps V m d w₁ d' ∧ Steps V n d' w₂ d'' ∧ w = w₁ ++ w₂ := by
  induction m generalizing d w with
  | zero => exact ⟨[], w, d, Steps.refl d, by simpa using h, (List.nil_append w).symm⟩
  | succ m ih =>
      rw [show m + 1 + n = m + n + 1 by omega] at h
      cases h with
      | cons hs h' =>
          obtain ⟨w₁, w₂, d', h₁, h₂, rfl⟩ := ih h'
          exact ⟨_, w₂, d', Steps.cons hs h₁, h₂, (List.append_assoc _ _ _).symm⟩

/-- A run to a halted configuration extends every run from the same start. -/
theorem Steps.rest {V : Variant} {m n : Nat} {d d' e : Cfg} {w w' : List Nat}
    (h : Steps V n d w e) (he : step V e = none) (h' : Steps V m d w' d') :
    m ≤ n ∧ ∃ w'', Steps V (n - m) d' w'' e ∧ w = w' ++ w'' := by
  induction h' generalizing n w with
  | refl => exact ⟨Nat.zero_le _, w, by simpa using h, by simp⟩
  | cons hs _ ih =>
      cases h with
      | refl => rw [hs] at he; cases he
      | cons hs' h₂ =>
          rw [hs] at hs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
          obtain ⟨hk, w'', h₃, rfl⟩ := ih h₂
          exact ⟨by omega, w'', by simpa using h₃, by simp⟩

theorem Stops.unique {V : Variant} {d e e' : Cfg} {w w' : List Nat}
    (h : Stops V d w e) (h' : Stops V d w' e') : w = w' ∧ e = e' := by
  obtain ⟨⟨n, hn⟩, he⟩ := h
  obtain ⟨⟨n', hn'⟩, he'⟩ := h'
  obtain rfl : n = n' := le_antisymm (Steps.rest hn' he' hn).1 (Steps.rest hn he hn').1
  exact Steps.det hn hn'

theorem Stops.not_spins {V : Variant} {d e : Cfg} {w : List Nat} (h : Stops V d w e) :
    ¬ Spins V d := by
  obtain ⟨⟨n, hn⟩, he⟩ := h
  exact fun hs => hs n w e hn he

theorem stops_or_spins (V : Variant) (d : Cfg) : (∃ w e, Stops V d w e) ∨ Spins V d := by
  by_cases h : ∃ w e, Stops V d w e
  · exact Or.inl h
  · exact Or.inr fun n w d' hn he => h ⟨w, d', ⟨n, hn⟩, he⟩

/-- A halting run after a prefix: the prefix composes. -/
theorem Stops.prepend {V : Variant} {n : Nat} {d d' e : Cfg} {w w' : List Nat}
    (h : Steps V n d w d') (h' : Stops V d' w' e) : Stops V d (w ++ w') e := by
  obtain ⟨⟨m, hm⟩, he⟩ := h'
  exact ⟨⟨n + m, h.trans hm⟩, he⟩

/-- The halting run of `d` passes through every configuration `d` reaches. -/
theorem Stops.after {V : Variant} {n : Nat} {d d' e : Cfg} {w w' : List Nat}
    (h : Stops V d w e) (h' : Steps V n d w' d') : ∃ w'', Stops V d' w'' e ∧ w = w' ++ w'' := by
  obtain ⟨⟨m, hm⟩, he⟩ := h
  obtain ⟨-, w'', hr, hw⟩ := Steps.rest hm he h'
  exact ⟨w'', ⟨⟨m - n, hr⟩, he⟩, hw⟩

theorem Spins.after {V : Variant} {n : Nat} {d d' : Cfg} {w : List Nat}
    (h : Spins V d) (h' : Steps V n d w d') : Spins V d' :=
  fun k w₂ d₂ hk => h (n + k) (w ++ w₂) d₂ (h'.trans hk)

theorem Spins.before {V : Variant} {n : Nat} {d d' : Cfg} {w : List Nat}
    (h' : Steps V n d w d') (h : Spins V d') : Spins V d := by
  intro k w₂ d₂ hk he
  obtain ⟨w'', hs, -⟩ := Stops.after ⟨⟨k, hk⟩, he⟩ h'
  exact hs.not_spins h

/-! ## The fuelled run -/

private theorem runT_succ {V : Variant} {d d' : Cfg} {l : Option Lab} (n : Nat) (w : List Nat)
    (hs : step V d = some (l, d')) :
    Examples.runT V (n + 1) d w = Examples.runT V n d' (w ++ events l) := by
  rcases l with _ | _ | e <;> simp [Examples.runT, hs, events]

private theorem runT_halt {V : Variant} {d : Cfg} (n : Nat) (w : List Nat) (hs : step V d = none) :
    Examples.runT V n d w = (d, w) := by
  cases n <;> simp [Examples.runT, hs]

/-- The fuelled run is a run of at most the fuel. -/
theorem steps_runT (V : Variant) (n : Nat) (d : Cfg) (w₀ : List Nat) :
    ∃ m w, m ≤ n ∧ Steps V m d w (Examples.runT V n d w₀).1 ∧
      (Examples.runT V n d w₀).2 = w₀ ++ w := by
  induction n generalizing d w₀ with
  | zero => exact ⟨0, [], le_rfl, Steps.refl d, (List.append_nil w₀).symm⟩
  | succ n ih =>
      cases hs : step V d with
      | none =>
          rw [runT_halt _ _ hs]
          exact ⟨0, [], Nat.zero_le _, Steps.refl d, (List.append_nil w₀).symm⟩
      | some r =>
          obtain ⟨l, d'⟩ := r
          obtain ⟨m, w, hm, hst, hw⟩ := ih d' (w₀ ++ events l)
          rw [runT_succ _ _ hs]
          exact ⟨m + 1, events l ++ w, by omega, Steps.cons hs hst, by rw [hw, List.append_assoc]⟩

/-- A halting run is the fuelled run at every fuel that covers it. -/
theorem runT_of_stops {V : Variant} {n : Nat} {d e : Cfg} {w : List Nat}
    (h : Steps V n d w e) (he : step V e = none) (m : Nat) (hm : n ≤ m) (w₀ : List Nat) :
    Examples.runT V m d w₀ = (e, w₀ ++ w) := by
  induction h generalizing m w₀ with
  | refl => rw [runT_halt _ _ he, List.append_nil]
  | @cons k d₀ d₁ d₂ l w hs _ ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [runT_succ _ _ hs, ih he m' (by omega), List.append_assoc]

/-- The halting observation through runs. -/
theorem halts_iff (V : Variant) (K : Code) (o : Ctl × List Nat) :
    Halts V K o ↔ ∃ w e, Stops V (init [] K) w e ∧ ((qerase e).ctl, w) = o := by
  constructor
  · rintro ⟨n, hn, ho⟩
    obtain ⟨m, w, -, hst, hw⟩ := steps_runT V n (init [] K) []
    refine ⟨w, _, ⟨⟨m, hst⟩, hn⟩, ?_⟩
    subst ho
    rw [hw, List.nil_append]
  · rintro ⟨w, e, ⟨⟨n, hst⟩, he⟩, ho⟩
    refine ⟨n, ?_⟩
    rw [runT_of_stops hst he n le_rfl []]
    exact ⟨he, by simpa using ho⟩

/-! ## Frames below the stack -/

private theorem evalStep_under (V : Variant) (d : Cfg) (B : List Frame) (c : Code) :
    evalStep V (d.under B) c = (evalStep V d c).map (Prod.map id (Cfg.under B)) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases c <;> simp only [evalStep, Cfg.under] <;> (repeat' split) <;>
    simp_all [tau, toWrong, fwdHeap, Cfg.under]

private theorem step_under_map (V : Variant) (d : Cfg) (B : List Frame) (h : step V d ≠ none) :
    step V (d.under B) = (step V d).map (Prod.map id (Cfg.under B)) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval c => exact evalStep_under V _ B c
  | val v =>
      cases stack with
      | nil => exact (h rfl).elim
      | cons f s => cases f <;> simp [step, retStep, tau, admin, Cfg.under]
  | done a =>
      cases stack with
      | nil => exact (h rfl).elim
      | cons f s => cases f <;> simp [step, abortStep, tau, admin, Cfg.under, unwindHeap]
  | req p o =>
      cases o with
      | ord k =>
          simp only [step, reqStep, Cfg.under]
          (repeat' split) <;> simp_all [tau, toWrong, Cfg.under]
      | fwd n =>
          simp only [step, reqStep, cellStep, Cfg.under]
          (repeat' split) <;> simp_all [tau, toWrong, admin, Cfg.under]

/-- A step does not read the frames below its stack. -/
theorem step_under {V : Variant} {d d' : Cfg} {l : Option Lab} (B : List Frame)
    (h : step V d = some (l, d')) : step V (d.under B) = some (l, d'.under B) := by
  rw [step_under_map V d B (by rw [h]; exact Option.some_ne_none _), h]
  rfl

theorem Steps.under {V : Variant} {n : Nat} {d d' : Cfg} {w : List Nat} (B : List Frame)
    (h : Steps V n d w d') : Steps V n (d.under B) w (d'.under B) := by
  induction h with
  | refl d => exact Steps.refl _
  | cons hs _ ih => exact Steps.cons (step_under B hs) ih

/-- A run of `d.under B` from a spinning `d` is the run of `d` over `B`. -/
private theorem Spins.under_run {V : Variant} (B : List Frame) (n : Nat) :
    ∀ {d : Cfg} {w : List Nat} {d₂ : Cfg}, Spins V d → Steps V n (d.under B) w d₂ →
      ∃ d₁, Steps V n d w d₁ ∧ d₂ = d₁.under B := by
  induction n with
  | zero =>
      intro d w d₂ _ hst
      cases hst
      exact ⟨d, Steps.refl d, rfl⟩
  | succ n ih =>
      intro d w d₂ h hst
      obtain ⟨⟨l, d₁⟩, hs⟩ := Option.ne_none_iff_exists'.1 (h 0 [] d (Steps.refl d))
      cases hst with
      | cons hs' hrest =>
          rw [step_under B hs] at hs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
          obtain ⟨d₃, h₃, rfl⟩ := ih (h.after (Steps.one hs)) hrest
          exact ⟨d₃, Steps.cons hs h₃, rfl⟩

/-- While `d` has not halted, a run over extra frames is the run of `d` over them. -/
theorem Spins.under {V : Variant} {d : Cfg} (B : List Frame) (h : Spins V d) :
    Spins V (d.under B) := by
  intro n w d₂ hst
  obtain ⟨d₁, h₁, rfl⟩ := Spins.under_run B n h hst
  obtain ⟨⟨l, d₃⟩, hs⟩ := Option.ne_none_iff_exists'.1 (h n w d₁ h₁)
  rw [step_under B hs]
  exact Option.some_ne_none _

/-! ## Absorbing outcomes -/

/-- An absorbing outcome drains the stack silently and halts with the same outcome. -/
theorem drain (V : Variant) {d : Cfg} {a : Abs} (h : d.ctl = .done a) :
    ∃ e, Stops V d [] e ∧ e.ctl = .done a := by
  obtain ⟨hc, hw, hs⟩ := runT_done V d a h d.stack.length [] le_rfl
  obtain ⟨m, w, -, hst, hw'⟩ := steps_runT V d.stack.length d []
  rw [hw, List.nil_append] at hw'
  subst hw'
  exact ⟨_, ⟨⟨m, hst⟩, hs⟩, hc⟩

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.events' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.events

/-- info: 'Minerva.Affect.OnceEta.Steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Steps

/-- info: 'Minerva.Affect.OnceEta.Stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Stops

/-- info: 'Minerva.Affect.OnceEta.Spins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Spins

/-- info: 'Minerva.Affect.OnceEta.Halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Halts

/-- info: 'Minerva.Affect.OnceEta.CtxEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.CtxEquiv

/-- info: 'Minerva.Affect.OnceEta.Cfg.under' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.under

/-- info: 'Minerva.Affect.OnceEta.Steps.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Steps.one

/-- info: 'Minerva.Affect.OnceEta.Steps.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Steps.trans

/-- info: 'Minerva.Affect.OnceEta.Steps.det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Steps.det

/-- info: 'Minerva.Affect.OnceEta.Steps.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Steps.split

/-- info: 'Minerva.Affect.OnceEta.Steps.rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Steps.rest

/-- info: 'Minerva.Affect.OnceEta.Stops.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Stops.unique

/-- info: 'Minerva.Affect.OnceEta.Stops.not_spins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Stops.not_spins

/-- info: 'Minerva.Affect.OnceEta.stops_or_spins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.stops_or_spins

/-- info: 'Minerva.Affect.OnceEta.Stops.prepend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Stops.prepend

/-- info: 'Minerva.Affect.OnceEta.Stops.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Stops.after

/-- info: 'Minerva.Affect.OnceEta.Spins.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Spins.after

/-- info: 'Minerva.Affect.OnceEta.Spins.before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Spins.before

/-- info: 'Minerva.Affect.OnceEta.steps_runT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.steps_runT

/-- info: 'Minerva.Affect.OnceEta.runT_of_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.runT_of_stops

/-- info: 'Minerva.Affect.OnceEta.halts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.halts_iff

/-- info: 'Minerva.Affect.OnceEta.step_under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_under

/-- info: 'Minerva.Affect.OnceEta.Steps.under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Steps.under

/-- info: 'Minerva.Affect.OnceEta.Spins.under' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Spins.under

/-- info: 'Minerva.Affect.OnceEta.drain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.drain
