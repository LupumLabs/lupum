import MinervaOrder.PetriSacrumSamples
import MinervaOrder.Relaxation
import Mathlib.Tactic.Ext

/-!
# Timed relaxation under Petri control

Elapsed-time labels carry nonnegative reals. Drive and gain remain one-use
interventions; flow consumes no tokens. At one half-life, the real evolution
embeds every path of the existing rational reference exactly.
-/

namespace MinervaOrder.PetriNet.TimedRelaxation

open MinervaOrder.Relaxation
open scoped NNReal

inductive Action
  | drive
  | gain
  | flow (duration : ℝ≥0)

def kind : Action → Samples.Action
  | .drive => .drive
  | .gain => .gain
  | .flow _ => .flow

def net : Net Samples.Place Action where
  pre p a := Samples.net.pre p (kind a)
  post p a := Samples.net.post p (kind a)
  initial := Samples.net.initial

@[ext] structure Physical where
  content : ℝ
  drive : ℝ
  gain : ℝ

noncomputable def update (_ : Samples.Place → ℕ) (x : Physical) : Action → Physical
  | .drive => { x with drive := 1 }
  | .gain => { x with gain := 1 / 2 }
  | .flow duration => { x with content := flow x.drive duration x.content }

noncomputable def observe (x : Physical) : ℝ := x.gain * x.content

def embed (x : Samples.Physical) : Physical := ⟨x.content, x.drive, x.gain⟩

noncomputable def embedAction : Samples.Action → Action
  | .drive => .drive
  | .gain => .gain
  | .flow => .flow halfLife

theorem flow_step (m : Samples.Place → ℕ) (x : Physical) (duration : ℝ≥0) :
    (coupled net update).step (m, x) (.flow duration)
      (m, { x with content := evolve x.drive duration x.content }) := by
  refine ⟨?_, ?_⟩
  · intro p
    cases p <;> exact Nat.zero_le _
  · apply Prod.ext
    · funext p
      simp [fire, net, kind, Samples.net]
    · rfl

theorem flow_zero (m : Samples.Place → ℕ) (x : Physical) :
    (coupled net update).step (m, x) (.flow 0) (m, x) := by
  simpa using flow_step m x 0

theorem flow_add (m : Samples.Place → ℕ) (x : Physical) (s t : ℝ≥0) :
    update m x (.flow (s + t)) = update m (update m x (.flow t)) (.flow s) := by
  simp only [update, flow_apply, NNReal.coe_add, evolve_add]

theorem not_terminal (m : Samples.Place → ℕ) (x : Physical) :
    ¬(coupled net update).Terminal (m, x) := by
  intro terminal
  exact terminal (.flow 1) _ (flow_step m x 1)

theorem embed_update (m : Samples.Place → ℕ) (x : Samples.Physical)
    (a : Samples.Action) :
    embed (Samples.update m x a) = update m (embed x) (embedAction a) := by
  cases a <;> ext <;>
    simp [embed, Samples.update, update, embedAction, evolve_halfLife]

theorem halfLife_path {w : List Samples.Action}
    {s t : (Samples.Place → ℕ) × Samples.Physical}
    (path : (coupled Samples.net Samples.update).Path w s t) :
    (coupled net update).Path (w.map embedAction) (s.1, embed s.2) (t.1, embed t.2) := by
  induction path with
  | nil s => exact .nil _
  | @cons a s t u w step _ ih =>
    obtain ⟨enabled, rfl⟩ := step
    have h : Enabled net s.1 (embedAction a) := by
      cases a <;> exact enabled
    refine .cons ⟨h, ?_⟩ ih
    apply Prod.ext
    · funext p
      cases a <;> rfl
    · exact embed_update s.1 s.2 a

theorem drive_first :
    (coupled net update).Path [.drive, .flow halfLife, .gain]
      (net.initial, embed Samples.initial) (Samples.spent, embed Samples.driven) :=
  halfLife_path Samples.drive_first

theorem gain_first :
    (coupled net update).Path [.gain, .flow halfLife, .drive]
      (net.initial, embed Samples.initial) (Samples.spent, embed Samples.delayed) :=
  halfLife_path Samples.gain_first

theorem timed_observations_differ :
    observe (embed Samples.driven) = 1 / 4 ∧ observe (embed Samples.delayed) = 0 ∧
      observe (embed Samples.driven) ≠ observe (embed Samples.delayed) := by
  norm_num [observe, embed, Samples.driven, Samples.delayed]

theorem instantaneous_updates_commute (m : Samples.Place → ℕ) (x : Physical) :
    update m (update m x .drive) .gain = update m (update m x .gain) .drive := rfl

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.flow_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.flow_step

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.flow_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.flow_zero

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.flow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.flow_add

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.not_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.not_terminal

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.embed_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.embed_update

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.halfLife_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.halfLife_path

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.drive_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.drive_first

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.gain_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.gain_first

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.timed_observations_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.timed_observations_differ

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.instantaneous_updates_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.instantaneous_updates_commute

end MinervaOrder.PetriNet.TimedRelaxation
