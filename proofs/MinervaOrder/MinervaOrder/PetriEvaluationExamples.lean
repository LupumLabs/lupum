import MinervaOrder.PetriEvaluation
import Mathlib.Data.Fintype.Option

/-!
# Cleanup preserves delayed choice

The same administrative transition prepares every control state. Both choices
remain available after cleanup; terminal control still requires final cleanup.
-/

namespace MinervaOrder.PetriNet.EvaluationExamples

open Spine

inductive Stage | start | choice | left | right
  deriving DecidableEq

instance : Fintype Stage := ⟨{.start, .choice, .left, .right}, by intro s; cases s <;> simp⟩

inductive Action | choose | left | right
  deriving DecidableEq

instance : Fintype Action := ⟨{.choose, .left, .right}, by intro a; cases a <;> simp⟩

def next (s : Stage) : Option Action → Stage
  | none => s
  | some .choose => .choice
  | some .left => .left
  | some .right => .right

def allowed : Stage → Action → Bool
  | .start, .choose | .choice, .left | .choice, .right => true
  | _, _ => false

def source : LTS Stage Action :=
  ⟨fun s a s' => allowed s a = true ∧ s' = next s (some a)⟩

def net : Net (Stage ⊕ Bool) (Option Action) where
  pre
    | .inr false, none => 1
    | .inr true, some _ => 1
    | .inl .start, some .choose => 1
    | .inl .choice, some .left => 1
    | .inl .choice, some .right => 1
    | _, _ => 0
  post
    | .inr true, none => 1
    | .inr false, some _ => 1
    | .inl .choice, some .choose => 1
    | .inl .left, some .left => 1
    | .inl .right, some .right => 1
    | _, _ => 0
  initial
    | .inl .start | .inr false => 1
    | _ => 0

def marking (s : Stage) (ready : Bool) : Stage ⊕ Bool → ℕ
  | .inl t => if t = s then 1 else 0
  | .inr r => if r = ready then 1 else 0

private theorem enabled_marking (s : Stage) (ready : Bool) (a : Option Action) :
    Enabled net (marking s ready) a ↔
      match a with
      | none => ready = false
      | some a => ready = true ∧ allowed s a = true := by
  unfold Enabled
  fin_cases s, ready
  all_goals cases a with
  | none => decide
  | some a => cases a <;> decide

private theorem fire_marking (s : Stage) (ready : Bool) (a : Option Action)
    (h : Enabled net (marking s ready) a) :
    fire net (marking s ready) a h = marking (next s a) a.isNone := by
  have legal := (enabled_marking s ready a).mp h
  funext p
  fin_cases s, ready, a, p <;> simp_all [allowed, fire, net, marking, next]

private theorem reachable_marking (m : ReachableMarking net) :
    ∃ s ready, m.1 = marking s ready := by
  have preserve : ∀ {x y : Stage ⊕ Bool → ℕ} {w}, Runs net x w y →
      ∀ s ready, x = marking s ready → ∃ t r, y = marking t r := by
    intro x y w run
    induction run with
    | nil x => exact fun s r hx => ⟨s, r, hx⟩
    | @cons x w y a enabled tail ih =>
      intro s r hx
      subst x
      exact ih (next s a) a.isNone (fire_marking s r a enabled)
  obtain ⟨w, run⟩ := m.2
  exact preserve run .start false (by funext p; fin_cases p <;> rfl)

def decode (m : Stage ⊕ Bool → ℕ) : Stage :=
  if m (.inl .start) = 1 then .start
  else if m (.inl .choice) = 1 then .choice
  else if m (.inl .left) = 1 then .left
  else .right

private theorem decode_marking (s : Stage) (r : Bool) : decode (marking s r) = s := by
  cases s <;> simp [decode, marking]

private theorem fire_encoded {m : Stage ⊕ Bool → ℕ} {s : Stage} {r : Bool}
    (hm : m = marking s r) (a : Option Action) (h : Enabled net m a) :
    fire net m a h = marking (next s a) a.isNone := by
  subst m
  exact fire_marking s r a h

def certificate : EvaluationCertificate net source .start where
  label := id
  evaluation := {
    decode m := decode m.1
    delay := 1
    remaining m := m.1 (.inr false)
    bounded m := by
      obtain ⟨s, r, hm⟩ := reachable_marking m
      rw [hm]
      cases r <;> simp [marking]
    silent := by
      rintro m m' ⟨a, step, rfl⟩
      obtain ⟨h, rfl⟩ := (ReachableMarking.step_iff _ _ _).mp step
      obtain ⟨s, r, hm⟩ := reachable_marking m
      have enabled : Enabled net (marking s r) none := hm ▸ h
      have hr := (enabled_marking s r none).mp enabled
      subst r
      have fired := fire_encoded hm none h
      change decode (fire net m.1 none h) = decode m.1 ∧
        fire net m.1 none h (.inr false) < m.1 (.inr false)
      rw [fired, hm]
      simp [next, decode_marking, marking]
    visible := by
      rintro m a m' ⟨t, step, rfl⟩
      obtain ⟨h, rfl⟩ := (ReachableMarking.step_iff _ _ _).mp step
      obtain ⟨s, r, hm⟩ := reachable_marking m
      have enabled : Enabled net (marking s r) (some a) := hm ▸ h
      have hr := (enabled_marking s r (some a)).mp enabled
      have fired := fire_encoded hm (some a) h
      change source.step (decode m.1) a (decode (fire net m.1 (some a) h))
      rw [fired, hm, decode_marking, decode_marking]
      exact ⟨hr.2, rfl⟩
    progress m positive := by
      obtain ⟨s, r, hm⟩ := reachable_marking m
      have hr : r = false := by cases r <;> simp_all [marking]
      subst r
      have enabled : Enabled net m.1 none := hm ▸ (enabled_marking s false none).mpr rfl
      exact ⟨m.advance none enabled, ⟨none, ⟨enabled, rfl⟩, rfl⟩⟩
    ready m zero a s' step := by
      obtain ⟨s, r, hm⟩ := reachable_marking m
      have hr : r = true := by cases r <;> simp_all [marking]
      subst r
      change allowed (decode m.1) a = true ∧ s' = next (decode m.1) (some a) at step
      rw [hm, decode_marking] at step
      have enabled : Enabled net m.1 (some a) :=
        hm ▸ (enabled_marking s true (some a)).mpr ⟨rfl, step.1⟩
      refine ⟨m.advance (some a) enabled, ⟨some a, ⟨enabled, rfl⟩, rfl⟩, ?_⟩
      change decode (fire net m.1 (some a) enabled) = s'
      rw [fire_encoded hm (some a) enabled, decode_marking]
      exact step.2.symm }
  initial_eq := rfl

def system := (ReachableMarking.system net).relabel certificate.label

theorem safe : Safe net := by
  intro m hm p
  obtain ⟨s, r, heq⟩ := reachable_marking ⟨m, hm⟩
  change m = marking s r at heq
  rw [heq]
  cases p <;> simp only [marking] <;> split <;> omega

theorem root_requires_cleanup :
    ¬∃ m', system.step (ReachableMarking.start net) (some .choose) m' := by
  rintro ⟨m', t, ⟨enabled, _⟩, ht⟩
  change t = some .choose at ht
  subst t
  have := enabled (.inr true)
  change 1 ≤ 0 at this
  omega

theorem choice_lifts (m : ReachableMarking net) (hm : certificate.evaluation.decode m = .choice) :
    (∃ w m', system.Path w m m' ∧ w.filterMap id = [.left]) ∧
    (∃ w m', system.Path w m m' ∧ w.filterMap id = [.right]) := by
  constructor
  · obtain ⟨w, m', path, hw, _⟩ := certificate.evaluation.path_lift m
      (show source.Path [.left] (certificate.evaluation.decode m) .left from
        hm ▸ LTS.Path.cons ⟨rfl, rfl⟩ (LTS.Path.nil _))
    exact ⟨w, m', path, hw⟩
  · obtain ⟨w, m', path, hw, _⟩ := certificate.evaluation.path_lift m
      (show source.Path [.right] (certificate.evaluation.decode m) .right from
        hm ▸ LTS.Path.cons ⟨rfl, rfl⟩ (LTS.Path.nil _))
    exact ⟨w, m', path, hw⟩

theorem reachable_choice : ∃ m, system.Reach (ReachableMarking.start net) m ∧
    certificate.evaluation.decode m = .choice := by
  obtain ⟨w, m, path, _, hm⟩ := certificate.evaluation.path_lift (ReachableMarking.start net)
    (show source.Path [.choose] .start .choice from .cons ⟨rfl, rfl⟩ (.nil _))
  exact ⟨m, path.reach, hm⟩

theorem terminal_needs_cleanup : ∃ m : ReachableMarking net,
    certificate.evaluation.decode m = .left ∧ ¬system.Terminal m ∧
    ∃ n m', system.Path (List.replicate n none) m m' ∧ n ≤ 1 ∧ system.Terminal m' := by
  obtain ⟨m, _, hm⟩ := reachable_choice
  obtain ⟨_, y, z, _, _, _, step, hz⟩ := certificate.evaluation.step_lift m
    (show source.step (certificate.evaluation.decode m) .left .left from hm ▸ ⟨rfl, rfl⟩)
  have busy : certificate.evaluation.remaining z = 1 := by
    obtain ⟨t, edge, ht⟩ := step
    change t = some .left at ht
    subst t
    obtain ⟨enabled, rfl⟩ := (ReachableMarking.step_iff _ _ _).mp edge
    obtain ⟨s, r, heq⟩ := reachable_marking y
    change fire net y.1 (some .left) enabled (.inr false) = 1
    rw [fire_encoded heq (some .left) enabled]
    rfl
  have terminal : source.Terminal .left := by
    intro a s step
    cases a <;> cases step.1
  obtain ⟨n, z', path, hn, done⟩ :=
    (certificate.evaluation.terminal_completion z).mp (hz ▸ terminal)
  refine ⟨z, hz, ?_, n, z', path, busy ▸ hn, done⟩
  intro ht
  have := (certificate.evaluation.terminal_iff z).mp ht |>.1
  omega

end MinervaOrder.PetriNet.EvaluationExamples

/-- info: 'MinervaOrder.PetriNet.EvaluationExamples.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationExamples.safe

/-- info: 'MinervaOrder.PetriNet.EvaluationExamples.root_requires_cleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationExamples.root_requires_cleanup

/-- info: 'MinervaOrder.PetriNet.EvaluationExamples.choice_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationExamples.choice_lifts

/-- info: 'MinervaOrder.PetriNet.EvaluationExamples.reachable_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationExamples.reachable_choice

/-- info: 'MinervaOrder.PetriNet.EvaluationExamples.terminal_needs_cleanup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationExamples.terminal_needs_cleanup

/-- info: 'MinervaOrder.PetriNet.EvaluationExamples.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EvaluationExamples.certificate
