import MinervaOrder.PetriNet
import MinervaOrder.SpineOutcomes

/-!
# The Petri sacrum of the transition spine

The adapter preserves enabled firing, including token consumption and self-loops.
No ranked, inflationary, finite-state, or termination premise is introduced.
-/

namespace MinervaOrder.PetriNet

variable {P A O X : Type*}

/-- Enabled firing with its exact successor marking. -/
def system (N : Net P A) : Spine.LTS (P → ℕ) A where
  step m a m' := ∃ h : Enabled N m a, m' = fire N m a h

theorem system_step_iff (N : Net P A) (m m' : P → ℕ) (a : A) :
    (system N).step m a m' ↔ ∃ h : Enabled N m a, m' = fire N m a h := Iff.rfl

theorem path_iff_runs (N : Net P A) (w : List A) (m m' : P → ℕ) :
    (system N).Path w m m' ↔ Runs N m w m' := by
  constructor
  · intro path
    induction path with
    | nil m => exact .nil m
    | cons step _ ih =>
      obtain ⟨enabled, rfl⟩ := step
      exact .cons _ enabled ih
  · intro run
    induction run with
    | nil m => exact .nil m
    | cons a enabled _ ih => exact .cons ⟨enabled, rfl⟩ ih

theorem reach_iff_runs (N : Net P A) (m m' : P → ℕ) :
    (system N).Reach m m' ↔ ∃ w, Runs N m w m' := by
  rw [Spine.LTS.reach_iff_path]
  exact exists_congr fun w => path_iff_runs N w m m'

theorem terminal_iff (N : Net P A) (m : P → ℕ) :
    (system N).Terminal m ↔ ∀ a, ¬Enabled N m a := by
  constructor
  · intro terminal a enabled
    exact terminal a (fire N m a enabled) ⟨enabled, rfl⟩
  · intro disabled a m' step
    obtain ⟨enabled, _⟩ := step
    exact disabled a enabled

theorem reachable_iff (N : Net P A) (m : P → ℕ) :
    Reachable N m ↔ (system N).Reach N.initial m :=
  (reach_iff_runs N N.initial m).symm

theorem bounded_iff (N : Net P A) (bound : ℕ) :
    Bounded N bound ↔ ∀ m, (system N).Reach N.initial m → ∀ p, m p ≤ bound := by
  simp only [Bounded, reachable_iff]

theorem outcomes_iff (N : Net P A) (observe : (P → ℕ) → O)
    (m : P → ℕ) (o : O) :
    o ∈ (system N).outcomes observe m ↔
      ∃ w m', Runs N m w m' ∧ (∀ a, ¬Enabled N m' a) ∧ observe m' = o := by
  constructor
  · rintro ⟨m', reach, terminal, observed⟩
    obtain ⟨w, run⟩ := (reach_iff_runs N m m').mp reach
    exact ⟨w, m', run, (terminal_iff N m').mp terminal, observed⟩
  · rintro ⟨w, m', run, terminal, observed⟩
    exact ⟨m', (reach_iff_runs N m m').mpr ⟨w, run⟩,
      (terminal_iff N m').mpr terminal, observed⟩

/-- A total local update reads the pre-firing state; the marking remains net-owned. -/
def coupled (N : Net P A) (update : (P → ℕ) → X → A → X) :
    Spine.LTS ((P → ℕ) × X) A where
  step s a t := ∃ h : Enabled N s.1 a,
    t = (fire N s.1 a h, update s.1 s.2 a)

theorem coupled_path_projects (N : Net P A) (update : (P → ℕ) → X → A → X)
    {w : List A} {s t : (P → ℕ) × X} (path : (coupled N update).Path w s t) :
    Runs N s.1 w t.1 := by
  induction path with
  | nil s => exact .nil s.1
  | cons step _ ih =>
    obtain ⟨enabled, rfl⟩ := step
    exact .cons _ enabled ih

theorem runs_lift (N : Net P A) (update : (P → ℕ) → X → A → X)
    {w : List A} {m m' : P → ℕ} (run : Runs N m w m') (x : X) :
    ∃ x', (coupled N update).Path w (m, x) (m', x') := by
  induction run generalizing x with
  | nil m => exact ⟨x, .nil _⟩
  | cons a enabled _ ih =>
    obtain ⟨x', path⟩ := ih (update _ x a)
    exact ⟨x', .cons ⟨enabled, rfl⟩ path⟩

theorem coupled_terminal_iff (N : Net P A) (update : (P → ℕ) → X → A → X)
    (s : (P → ℕ) × X) :
    (coupled N update).Terminal s ↔ (system N).Terminal s.1 := by
  rw [terminal_iff]
  constructor
  · intro terminal a enabled
    exact terminal a (fire N s.1 a enabled, update s.1 s.2 a) ⟨enabled, rfl⟩
  · intro disabled a t step
    obtain ⟨enabled, _⟩ := step
    exact disabled a enabled

/-- info: 'MinervaOrder.PetriNet.system_step_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.system_step_iff
/-- info: 'MinervaOrder.PetriNet.path_iff_runs' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.path_iff_runs
/-- info: 'MinervaOrder.PetriNet.reach_iff_runs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.reach_iff_runs
/-- info: 'MinervaOrder.PetriNet.terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.terminal_iff
/-- info: 'MinervaOrder.PetriNet.reachable_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.reachable_iff
/-- info: 'MinervaOrder.PetriNet.bounded_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.bounded_iff
/-- info: 'MinervaOrder.PetriNet.outcomes_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.outcomes_iff
/-- info: 'MinervaOrder.PetriNet.coupled_path_projects' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.coupled_path_projects
/-- info: 'MinervaOrder.PetriNet.runs_lift' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.runs_lift
/-- info: 'MinervaOrder.PetriNet.coupled_terminal_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.coupled_terminal_iff

end MinervaOrder.PetriNet
