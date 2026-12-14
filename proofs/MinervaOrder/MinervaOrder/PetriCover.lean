import MinervaOrder.PetriNet
import Mathlib.Logic.Embedding.Basic

/-!
# Overlapping token views

Every view retains the same event word and the full pre/post rows on its places.
Coverage reconstructs the global run; overlaps describe one coordinate twice,
not two resource contributions. Initial agreement is a separate obligation.
-/

namespace MinervaOrder.PetriNet

variable {P A Q I : Type*} {Places : I → Type*}

theorem Runs.nil_iff {N : Net P A} {m n : P → ℕ} : Runs N m [] n ↔ m = n := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil _

/-- A component sees every event's demand and output on its embedded places. -/
structure PlaceView (N : Net P A) (component : Net Q A) where
  place : Q ↪ P
  pre_exact : ∀ p a, component.pre p a = N.pre (place p) a
  post_exact : ∀ p a, component.post p a = N.post (place p) a

namespace PlaceView

variable {N : Net P A} {component : Net Q A} (view : PlaceView N component)

def marking (m : P → ℕ) : Q → ℕ := fun p => m (view.place p)

theorem enabled {m : P → ℕ} {a : A} (h : Enabled N m a) :
    Enabled component (view.marking m) a := by
  intro p
  rw [view.pre_exact]
  exact h (view.place p)

theorem fire_marking {m : P → ℕ} {a : A} (h : Enabled N m a) :
    view.marking (fire N m a h) = fire component (view.marking m) a (view.enabled h) := by
  funext p
  simp only [marking, fire, view.pre_exact, view.post_exact]

theorem runs {m n : P → ℕ} {w : List A} (h : Runs N m w n) :
    Runs component (view.marking m) w (view.marking n) := by
  induction h with
  | nil => exact .nil _
  | cons a h tail ih =>
    rw [view.fire_marking h] at ih
    exact .cons a (view.enabled h) ih

end PlaceView

/-- Overlap is permitted; every global coordinate must have a representative. -/
structure Cover (N : Net P A) (locals : (i : I) → Net (Places i) A) where
  view : ∀ i, PlaceView N (locals i)
  covered : ∀ p, ∃ i u, (view i).place u = p

namespace Cover

variable {N : Net P A} {locals : (i : I) → Net (Places i) A}
variable (cover : Cover N locals)

theorem marking_ext {m n : P → ℕ}
    (h : ∀ i, (cover.view i).marking m = (cover.view i).marking n) : m = n := by
  funext p
  obtain ⟨i, u, rfl⟩ := cover.covered p
  exact congrFun (h i) u

theorem enabled_iff (m : P → ℕ) (a : A) :
    Enabled N m a ↔ ∀ i, Enabled (locals i) ((cover.view i).marking m) a := by
  constructor
  · exact fun h i => (cover.view i).enabled h
  · intro h p
    obtain ⟨i, u, rfl⟩ := cover.covered p
    have hu := h i u
    rw [(cover.view i).pre_exact] at hu
    exact hu

theorem runs_iff (m n : P → ℕ) (w : List A) :
    Runs N m w n ↔ ∀ i, Runs (locals i) ((cover.view i).marking m) w
      ((cover.view i).marking n) := by
  constructor
  · exact fun h i => (cover.view i).runs h
  · induction w generalizing m with
    | nil =>
      intro h
      have equal : m = n := cover.marking_ext fun i => Runs.nil_iff.mp (h i)
      subst n
      exact .nil _
    | cons a w ih =>
      intro h
      have enabled : Enabled N m a := (cover.enabled_iff m a).mpr fun i => by
        cases h i with
        | cons _ enabled _ => exact enabled
      apply Runs.cons a enabled
      apply ih
      intro i
      rw [(cover.view i).fire_marking enabled]
      cases h i with
      | cons _ _ tail => exact tail

/-- Coverage gives one marking from compatible local values, without adding overlaps. -/
theorem exists_unique_marking (m : (i : I) → Places i → ℕ)
    (agree : ∀ i j u v, (cover.view i).place u = (cover.view j).place v →
      m i u = m j v) :
    ∃! global : P → ℕ, ∀ i, (cover.view i).marking global = m i := by
  classical
  choose component place represents using cover.covered
  let global : P → ℕ := fun p => m (component p) (place p)
  have projects : ∀ i, (cover.view i).marking global = m i := by
    intro i
    funext u
    exact agree _ _ _ _ (represents ((cover.view i).place u))
  refine ⟨global, projects, ?_⟩
  intro other h
  exact cover.marking_ext fun i => (h i).trans (projects i).symm

theorem initialized_runs_iff
    (initial : ∀ i, (cover.view i).marking N.initial = (locals i).initial)
    (n : P → ℕ) (w : List A) :
    Runs N N.initial w n ↔ ∀ i, Runs (locals i) (locals i).initial w
      ((cover.view i).marking n) := by
  simpa only [initial] using cover.runs_iff N.initial n w

/-- A common source and word force agreement of all returned local markings. -/
theorem runs_lift (m : P → ℕ) (n : (i : I) → Places i → ℕ) (w : List A)
    (runs : ∀ i, Runs (locals i) ((cover.view i).marking m) w (n i)) :
    ∃! target : P → ℕ, Runs N m w target ∧ ∀ i, (cover.view i).marking target = n i := by
  have exists_target : ∃ target : P → ℕ,
      Runs N m w target ∧ ∀ i, (cover.view i).marking target = n i := by
    induction w generalizing m with
    | nil => exact ⟨m, .nil _, fun i => Runs.nil_iff.mp (runs i)⟩
    | cons a w ih =>
      have enabled : Enabled N m a := (cover.enabled_iff m a).mpr fun i => by
        cases runs i with
        | cons _ enabled _ => exact enabled
      have tails : ∀ i, Runs (locals i)
          ((cover.view i).marking (fire N m a enabled)) w (n i) := by
        intro i
        rw [(cover.view i).fire_marking enabled]
        cases runs i with
        | cons _ _ tail => exact tail
      obtain ⟨target, tail, projects⟩ := ih _ tails
      exact ⟨target, .cons a enabled tail, projects⟩
  obtain ⟨target, run, projects⟩ := exists_target
  refine ⟨target, ⟨run, projects⟩, ?_⟩
  intro other h
  exact cover.marking_ext fun i => (h.2 i).trans (projects i).symm

theorem runs_glue (m n : (i : I) → Places i → ℕ) (w : List A)
    (agree : ∀ i j u v, (cover.view i).place u = (cover.view j).place v →
      m i u = m j v)
    (runs : ∀ i, Runs (locals i) (m i) w (n i)) :
    ∃ source target : P → ℕ,
      (∀ i, (cover.view i).marking source = m i) ∧ Runs N source w target ∧
        ∀ i, (cover.view i).marking target = n i := by
  obtain ⟨source, projects, _⟩ := cover.exists_unique_marking m agree
  have projected_runs : ∀ i, Runs (locals i) ((cover.view i).marking source) w (n i) := by
    simpa only [projects] using runs
  obtain ⟨target, run, _⟩ := cover.runs_lift source n w projected_runs
  exact ⟨source, target, projects, run⟩

end Cover

end MinervaOrder.PetriNet

/-- info: 'MinervaOrder.PetriNet.Runs.nil_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Runs.nil_iff

/-- info: 'MinervaOrder.PetriNet.PlaceView.enabled' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.PlaceView.enabled

/-- info: 'MinervaOrder.PetriNet.PlaceView.fire_marking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.PlaceView.fire_marking

/-- info: 'MinervaOrder.PetriNet.PlaceView.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.PlaceView.runs

/-- info: 'MinervaOrder.PetriNet.Cover.marking_ext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cover.marking_ext

/-- info: 'MinervaOrder.PetriNet.Cover.enabled_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cover.enabled_iff

/-- info: 'MinervaOrder.PetriNet.Cover.runs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cover.runs_iff

/-- info: 'MinervaOrder.PetriNet.Cover.exists_unique_marking' depends on axioms: [Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cover.exists_unique_marking

/-- info: 'MinervaOrder.PetriNet.Cover.initialized_runs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cover.initialized_runs_iff

/-- info: 'MinervaOrder.PetriNet.Cover.runs_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cover.runs_lift

/-- info: 'MinervaOrder.PetriNet.Cover.runs_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cover.runs_glue
