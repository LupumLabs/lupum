import MinervaOrder.PetriSacrum
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith

/-!
# Admissible autonomous hybrid Petri steps

The propagator is exact and deterministic. Its total carrier does not imply
physical admissibility. Domains hold on closed segments; permission to flow
holds before the endpoint, allowing arrival at an urgent boundary.
-/

namespace MinervaOrder.PetriNet.Hybrid

open scoped NNReal

variable {P A X : Type*}

abbrev PositiveDuration := { t : ℝ≥0 // 0 < t }

structure Model (P A X : Type*) where
  net : Net P A
  valid : (P → ℕ) → X → Prop
  guard : (P → ℕ) → X → A → Prop
  reset : (P → ℕ) → X → A → Option X
  evolve : (P → ℕ) → ℝ≥0 → X → X
  evolve_zero : ∀ m x, evolve m 0 x = x
  evolve_add : ∀ m u v x, evolve m (u + v) x = evolve m v (evolve m u x)
  canFlow : (P → ℕ) → X → Prop

abbrev Model.State (H : Model P A X) := { s : (P → ℕ) × X // H.valid s.1 s.2 }

inductive Label (A : Type*)
  | action (name : A)
  | delay (duration : PositiveDuration)

def Label.action? : Label A → Option A
  | .action a => some a
  | .delay _ => none

def Label.elapsed : Label A → ℝ≥0
  | .action _ => 0
  | .delay duration => duration.val

/-- The net owns the marking; the reset is checked against the complete target. -/
def Model.Action (H : Model P A X) (s : H.State) (a : A) (t : H.State) : Prop :=
  (system H.net).step s.val.1 a t.val.1 ∧ H.guard s.val.1 s.val.2 a ∧
    H.reset s.val.1 s.val.2 a = some t.val.2

structure Model.Segment (H : Model P A X) (m : P → ℕ) (duration : ℝ≥0)
    (x y : X) : Prop where
  endpoint : y = H.evolve m duration x
  valid : ∀ time, time ≤ duration → H.valid m (H.evolve m time x)
  canFlow : ∀ time, time < duration → H.canFlow m (H.evolve m time x)

def Model.system (H : Model P A X) : Spine.LTS H.State (Label A) where
  step s label t := match label with
    | .action a => H.Action s a t
    | .delay duration => t.val.1 = s.val.1 ∧ H.Segment s.val.1 duration.val s.val.2 t.val.2

theorem Model.Segment.source (H : Model P A X) {m : P → ℕ} {d : ℝ≥0} {x y : X}
    (segment : H.Segment m d x y) : H.valid m x := by
  simpa only [H.evolve_zero] using segment.valid 0 zero_le

theorem Model.Segment.target (H : Model P A X) {m : P → ℕ} {d : ℝ≥0} {x y : X}
    (segment : H.Segment m d x y) : H.valid m y := by
  rw [segment.endpoint]
  exact segment.valid d le_rfl

theorem Model.segment_zero_iff (H : Model P A X) (m : P → ℕ) (x y : X) :
    H.Segment m 0 x y ↔ y = x ∧ H.valid m x := by
  constructor
  · intro segment
    exact ⟨by simpa only [H.evolve_zero] using segment.endpoint, segment.source H⟩
  · rintro ⟨eq, valid⟩
    subst y
    refine ⟨(H.evolve_zero m x).symm, ?_, ?_⟩
    · intro time bound
      have eq : time = 0 := le_antisymm bound zero_le
      simpa only [eq, H.evolve_zero] using valid
    · intro time bound
      exact False.elim ((not_lt_of_ge zero_le) bound)

theorem Model.segment_add_iff (H : Model P A X) (m : P → ℕ) (u v : ℝ≥0) (x z : X) :
    H.Segment m (u + v) x z ↔
      H.Segment m u x (H.evolve m u x) ∧ H.Segment m v (H.evolve m u x) z := by
  constructor
  · intro segment
    constructor
    · refine ⟨rfl, ?_, ?_⟩
      · intro time bound
        exact segment.valid time (bound.trans (le_add_of_nonneg_right zero_le))
      · intro time bound
        exact segment.canFlow time (bound.trans_le (le_add_of_nonneg_right zero_le))
    · refine ⟨by simpa only [H.evolve_add] using segment.endpoint, ?_, ?_⟩
      · intro time bound
        simpa only [H.evolve_add] using segment.valid (u + time) (add_le_add le_rfl bound)
      · intro time bound
        simpa only [H.evolve_add] using segment.canFlow (u + time) (add_lt_add_of_le_of_lt le_rfl bound)
  · rintro ⟨first, second⟩
    refine ⟨by simpa only [H.evolve_add] using second.endpoint, ?_, ?_⟩
    · intro time bound
      by_cases before : time ≤ u
      · exact first.valid time before
      · have after : u ≤ time := le_of_not_ge before
        have rest : time - u ≤ v := tsub_le_iff_right.mpr (by simpa only [add_comm] using bound)
        have eq : u + (time - u) = time := add_tsub_cancel_of_le after
        simpa only [← H.evolve_add, eq] using second.valid (time - u) rest
    · intro time bound
      by_cases before : time < u
      · exact first.canFlow time before
      · have after : u ≤ time := le_of_not_gt before
        have rest : time - u < v := (tsub_lt_iff_left after).mpr bound
        have eq : u + (time - u) = time := add_tsub_cancel_of_le after
        simpa only [← H.evolve_add, eq] using second.canFlow (time - u) rest

theorem Model.path_projects (H : Model P A X) {w : List (Label A)} {s t : H.State}
    (path : H.system.Path w s t) :
    Runs H.net s.val.1 (w.filterMap Label.action?) t.val.1 := by
  induction path with
  | nil s => exact .nil s.val.1
  | @cons a s t u w step _ ih =>
    cases a with
    | action a =>
      obtain ⟨⟨enabled, marking⟩, _, _⟩ := step
      simp only [List.filterMap_cons, Label.action?]
      exact .cons a enabled (marking ▸ ih)
    | delay duration =>
      have marking : t.val.1 = s.val.1 := step.1
      simpa only [List.filterMap_cons, Label.action?, marking] using ih

/-- Lifting requires physical witnesses for each enabled action on valid states. -/
theorem Model.runs_lift (H : Model P A X)
    (physical : ∀ (s : H.State) a, Enabled H.net s.val.1 a → ∃ t, H.Action s a t)
    {m m' : P → ℕ} {w : List A} (run : Runs H.net m w m') (x : X)
    (valid : H.valid m x) :
    ∃ t : H.State, t.val.1 = m' ∧ H.system.Path (w.map Label.action) ⟨(m, x), valid⟩ t := by
  induction run generalizing x with
  | nil m => exact ⟨⟨(m, x), valid⟩, rfl, .nil _⟩
  | @cons m w m' a enabled run ih =>
    obtain ⟨q, step⟩ := physical ⟨(m, x), valid⟩ a enabled
    have marking : q.val.1 = fire H.net m a enabled := step.1.choose_spec
    obtain ⟨t, target, path⟩ := ih q.val.2 (marking ▸ q.property)
    refine ⟨t, target, .cons step ?_⟩
    convert path using 1
    exact Subtype.ext (Prod.ext marking rfl)

/-- A checked candidate is indexed by the exact model, source, label, and target. -/
structure Accepted (H : Model P A X) (s : H.State) (label : Label A) where
  target : H.State
  step : H.system.step s label target

theorem Accepted.path (H : Model P A X) {s : H.State} {a : Label A}
    (accepted : Accepted H s a) : H.system.Path [a] s accepted.target :=
  .cons accepted.step (.nil _)

theorem Accepted.then_path (H : Model P A X) {s : H.State} {a b : Label A}
    (first : Accepted H s a) (second : Accepted H first.target b) :
    H.system.Path [a, b] s second.target :=
  .cons first.step (.cons second.step (.nil _))

def ofTotal (N : Net P A) (update : (P → ℕ) → X → A → X) : Model P A X where
  net := N
  valid _ _ := True
  guard _ _ _ := True
  reset m x a := some (update m x a)
  evolve _ _ x := x
  evolve_zero _ _ := rfl
  evolve_add _ _ _ _ := rfl
  canFlow _ _ := False

theorem ofTotal_action_iff (N : Net P A) (update : (P → ℕ) → X → A → X)
    (s t : (ofTotal N update).State) (a : A) :
    (ofTotal N update).Action s a t ↔ (coupled N update).step s.val a t.val := by
  constructor
  · rintro ⟨⟨enabled, marking⟩, _, reset⟩
    exact ⟨enabled, Prod.ext marking (Option.some.inj reset).symm⟩
  · rintro ⟨enabled, target⟩
    exact ⟨⟨enabled, congrArg Prod.fst target⟩, trivial,
      congrArg some (congrArg Prod.snd target).symm⟩

theorem ofTotal_no_delay (N : Net P A) (update : (P → ℕ) → X → A → X)
    (s t : (ofTotal N update).State) (duration : PositiveDuration) :
    ¬(ofTotal N update).system.step s (.delay duration) t := by
  intro step
  exact step.2.canFlow 0 duration.property

end MinervaOrder.PetriNet.Hybrid

/-- info: 'MinervaOrder.PetriNet.Hybrid.Model.Segment.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Model.Segment.source
/-- info: 'MinervaOrder.PetriNet.Hybrid.Model.Segment.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Model.Segment.target
/-- info: 'MinervaOrder.PetriNet.Hybrid.Model.segment_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Model.segment_zero_iff
/-- info: 'MinervaOrder.PetriNet.Hybrid.Model.segment_add_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Model.segment_add_iff
/-- info: 'MinervaOrder.PetriNet.Hybrid.Model.path_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Model.path_projects
/-- info: 'MinervaOrder.PetriNet.Hybrid.Model.runs_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Model.runs_lift
/-- info: 'MinervaOrder.PetriNet.Hybrid.Accepted.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Accepted.path
/-- info: 'MinervaOrder.PetriNet.Hybrid.Accepted.then_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Accepted.then_path
/-- info: 'MinervaOrder.PetriNet.Hybrid.ofTotal_action_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.ofTotal_action_iff
/-- info: 'MinervaOrder.PetriNet.Hybrid.ofTotal_no_delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.ofTotal_no_delay
/-- info: 'MinervaOrder.PetriNet.Hybrid.ofTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.ofTotal
