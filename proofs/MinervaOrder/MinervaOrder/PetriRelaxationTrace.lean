import MinervaOrder.PetriRelaxation
import MinervaOrder.PetriHybrid

/-!
# Positive-delay traces of exact relaxation

Removing zero-duration flow occurrences preserves finite endpoints and elapsed
time. It does not identify occurrence histories or preserve infinite divergence.
-/

namespace MinervaOrder.PetriNet.TimedRelaxation

open scoped NNReal

abbrev PositiveDuration := Hybrid.PositiveDuration

inductive PositiveAction
  | drive
  | gain
  | flow (duration : PositiveDuration)

def PositiveAction.reference : PositiveAction → Action
  | .drive => .drive
  | .gain => .gain
  | .flow duration => .flow duration.val

noncomputable def positive : Spine.LTS ((Samples.Place → ℕ) × Physical) PositiveAction where
  step s a t := (coupled net update).step s a.reference t

def Action.elapsed : Action → ℝ≥0
  | .drive | .gain => 0
  | .flow duration => duration

def PositiveAction.elapsed (a : PositiveAction) : ℝ≥0 := a.reference.elapsed

noncomputable def normalizeAction : Action → Option PositiveAction
  | .drive => some .drive
  | .gain => some .gain
  | .flow duration => if h : 0 < duration then some (.flow ⟨duration, h⟩) else none

noncomputable def normalize (w : List Action) : List PositiveAction := w.filterMap normalizeAction

theorem normalize_reference (w : List PositiveAction) :
    normalize (w.map PositiveAction.reference) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | drive => simpa [normalize, normalizeAction, PositiveAction.reference] using ih
    | gain => simpa [normalize, normalizeAction, PositiveAction.reference] using ih
    | flow duration =>
      simpa [normalize, normalizeAction, PositiveAction.reference, duration.property] using ih

theorem positive_path_iff {w : List PositiveAction}
    {s t : (Samples.Place → ℕ) × Physical} :
    positive.Path w s t ↔ (coupled net update).Path (w.map PositiveAction.reference) s t := by
  constructor
  · intro path
    induction path with
    | nil s => exact .nil s
    | cons step _ ih => exact .cons step ih
  · intro path
    induction w generalizing s with
    | nil => cases path; exact .nil _
    | cons a w ih =>
      cases path with
      | cons step tail => exact .cons step (ih tail)

theorem normalize_path_iff {w : List Action}
    {s t : (Samples.Place → ℕ) × Physical} :
    positive.Path (normalize w) s t ↔ (coupled net update).Path w s t := by
  induction w generalizing s with
  | nil => simp only [normalize, List.filterMap_nil, Spine.LTS.Path.nil_iff]
  | cons a w ih =>
    cases a with
    | drive =>
      simp only [normalize, List.filterMap_cons, normalizeAction,
        Spine.LTS.Path.cons_iff]
      exact exists_congr fun q => and_congr Iff.rfl ih
    | gain =>
      simp only [normalize, List.filterMap_cons, normalizeAction,
        Spine.LTS.Path.cons_iff]
      exact exists_congr fun q => and_congr Iff.rfl ih
    | flow duration =>
      by_cases h : 0 < duration
      · simp only [normalize, List.filterMap_cons, normalizeAction, dif_pos h,
          Spine.LTS.Path.cons_iff]
        exact exists_congr fun q => and_congr Iff.rfl ih
      · have hz : duration = 0 := le_antisymm (not_lt.mp h) zero_le
        subst duration
        simp only [normalize, List.filterMap_cons, normalizeAction, dif_neg h]
        constructor
        · intro path
          exact .cons (flow_zero s.1 s.2) (ih.mp path)
        · intro path
          cases path with
          | cons step tail =>
            obtain ⟨_, rfl⟩ := step
            have eq : (fire net s.1 (.flow 0) (by intro p; cases p <;> exact Nat.zero_le _),
                update s.1 s.2 (.flow 0)) = s := by
              apply Prod.ext
              · funext p
                simp [fire, net, kind, Samples.net]
              · simp [update]
            exact ih.mpr (eq ▸ tail)

theorem normalize_elapsed (w : List Action) :
    ((normalize w).map PositiveAction.elapsed).sum = (w.map Action.elapsed).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | drive => simpa [normalize, normalizeAction, PositiveAction.elapsed,
        PositiveAction.reference, Action.elapsed] using ih
    | gain => simpa [normalize, normalizeAction, PositiveAction.elapsed,
        PositiveAction.reference, Action.elapsed] using ih
    | flow duration =>
      by_cases h : 0 < duration
      · simpa [normalize, normalizeAction, h, PositiveAction.elapsed,
          PositiveAction.reference, Action.elapsed] using congrArg (duration + ·) ih
      · have hz : duration = 0 := le_antisymm (not_lt.mp h) zero_le
        simpa [normalize, normalizeAction, h, hz, Action.elapsed] using ih

theorem positive_not_terminal (s : (Samples.Place → ℕ) × Physical) :
    ¬positive.Terminal s := by
  intro terminal
  exact terminal (.flow ⟨1, by norm_num⟩) _ (flow_step s.1 s.2 1)

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.normalize_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.normalize_reference
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.positive_path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.positive_path_iff
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.normalize_path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.normalize_path_iff
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.normalize_elapsed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.normalize_elapsed
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.positive_not_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.positive_not_terminal

end MinervaOrder.PetriNet.TimedRelaxation
