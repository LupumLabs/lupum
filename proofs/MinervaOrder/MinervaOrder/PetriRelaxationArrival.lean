import MinervaOrder.PetriRelaxationTrace

/-!
# First arrival at a finite horizon

The certificate retains a legal positive-delay path. Every proper prefix ends
strictly before the horizon, so instantaneous resets at arrival are excluded.
It certifies a supplied finite cut, not that an invocation reaches one.
-/

namespace MinervaOrder.PetriNet.TimedRelaxation

open scoped NNReal

def elapsed (w : List PositiveAction) : ℝ≥0 := (w.map PositiveAction.elapsed).sum

theorem elapsed_append (u v : List PositiveAction) :
    elapsed (u ++ v) = elapsed u + elapsed v := by
  simp [elapsed]

structure Arrival (start horizon : ℝ≥0) (w : List PositiveAction)
    (s t : (Samples.Place → ℕ) × Physical) : Prop where
  path : positive.Path w s t
  clock : start + elapsed w = horizon
  before : ∀ prior a suffix, w = prior ++ a :: suffix → start + elapsed prior < horizon

theorem arrival_cons_iff (start horizon : ℝ≥0) (a : PositiveAction) (w : List PositiveAction)
    (s t : (Samples.Place → ℕ) × Physical) :
    Arrival start horizon (a :: w) s t ↔ start < horizon ∧
      ∃ q, positive.step s a q ∧ Arrival (start + a.elapsed) horizon w q t := by
  constructor
  · intro arrival
    obtain ⟨q, step, path⟩ := (Spine.LTS.Path.cons_iff positive).mp arrival.path
    refine ⟨?_, q, step, path, ?_, ?_⟩
    · simpa [elapsed] using arrival.before [] a w rfl
    · simpa [elapsed, add_assoc] using arrival.clock
    · intro prior b suffix eq
      simpa [elapsed, add_assoc] using
        arrival.before (a :: prior) b suffix (congrArg (a :: ·) eq)
  · rintro ⟨before, q, step, arrival⟩
    refine ⟨.cons step arrival.path, ?_, ?_⟩
    · simpa [elapsed, add_assoc] using arrival.clock
    · intro prior b suffix eq
      cases prior with
      | nil => simpa [elapsed] using before
      | cons c prior =>
        have head := (List.cons.inj eq).1
        have tail := (List.cons.inj eq).2
        subst c
        simpa [elapsed, add_assoc] using arrival.before prior b suffix tail

theorem arrival_at_horizon_iff (horizon : ℝ≥0) (w : List PositiveAction)
    (s t : (Samples.Place → ℕ) × Physical) :
    Arrival horizon horizon w s t ↔ w = [] ∧ s = t := by
  constructor
  · intro arrival
    cases w with
    | nil => exact ⟨rfl, (Spine.LTS.Path.nil_iff positive).mp arrival.path⟩
    | cons a w =>
      have := arrival.before [] a w rfl
      simp [elapsed] at this
  · rintro ⟨rfl, rfl⟩
    exact ⟨.nil s, by simp [elapsed], by simp⟩

theorem Arrival.no_extension {start horizon : ℝ≥0} {w : List PositiveAction}
    {s t : (Samples.Place → ℕ) × Physical} (arrival : Arrival start horizon w s t)
    (a : PositiveAction) (suffix : List PositiveAction)
    (u : (Samples.Place → ℕ) × Physical) :
    ¬Arrival start horizon (w ++ a :: suffix) s u := by
  intro extended
  have := extended.before w a suffix rfl
  rw [arrival.clock] at this
  exact lt_irrefl _ this

theorem Arrival.last_is_flow {start horizon : ℝ≥0} {prior : List PositiveAction}
    {a : PositiveAction} {s t : (Samples.Place → ℕ) × Physical}
    (arrival : Arrival start horizon (prior ++ [a]) s t) :
    ∃ duration, a = PositiveAction.flow duration := by
  have before := arrival.before prior a [] rfl
  have clock := arrival.clock
  rw [elapsed_append] at clock
  cases a with
  | drive =>
    simp [elapsed, PositiveAction.elapsed, PositiveAction.reference, Action.elapsed] at clock
    exact False.elim ((ne_of_lt before) clock)
  | gain =>
    simp [elapsed, PositiveAction.elapsed, PositiveAction.reference, Action.elapsed] at clock
    exact False.elim ((ne_of_lt before) clock)
  | flow duration => exact ⟨duration, rfl⟩

theorem arrival_flow (start : ℝ≥0) (m : Samples.Place → ℕ) (x : Physical)
    (duration : PositiveDuration) :
    Arrival start (start + duration.val) [.flow duration] (m, x)
      (m, { x with content := MinervaOrder.Relaxation.evolve x.drive duration.val x.content }) := by
  refine ⟨.cons (flow_step m x duration.val) (.nil _), ?_, ?_⟩
  · simp [elapsed, PositiveAction.elapsed, PositiveAction.reference, Action.elapsed]
  · intro prior a suffix eq
    have lengths := congrArg List.length eq
    cases prior with
    | nil => simpa [elapsed] using lt_add_of_pos_right start duration.property
    | cons b prior => simp at lengths

/-- An ordinary reset changes the observation at the same clock after arrival. -/
theorem post_arrival_gain (start : ℝ≥0) (duration : PositiveDuration) :
    let initial := (net.initial, (⟨1, 1, 1⟩ : Physical))
    ∃ target : (Samples.Place → ℕ) × Physical,
      Arrival start (start + duration.val) [.flow duration] initial initial ∧
      positive.Path [.flow duration, .gain] initial target ∧
      start + elapsed [.flow duration, .gain] = start + duration.val ∧
      observe target.2 ≠ observe initial.2 ∧
      ¬Arrival start (start + duration.val) [.flow duration, .gain] initial target := by
  dsimp only
  have arrival : Arrival start (start + duration.val) [.flow duration]
      (net.initial, ⟨1, 1, 1⟩) (net.initial, ⟨1, 1, 1⟩) := by
    simpa [MinervaOrder.Relaxation.evolve] using
      arrival_flow start net.initial ⟨1, 1, 1⟩ duration
  have enabled : Enabled net net.initial .gain := by intro p; cases p <;> decide
  let target := (fire net net.initial .gain enabled, update net.initial ⟨1, 1, 1⟩ .gain)
  have gain : positive.step (net.initial, ⟨1, 1, 1⟩) .gain target := ⟨enabled, rfl⟩
  refine ⟨target, arrival, arrival.path.snoc gain, ?_, ?_, ?_⟩
  · simp [elapsed, PositiveAction.elapsed, PositiveAction.reference, Action.elapsed]
  · norm_num [target, update, observe]
  · exact arrival.no_extension .gain [] target

theorem pre_arrival_gain (start : ℝ≥0) (duration : PositiveDuration) :
    ∃ target, Arrival start (start + duration.val) [.gain, .flow duration]
      (net.initial, ⟨1, 1, 1⟩) target := by
  have enabled : Enabled net net.initial .gain := by intro p; cases p <;> decide
  let afterGain := (fire net net.initial .gain enabled, update net.initial ⟨1, 1, 1⟩ .gain)
  let target := (afterGain.1, update afterGain.1 afterGain.2 (.flow duration.val))
  refine ⟨target, ?_⟩
  apply (arrival_cons_iff _ _ _ _ _ _).mpr
  refine ⟨lt_add_of_pos_right start duration.property, afterGain, ⟨enabled, rfl⟩, ?_⟩
  simpa [target, update, PositiveAction.elapsed, PositiveAction.reference, Action.elapsed] using
    arrival_flow start afterGain.1 afterGain.2 duration

/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.elapsed_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.elapsed_append
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.arrival_cons_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.arrival_cons_iff
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.arrival_at_horizon_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.arrival_at_horizon_iff
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.Arrival.no_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.Arrival.no_extension
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.Arrival.last_is_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.Arrival.last_is_flow
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.arrival_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.arrival_flow
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.post_arrival_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.post_arrival_gain
/-- info: 'MinervaOrder.PetriNet.TimedRelaxation.pre_arrival_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.TimedRelaxation.pre_arrival_gain

end MinervaOrder.PetriNet.TimedRelaxation
