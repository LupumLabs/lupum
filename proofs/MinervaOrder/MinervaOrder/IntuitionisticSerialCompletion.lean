import MinervaOrder.IntuitionisticSerialExclusions

/-! Every maximal serial removal schedule has the same realizable remainder. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature.Serial

variable {a k : ℕ} (code : Program (Fin a) k)

def Settled (state : State code) : Prop :=
  Supported code (remaining code state.records : Set (LocalType code))

theorem settled_iff_no_removal (state : State code) :
    Settled code state ↔ ¬∃ source reason, Removable code state.records source reason := by
  classical
  constructor
  · intro supported ⟨source, reason, removable⟩
    obtain ⟨target, present, witness⟩ := supported source
      ((mem_remaining code state.records source).mpr removable.pending) reason removable.missing
    exact removable.blocked target ((mem_remaining code state.records target).mp present) witness
  · intro stopped source present reason missing
    by_contra absent
    push Not at absent
    apply stopped
    refine ⟨source, reason, (mem_remaining code state.records source).mp present, missing, ?_⟩
    intro target pending
    exact absent target ((mem_remaining code state.records target).mpr pending)

theorem settled_iff_survivors (state : State code) :
    Settled code state ↔ remaining code state.records = Elimination.survivors code := by
  constructor
  · intro supported
    apply Finset.Subset.antisymm
    · exact Elimination.greatest code _ supported
    · intro source present
      exact (mem_remaining code state.records source).mpr
        (supported_survives code _ (Elimination.survivors_supported code) state.records state.valid present)
  · intro same
    unfold Settled
    rw [same]
    exact Elimination.survivors_supported code

theorem settled_agree (left right : State code) (leftDone : Settled code left)
    (rightDone : Settled code right) : remaining code left.records = remaining code right.records :=
  ((settled_iff_survivors code left).mp leftDone).trans
    ((settled_iff_survivors code right).mp rightDone).symm

theorem settled_realizable (state : State code) (done : Settled code state) (source : LocalType code) :
    state.records source = none ↔ ∃ n ≤ 2 ^ (a + code.impCount), ∃ F : Frame n,
      ∃ M : Model F (Fin a), ∃ w : Fin n, actual code M.semantic ⟨w⟩ = source.val := by
  rw [← mem_remaining, (settled_iff_survivors code state).mp done]
  exact Elimination.survivor_iff_realizable code source

inductive Run : State code → ℕ → State code → Prop
  | nil (state) : Run state 0 state
  | step (state : State code) (source : LocalType code) (reason : code.Implications)
      (removable : Removable code state.records source reason) {steps : ℕ} {final : State code}
      (rest : Run (remove code state source reason removable) steps final) : Run state (steps + 1) final

theorem run_count {start final : State code} {steps : ℕ} (run : Run code start steps final) :
    final.count = start.count + steps := by
  induction run with
  | nil => omega
  | step state source reason removable rest ih =>
    rw [remove_count] at ih
    omega

theorem run_zero {start final : State code} (run : Run code start 0 final) : final = start := by
  cases run
  rfl

theorem run_trans {start middle final : State code} {firstSteps lastSteps : ℕ}
    (first : Run code start firstSteps middle) (last : Run code middle lastSteps final) :
    Run code start (firstSteps + lastSteps) final := by
  induction first with
  | nil => simpa using last
  | step state source reason removable rest ih =>
    simpa only [Nat.add_assoc, Nat.add_comm 1] using Run.step state source reason removable (ih last)

theorem run_bound {start final : State code} {steps : ℕ} (run : Run code start steps final) :
    steps ≤ (remaining code start.records).card := by
  have counts := run_count code run
  have upper := count_bound code final
  have counted := start.counted
  omega

theorem run_preserves {start final : State code} {steps : ℕ} (run : Run code start steps final)
    (source : LocalType code) (entry : Exclusion code) (found : start.records source = some entry) :
    final.records source = some entry := by
  induction run with
  | nil => exact found
  | step state removed reason removable rest ih =>
    apply ih
    exact insert_preserves code state.records removed _ removable.pending source entry found

theorem maximal_run {start final : State code} {steps : ℕ} (run : Run code start steps final)
    (stopped : ¬∃ source reason, Removable code final.records source reason) :
    steps ≤ (remaining code start.records).card ∧
      remaining code final.records = Elimination.survivors code :=
  ⟨run_bound code run,
    (settled_iff_survivors code final).mp ((settled_iff_no_removal code final).mpr stopped)⟩

theorem maximal_runs_agree {start left right : State code} {leftSteps rightSteps : ℕ}
    (leftRun : Run code start leftSteps left) (rightRun : Run code start rightSteps right)
    (leftStopped : ¬∃ source reason, Removable code left.records source reason)
    (rightStopped : ¬∃ source reason, Removable code right.records source reason) :
    leftSteps = rightSteps ∧ remaining code left.records = remaining code right.records := by
  have same := (maximal_run code leftRun leftStopped).2.trans (maximal_run code rightRun rightStopped).2.symm
  have leftCount := run_count code leftRun
  have rightCount := run_count code rightRun
  have leftSize := left.counted
  have rightSize := right.counted
  rw [same] at leftSize
  exact ⟨by omega, same⟩

theorem completion (start : State code) :
    ∃ steps final, Run code start steps final ∧ Settled code final ∧
      steps ≤ (remaining code start.records).card := by
  classical
  have finish : ∀ size (state : State code), (remaining code state.records).card = size →
      ∃ steps final, Run code state steps final ∧ Settled code final := by
    intro size
    induction size using Nat.strong_induction_on with
    | h size ih =>
      intro state sizeEq
      by_cases done : Settled code state
      · exact ⟨0, state, .nil state, done⟩
      · have possible := mt (settled_iff_no_removal code state).mpr done
        obtain ⟨source, reason, removable⟩ := not_not.mp possible
        let next := remove code state source reason removable
        have descent : (remaining code next.records).card < size := by
          have drops := remove_remaining code state source reason removable
          dsimp [next]
          omega
        obtain ⟨steps, final, run, settled⟩ := ih _ descent next rfl
        exact ⟨steps + 1, final, .step state source reason removable run, settled⟩
  obtain ⟨steps, final, run, settled⟩ := finish _ start rfl
  exact ⟨steps, final, run, settled, run_bound code run⟩

theorem initial_completion :
    ∃ steps final, Run code (initial code) steps final ∧ Settled code final ∧
      steps ≤ 2 ^ (a + code.impCount) := by
  obtain ⟨steps, final, run, settled, _⟩ := completion code (initial code)
  have counts := run_count code run
  have bounded := (count_bound code final).trans (local_card_bound code)
  change final.count = 0 + steps at counts
  exact ⟨steps, final, run, settled, by omega⟩

end MinervaOrder.Intuitionistic.Finite.Signature.Serial

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_zero

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_trans

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.maximal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.maximal_run

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.maximal_runs_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.maximal_runs_agree

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_iff_no_removal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_iff_no_removal

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_iff_survivors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_iff_survivors

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_agree

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_realizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.settled_realizable

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_count

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_preserves

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.completion

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.initial_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.initial_completion
