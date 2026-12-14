import MinervaOrder.IntuitionisticSerialCompletion

/-! Runs from the empty table assign each positive rank to exactly one removed profile. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature.Serial

variable {a k : ℕ} (code : Program (Fin a) k)

structure Ranked (state : State code) : Prop where
  unique : ∀ source target left right, state.records source = some left → state.records target = some right →
    left.rank = right.rank → source = target
  complete : ∀ rank, 0 < rank → rank ≤ state.count →
    ∃ source entry, state.records source = some entry ∧ entry.rank.val = rank

theorem initial_ranked : Ranked code (initial code) := by
  constructor
  · intro _ _ _ _ impossible
    cases impossible
  · intro rank positive bounded
    have : rank ≤ 0 := bounded
    omega

theorem remove_ranked (state : State code) (ranked : Ranked code state)
    (removed : LocalType code) (reason : code.Implications)
    (removable : Removable code state.records removed reason) :
    Ranked code (remove code state removed reason removable) := by
  constructor
  · intro source target left right sourceEntry targetEntry equal
    change insert code state.records removed _ source = some left at sourceEntry
    change insert code state.records removed _ target = some right at targetEntry
    by_cases sourceRemoved : source = removed
    · subst source
      rw [insert_source] at sourceEntry
      cases sourceEntry
      by_cases targetRemoved : target = removed
      · exact targetRemoved.symm
      · rw [insert_other code state.records removed target _ targetRemoved] at targetEntry
        have bounded := state.ranks target right targetEntry
        have same : state.count + 1 = right.rank.val := congrArg (fun rank : ℕ+ => rank.val) equal
        omega
    · rw [insert_other code state.records removed source _ sourceRemoved] at sourceEntry
      by_cases targetRemoved : target = removed
      · subst target
        rw [insert_source] at targetEntry
        cases targetEntry
        have bounded := state.ranks source left sourceEntry
        have same : left.rank.val = state.count + 1 := congrArg (fun rank : ℕ+ => rank.val) equal
        omega
      · rw [insert_other code state.records removed target _ targetRemoved] at targetEntry
        exact ranked.unique source target left right sourceEntry targetEntry equal
  · intro rank positive bounded
    change rank ≤ state.count + 1 at bounded
    by_cases last : rank = state.count + 1
    · refine ⟨removed, ⟨reason, ⟨state.count + 1, by omega⟩⟩, ?_, last.symm⟩
      exact insert_source code state.records removed _
    · obtain ⟨source, entry, present, same⟩ := ranked.complete rank positive (by omega)
      exact ⟨source, entry, insert_preserves code state.records removed _ removable.pending source entry present, same⟩

theorem run_ranked {start final : State code} {steps : ℕ}
    (run : Run code start steps final) (ranked : Ranked code start) : Ranked code final := by
  induction run with
  | nil => exact ranked
  | step state source reason removable rest ih =>
    exact ih (remove_ranked code state ranked source reason removable)

theorem initial_run_ranked {final : State code} {steps : ℕ}
    (run : Run code (initial code) steps final) : Ranked code final :=
  run_ranked code run (initial_ranked code)

end MinervaOrder.Intuitionistic.Finite.Signature.Serial

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.initial_ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.initial_ranked

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_ranked

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.run_ranked

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.initial_run_ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.initial_run_ranked
