import MinervaOrder.IntuitionisticElimination

/-! Serial removal preserves old records and assigns each new dependency a later rank. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature.Serial

variable {a k : ℕ} (code : Program (Fin a) k)

noncomputable def remaining (records : Exclusions code) : Finset (LocalType code) := by
  classical
  exact Finset.univ.filter fun source => records source = none

theorem mem_remaining (records : Exclusions code) (source : LocalType code) :
    source ∈ remaining code records ↔ records source = none := by
  classical
  simp [remaining]

structure Removable (records : Exclusions code) (source : LocalType code)
    (reason : code.Implications) : Prop where
  pending : records source = none
  missing : source.val.2 reason = false
  blocked : ∀ target, records target = none → ¬Witness code source.val reason target.val

noncomputable def insert (records : Exclusions code) (source : LocalType code)
    (entry : Exclusion code) : Exclusions code := by
  classical
  exact Function.update records source (some entry)

theorem insert_source (records : Exclusions code) (source : LocalType code) (entry : Exclusion code) :
    insert code records source entry source = some entry := by
  classical
  simp [insert]

theorem insert_other (records : Exclusions code) (source target : LocalType code)
    (entry : Exclusion code) (different : target ≠ source) :
    insert code records source entry target = records target := by
  classical
  simp [insert, different]

theorem insert_preserves (records : Exclusions code) (source : LocalType code)
    (entry : Exclusion code) (pending : records source = none)
    (target : LocalType code) (prior : Exclusion code) (found : records target = some prior) :
    insert code records source entry target = some prior := by
  have different : target ≠ source := by rintro rfl; rw [pending] at found; cases found
  exact (insert_other code records source target entry different).trans found

theorem remaining_insert (records : Exclusions code) (source : LocalType code) (entry : Exclusion code) :
    remaining code (insert code records source entry) = (remaining code records).erase source := by
  classical
  ext target
  by_cases same : target = source
  · subst target
    simp [mem_remaining, insert_source]
  · simp [mem_remaining, insert_other, same]

theorem insert_valid (records : Exclusions code) (valid : ValidExclusions code records)
    (source : LocalType code) (entry : Exclusion code)
    (removable : Removable code records source entry.reason)
    (earlier : ∀ target prior, records target = some prior → prior.rank.val < entry.rank.val) :
    ValidExclusions code (insert code records source entry) := by
  intro current
  by_cases same : current = source
  · subst current
    rw [insert_source]
    refine ⟨removable.missing, ?_⟩
    intro target witness
    cases found : records target with
    | none => exact False.elim (removable.blocked target found witness)
    | some prior =>
      rw [insert_preserves code records source entry removable.pending target prior found]
      exact earlier target prior found
  · rw [insert_other code records source current entry same]
    have checked := valid current
    cases found : records current with
    | none => trivial
    | some prior =>
      rw [found] at checked
      refine ⟨checked.1, ?_⟩
      intro target witness
      have dependency := checked.2 target witness
      cases before : records target with
      | none => simp [before] at dependency
      | some predecessor =>
        rw [insert_preserves code records source entry removable.pending target predecessor before]
        simpa [before] using dependency

structure State where
  records : Exclusions code
  count : ℕ
  valid : ValidExclusions code records
  counted : count + (remaining code records).card = Fintype.card (LocalType code)
  ranks : ∀ source entry, records source = some entry → entry.rank.val ≤ count

noncomputable def initial : State code where
  records := fun _ => none
  count := 0
  valid := fun _ => trivial
  counted := by
    classical
    simp [remaining]
  ranks := by intro _ _ found; cases found

noncomputable def remove (state : State code) (source : LocalType code) (reason : code.Implications)
    (removable : Removable code state.records source reason) : State code where
  records := insert code state.records source ⟨reason, ⟨state.count + 1, by omega⟩⟩
  count := state.count + 1
  valid := insert_valid code state.records state.valid source _ removable
    (fun target prior found => Nat.lt_succ_of_le (state.ranks target prior found))
  counted := by
    classical
    rw [remaining_insert]
    have present := (mem_remaining code state.records source).mpr removable.pending
    have descent := Finset.card_erase_add_one present
    have counted := state.counted
    omega
  ranks := by
    intro target entry found
    by_cases same : target = source
    · subst target
      rw [insert_source] at found
      cases found
      exact le_rfl
    · rw [insert_other code state.records source target _ same] at found
      exact (state.ranks target entry found).trans (Nat.le_succ state.count)

theorem remove_count (state : State code) (source : LocalType code) (reason : code.Implications)
    (removable : Removable code state.records source reason) :
    (remove code state source reason removable).count = state.count + 1 := rfl

theorem remove_remaining (state : State code) (source : LocalType code) (reason : code.Implications)
    (removable : Removable code state.records source reason) :
    (remaining code (remove code state source reason removable).records).card + 1 =
      (remaining code state.records).card := by
  have before := state.counted
  have after := (remove code state source reason removable).counted
  rw [remove_count] at after
  omega

theorem count_bound (state : State code) : state.count ≤ Fintype.card (LocalType code) := by
  have counted := state.counted
  omega

theorem rank_bound (state : State code) (source : LocalType code) (entry : Exclusion code)
    (found : state.records source = some entry) : entry.rank.val ≤ 2 ^ (a + code.impCount) :=
  ((state.ranks source entry found).trans (count_bound code state)).trans (local_card_bound code)

theorem cannot_remove_twice (state : State code) (source : LocalType code) (reason : code.Implications)
    (removable : Removable code state.records source reason) (nextReason : code.Implications) :
    ¬Removable code (remove code state source reason removable).records source nextReason := by
  intro again
  have pending := again.pending
  change insert code state.records source _ source = none at pending
  rw [insert_source] at pending
  cases pending

end MinervaOrder.Intuitionistic.Finite.Signature.Serial

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.mem_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.mem_remaining

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_source

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_other

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_preserves

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.remaining_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.remaining_insert

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.insert_valid

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_count

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.remove_remaining

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.count_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.count_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.rank_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.rank_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Serial.cannot_remove_twice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Serial.cannot_remove_twice
