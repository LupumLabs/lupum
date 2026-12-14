import MinervaOrder.IntuitionisticElimination

/-! Raw inclusion is strict on distinct witnesses, so population count is a progress measure. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature

variable {a k : ℕ} (code : Program (Fin a) k)

/-- Number of true atom and implication coordinates. -/
def popcount (key : Signature a code) : ℕ :=
  (Finset.univ.filter fun atom => key.1 atom = true).card +
    (Finset.univ.filter fun i => key.2 i = true).card

theorem popcount_le (key : Signature a code) : popcount code key ≤ a + code.impCount := by
  unfold popcount
  have atoms := Finset.card_filter_le Finset.univ fun atom => key.1 atom = true
  have bits := Finset.card_filter_le Finset.univ fun i => key.2 i = true
  rw [Finset.card_univ, Fintype.card_fin] at atoms
  rw [Finset.card_univ, Program.card_implications] at bits
  omega

/-- A proper inclusion has strictly more true coordinates. -/
theorem popcount_lt_of_includes (source target : Signature a code)
    (included : Includes code source target) (different : source ≠ target) :
    popcount code source < popcount code target := by
  classical
  rw [includes_iff_coordinates] at included
  obtain ⟨atoms, bits⟩ := included
  have atomsSub : (Finset.univ.filter fun atom => source.1 atom = true) ⊆
      Finset.univ.filter fun atom => target.1 atom = true := by
    intro atom member
    rw [Finset.mem_filter] at member ⊢
    exact ⟨Finset.mem_univ atom, atoms atom member.2⟩
  have bitsSub : (Finset.univ.filter fun i => source.2 i = true) ⊆
      Finset.univ.filter fun i => target.2 i = true := by
    intro i member
    rw [Finset.mem_filter] at member ⊢
    exact ⟨Finset.mem_univ i, bits i member.2⟩
  have atomsLe := Finset.card_le_card atomsSub
  have bitsLe := Finset.card_le_card bitsSub
  rcases (show (∃ atom, source.1 atom ≠ target.1 atom) ∨ ∃ i, source.2 i ≠ target.2 i by
      by_contra none
      push Not at none
      exact different (Prod.ext (funext none.1) (funext none.2))) with ⟨atom, differ⟩ | ⟨i, differ⟩
  · have strict : (Finset.univ.filter fun atom => source.1 atom = true) ⊂
        Finset.univ.filter fun atom => target.1 atom = true := by
      rw [Finset.ssubset_iff_of_subset atomsSub]
      refine ⟨atom, ?_, ?_⟩
      · rw [Finset.mem_filter]
        cases hs : source.1 atom <;> cases ht : target.1 atom <;> simp_all
      · rw [Finset.mem_filter]
        cases hs : source.1 atom <;> cases ht : target.1 atom <;> simp_all
    have := Finset.card_lt_card strict
    unfold popcount
    omega
  · have strict : (Finset.univ.filter fun i => source.2 i = true) ⊂
        Finset.univ.filter fun i => target.2 i = true := by
      rw [Finset.ssubset_iff_of_subset bitsSub]
      refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        cases hs : source.2 i <;> cases ht : target.2 i <;> simp_all
      · rw [Finset.mem_filter]
        cases hs : source.2 i <;> cases ht : target.2 i <;> simp_all
    have := Finset.card_lt_card strict
    unfold popcount
    omega

/-! ## Rank-free exclusions -/

/-- One chosen false implication per excluded profile; no rank field. -/
abbrev Choices := LocalType code → Option code.Implications

/-- The chosen implication is false, is not self-witnessed, and every local witness is excluded. -/
def ValidChoices (choices : Choices code) : Prop :=
  ∀ source, match choices source with
  | none => True
  | some i => source.val.2 i = false ∧ ¬Witness code source.val i source.val ∧
      ∀ target : LocalType code, Witness code source.val i target.val → choices target ≠ none

/-- Every chosen profile lies outside every supported set: population count descends along witnesses. -/
theorem choices_sound (members : Set (LocalType code)) (supported : Supported code members)
    (choices : Choices code) (valid : ValidChoices code choices) :
    ∀ source, choices source ≠ none → source ∉ members := by
  intro source
  suffices ∀ m, ∀ source : LocalType code, a + code.impCount - popcount code source.val = m →
      choices source ≠ none → source ∉ members from this _ source rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro source measure present member
  cases found : choices source with
  | none => exact present found
  | some i =>
    have checks := valid source
    rw [found] at checks
    obtain ⟨missing, noSelf, closure⟩ := checks
    obtain ⟨target, targetMember, witness⟩ := supported source member i missing
    have different : source.val ≠ target.val := fun same => noSelf (by rw [same] at witness ⊢; exact witness)
    have lt := popcount_lt_of_includes code source.val target.val witness.1 different
    have bounded := popcount_le code target.val
    exact ih (a + code.impCount - popcount code target.val) (by omega) target rfl
      (closure target witness) targetMember

/-- Ranked records already satisfy the rank-free obligations: their ranks are redundant. -/
theorem choices_of_exclusions (records : Exclusions code) (valid : ValidExclusions code records) :
    ValidChoices code fun source => (records source).map Exclusion.reason := by
  intro source
  cases found : records source with
  | none => simp only [found, Option.map_none]
  | some entry =>
    have checks := valid source
    rw [found] at checks
    simp only [found, Option.map_some]
    refine ⟨checks.1, ?_, ?_⟩
    · intro self
      have dependency := checks.2 source self
      rw [found] at dependency
      exact lt_irrefl _ dependency
    · intro target witness
      have dependency := checks.2 target witness
      cases stored : records target with
      | none =>
        rw [stored] at dependency
        exact dependency.elim
      | some _ => simp

/-- The population-count rank of a ranked record set is valid; it never exceeds `a + impCount + 1`. -/
theorem exclusions_popcount_sound (members : Set (LocalType code)) (supported : Supported code members)
    (records : Exclusions code) (valid : ValidExclusions code records) (source : LocalType code)
    (present : records source ≠ none) : source ∉ members :=
  choices_sound code members supported _ (choices_of_exclusions code records valid) source
    (by
      cases found : records source with
      | none => exact absurd found present
      | some _ => simp)

/-! ## Synchronous pruning stabilizes within the signature width -/

namespace Elimination

theorem first_removal (source : LocalType code) (absent : source ∉ survivors code) :
    ∃ r, source ∈ rounds code r ∧ source ∉ rounds code (r + 1) := by
  classical
  have exists_removed : ∃ r, source ∉ rounds code r := ⟨_, absent⟩
  let r0 := Nat.find exists_removed
  have removed : source ∉ rounds code r0 := Nat.find_spec exists_removed
  have positive : r0 ≠ 0 := by
    intro zero
    apply removed
    rw [zero]
    exact Finset.mem_univ source
  refine ⟨r0 - 1, ?_, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero positive)]⟩
  by_contra earlier
  exact Nat.find_min exists_removed (Nat.sub_lt (Nat.pos_of_ne_zero positive) Nat.one_pos) earlier

theorem survivors_subset_rounds (r : ℕ) : survivors code ⊆ rounds code r := by
  rcases Nat.lt_or_ge r (Fintype.card (LocalType code)) with lt | ge
  · exact rounds_antitone code lt.le
  · have fixed := stable_after code (stabilized code) (r - Fintype.card (LocalType code))
    rw [Nat.add_sub_cancel' ge] at fixed
    rw [survivors, ← fixed]

/-- Profiles removed at all are removed within `a + impCount + 1 - popcount` rounds. -/
theorem removed_by_popcount : ∀ m, ∀ source : LocalType code, source ∉ survivors code →
    a + code.impCount + 1 ≤ popcount code source.val + m → source ∉ rounds code m := by
  intro m
  induction m with
  | zero =>
    intro source _ bound
    have := popcount_le code source.val
    omega
  | succ m ih =>
    intro source absent bound
    obtain ⟨r, present, removed⟩ := first_removal code source absent
    obtain ⟨i, missing, noWitness⟩ := removed_reason code present removed
    intro member
    have retained : source ∈ prune code (rounds code m) := by
      change source ∈ rounds code (m + 1)
      exact member
    obtain ⟨target, targetMember, witness⟩ :=
      ((mem_prune code _ source).mp retained).2 i missing
    have different : source.val ≠ target.val := by
      intro same
      apply noWitness source present
      rw [same] at witness ⊢
      exact witness
    have lt := popcount_lt_of_includes code source.val target.val witness.1 different
    have targetAbsent : target ∉ survivors code :=
      fun survives => noWitness target (survivors_subset_rounds code r survives) witness
    exact ih target targetAbsent (by omega) targetMember

/-- The greatest supported set is reached after `a + impCount + 1` synchronous rounds. -/
theorem rounds_width : rounds code (a + code.impCount + 1) = survivors code := by
  classical
  apply Finset.Subset.antisymm
  · intro source member
    by_contra absent
    exact removed_by_popcount code (a + code.impCount + 1) source absent (by omega) member
  · exact survivors_subset_rounds code _

end Elimination

end MinervaOrder.Intuitionistic.Finite.Signature

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.popcount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.popcount_le
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.popcount_lt_of_includes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.popcount_lt_of_includes
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.choices_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.choices_sound
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.choices_of_exclusions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.choices_of_exclusions
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.exclusions_popcount_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.exclusions_popcount_sound
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.first_removal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.first_removal
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivors_subset_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivors_subset_rounds
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.removed_by_popcount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.removed_by_popcount
/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_width
