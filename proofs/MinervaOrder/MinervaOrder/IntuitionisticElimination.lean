import MinervaOrder.IntuitionisticSignatureExclusions

/-! Exhaustive removal separates realizable profiles from ranked exclusions. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature.Elimination

variable {a k : ℕ} (code : Program (Fin a) k)

noncomputable def prune (members : Finset (LocalType code)) : Finset (LocalType code) := by
  classical
  exact members.filter fun source => ∀ i : code.Implications, source.val.2 i = false →
    ∃ target ∈ members, Witness code source.val i target.val

noncomputable def rounds : ℕ → Finset (LocalType code)
  | 0 => Finset.univ
  | r + 1 => prune code (rounds r)

theorem mem_prune (members : Finset (LocalType code)) (source : LocalType code) :
    source ∈ prune code members ↔ source ∈ members ∧
      ∀ i : code.Implications, source.val.2 i = false →
        ∃ target ∈ members, Witness code source.val i target.val := by
  classical
  exact Finset.mem_filter

theorem rounds_step_subset (r : ℕ) : rounds code (r + 1) ⊆ rounds code r := by
  intro source present
  exact ((mem_prune code _ _).mp present).1

theorem rounds_antitone : Antitone (rounds code) :=
  antitone_nat_of_succ_le (rounds_step_subset code)

theorem stable_after {r : ℕ} (fixed : rounds code (r + 1) = rounds code r) (d : ℕ) :
    rounds code (r + d) = rounds code r := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change prune code (rounds code (r + d)) = rounds code r
    rw [ih]
    exact fixed

theorem stabilized :
    rounds code (Fintype.card (LocalType code) + 1) = rounds code (Fintype.card (LocalType code)) := by
  classical
  let size := Fintype.card (LocalType code)
  have descent : ∀ r, (∀ t < r, rounds code (t + 1) ≠ rounds code t) →
      (rounds code r).card + r ≤ size := by
    intro r strict
    induction r with
    | zero => simp [rounds, size]
    | succ r ih =>
      have previous := ih (fun t lt => strict t (by omega))
      have smaller : (rounds code (r + 1)).card < (rounds code r).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨rounds_step_subset code r, strict r (Nat.lt_succ_self r)⟩)
      omega
  obtain ⟨r, bound, fixed⟩ : ∃ r ≤ size, rounds code (r + 1) = rounds code r := by
    by_contra absent
    push Not at absent
    have impossible := descent (size + 1) (fun t lt => absent t (by omega))
    omega
  have atSize := stable_after code fixed (size - r)
  have atNext := stable_after code fixed (size + 1 - r)
  rw [Nat.add_sub_of_le bound] at atSize
  rw [Nat.add_sub_of_le (show r ≤ size + 1 by omega)] at atNext
  exact atNext.trans atSize.symm

noncomputable def survivors : Finset (LocalType code) :=
  rounds code (Fintype.card (LocalType code))

theorem survivors_supported : Supported code (survivors code : Set (LocalType code)) := by
  intro source present i missing
  have fixed := stabilized code
  have retained : source ∈ rounds code (Fintype.card (LocalType code) + 1) := fixed.symm ▸ present
  exact ((mem_prune code _ source).mp retained).2 i missing

theorem supported_survives_rounds (members : Set (LocalType code)) (supported : Supported code members)
    (r : ℕ) : members ⊆ (rounds code r : Set (LocalType code)) := by
  classical
  induction r with
  | zero => intro source _; exact Finset.mem_univ source
  | succ r ih =>
    intro source present
    apply (mem_prune code _ source).mpr
    refine ⟨ih present, ?_⟩
    intro i missing
    obtain ⟨target, member, witness⟩ := supported source present i missing
    exact ⟨target, ih member, witness⟩

theorem greatest (members : Set (LocalType code)) (supported : Supported code members) :
    members ⊆ (survivors code : Set (LocalType code)) :=
  supported_survives_rounds code members supported _

theorem removed_reason {r : ℕ} {source : LocalType code}
    (present : source ∈ rounds code r) (removed : source ∉ rounds code (r + 1)) :
    ∃ i : code.Implications, source.val.2 i = false ∧
      ∀ target ∈ rounds code r, ¬Witness code source.val i target.val := by
  classical
  have failure := (mem_prune code (rounds code r) source).not.mp removed
  simp only [present, true_and] at failure
  push Not at failure
  exact failure

theorem rounds_exclusions (r : ℕ) :
    ∃ records : Exclusions code, ValidExclusions code records ∧
      (∀ source, records source = none ↔ source ∈ rounds code r) ∧
      ∀ source entry, records source = some entry → entry.rank.val ≤ r := by
  classical
  induction r with
  | zero =>
    exact ⟨fun _ => none, fun _ => trivial, fun _ => by simp [rounds],
      fun _ _ found => by cases found⟩
  | succ r ih =>
    obtain ⟨records, valid, absent, ranks⟩ := ih
    let next : Exclusions code := fun source =>
      if missing : records source = none then
        if kept : source ∈ rounds code (r + 1) then none
        else some ⟨(removed_reason code ((absent source).mp missing) kept).choose, ⟨r + 1, by omega⟩⟩
      else records source
    have retained : ∀ source entry, records source = some entry → next source = some entry := by
      intro source entry found
      simp [next, found]
    refine ⟨next, ?_, ?_, ?_⟩
    · intro source
      by_cases missing : records source = none
      · by_cases kept : source ∈ rounds code (r + 1)
        · have empty : next source = none := by simp [next, missing, kept]
          rw [empty]
          trivial
        · have removed := kept
          have added : next source = some
              ⟨(removed_reason code ((absent source).mp missing) removed).choose, ⟨r + 1, by omega⟩⟩ := by
            simp [next, missing, removed]
          rw [added]
          have reason := (removed_reason code ((absent source).mp missing) removed).choose_spec
          refine ⟨reason.1, ?_⟩
          intro target witness
          have notPresent : target ∉ rounds code r := fun member => reason.2 target member witness
          have found : records target ≠ none := fun empty => notPresent ((absent target).mp empty)
          cases prior : records target with
          | none => exact False.elim (found prior)
          | some entry =>
            rw [retained target entry prior]
            have bound := ranks target entry prior
            change entry.rank.val < r + 1
            omega
      · have same : next source = records source := by simp [next, missing]
        rw [same]
        have checked := valid source
        cases found : records source with
        | none => exact False.elim (missing found)
        | some entry =>
          rw [found] at checked
          refine ⟨checked.1, ?_⟩
          intro target witness
          have prior := checked.2 target witness
          cases before : records target with
          | none => simp [before] at prior
          | some predecessor =>
            rw [retained target predecessor before]
            simpa [before] using prior
    · intro source
      by_cases missing : records source = none
      · simp only [next, missing, ↓reduceDIte]
        split <;> simp_all
      · have removed : source ∉ rounds code (r + 1) :=
          fun present => missing ((absent source).mpr (rounds_step_subset code r present))
        simp [next, missing, removed]
    · intro source entry found
      dsimp only [next] at found
      split at found
      · split at found
        · cases found
        · cases found; exact le_rfl
      · exact (ranks source entry found).trans (Nat.le_succ r)

theorem complete_exclusions :
    ∃ records : Exclusions code, ValidExclusions code records ∧
      (∀ source, records source = none ↔ source ∈ survivors code) ∧
      ∀ source entry, records source = some entry → entry.rank.val ≤ 2 ^ (a + code.impCount) := by
  obtain ⟨records, valid, absent, ranks⟩ := rounds_exclusions code (Fintype.card (LocalType code))
  exact ⟨records, valid, absent, fun source entry found =>
    (ranks source entry found).trans (local_card_bound code)⟩

theorem survivor_iff_supported (source : LocalType code) :
    source ∈ survivors code ↔ ∃ members : Set (LocalType code), Supported code members ∧ source ∈ members :=
  ⟨fun present => ⟨survivors code, survivors_supported code, present⟩,
    fun ⟨members, supported, present⟩ => greatest code members supported present⟩

theorem survivor_iff_realizable (source : LocalType code) :
    source ∈ survivors code ↔ ∃ n ≤ 2 ^ (a + code.impCount), ∃ F : Frame n,
      ∃ M : Model F (Fin a), ∃ w : Fin n, actual code M.semantic ⟨w⟩ = source.val := by
  classical
  constructor
  · intro present
    obtain ⟨n, bound, keys, _, covers, supported⟩ :=
      supported_finite_palette code (survivors code) (survivors_supported code)
    have member : source ∈ (survivors code : Set (LocalType code)) := present
    rw [← covers] at member
    obtain ⟨w, same⟩ := member
    refine ⟨n, bound, (palette code keys).frame, (palette code keys).model, w, ?_⟩
    apply decoded_injective code
    · funext atom
      change decide ((palette code keys).model.semantic.Forces ⟨w⟩ (.atom atom)) = source.val.1 atom
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      change (keys w).val.1 atom = true ↔ source.val.1 atom = true
      rw [same]
    · funext node
      apply Bool.eq_iff_iff.mpr
      rw [actual_values_iff, (palette code keys).forces_iff code supported]
      simp only [palette, same]
  · rintro ⟨n, _, F, M, w, same⟩
    exact greatest code _ (actual_supported code M.semantic) ⟨⟨w⟩, Subtype.ext same⟩

end MinervaOrder.Intuitionistic.Finite.Signature.Elimination

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.mem_prune' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.mem_prune

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_step_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_step_subset

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_antitone

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.stable_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.stable_after

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.stabilized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.stabilized

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivors_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivors_supported

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.supported_survives_rounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.supported_survives_rounds

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.greatest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.greatest

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.removed_reason' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.removed_reason

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_exclusions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.rounds_exclusions

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.complete_exclusions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.complete_exclusions

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivor_iff_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivor_iff_supported

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivor_iff_realizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.Elimination.survivor_iff_realizable
