import MinervaOrder.SpinePassage

/-!
# What completed receiver contexts can distinguish

A fixed receiver exposes precisely those sender outcomes from which it can
complete. Joint observation cancels composition only on that completing domain.
-/

namespace MinervaOrder.Spine.Passage

variable {S S' A A' R B O P : Type*}
  {T : LTS S A} {T' : LTS S' A'} {U : LTS R B}
  {observe : S → O} {observe' : S' → O} {receive : O → R}

def completingInputs (T : LTS S A) (U : LTS R B) (observe : S → O)
    (receive : O → R) (s : S) : Set O :=
  {o | o ∈ T.outcomes observe s ∧ U.HasCompletion (receive o)}

theorem none_not_mem_joint_outcomes (observeB : R → P) (s : S) :
    none ∉ (system T U observe receive).outcomes (jointOutput observeB) (.upstream s) := by
  rintro ⟨v, _, ht, ho⟩
  cases v with
  | upstream t => exact upstream_not_terminal t ht
  | downstream o t => cases ho

private theorem completingInputs_subset (observeB : R → P) (s : S) (t : S')
    (h : (system T U observe receive).outcomes (jointOutput observeB) (.upstream s) ⊆
      (system T' U observe' receive).outcomes (jointOutput observeB) (.upstream t)) :
    completingInputs T U observe receive s ⊆ completingInputs T' U observe' receive t := by
  rintro o ⟨ho, z, hz, ht⟩
  have hb : observeB z ∈ U.outcomes observeB (receive o) := ⟨z, hz, ht, rfl⟩
  have hp := h ((mem_joint_outcomes_iff observeB s o (observeB z)).mpr ⟨ho, hb⟩)
  exact ⟨((mem_joint_outcomes_iff observeB t o (observeB z)).mp hp).1, z, hz, ht⟩

theorem joint_outcomes_eq_iff_completingInputs (observeB : R → P) (s : S) (t : S') :
    (system T U observe receive).outcomes (jointOutput observeB) (.upstream s) =
      (system T' U observe' receive).outcomes (jointOutput observeB) (.upstream t) ↔
    completingInputs T U observe receive s = completingInputs T' U observe' receive t := by
  constructor
  · intro h
    exact Set.Subset.antisymm (completingInputs_subset observeB s t h.subset)
      (completingInputs_subset observeB t s h.symm.subset)
  · intro h
    ext value
    cases value with
    | none =>
      exact iff_of_false (none_not_mem_joint_outcomes observeB s)
        (none_not_mem_joint_outcomes observeB t)
    | some pair =>
      rcases pair with ⟨o, b⟩
      rw [mem_joint_outcomes_iff, mem_joint_outcomes_iff]
      constructor
      · rintro ⟨ho, hb⟩
        have hc : o ∈ completingInputs T U observe receive s :=
          ⟨ho, LTS.outcomes_nonempty_iff.mp ⟨b, hb⟩⟩
        exact ⟨(h ▸ hc).1, hb⟩
      · rintro ⟨ho, hb⟩
        have hc : o ∈ completingInputs T' U observe' receive t :=
          ⟨ho, LTS.outcomes_nonempty_iff.mp ⟨b, hb⟩⟩
        exact ⟨(h.symm ▸ hc).1, hb⟩

theorem joint_outcomes_cancel (observeB : R → P) (s : S) (t : S')
    (left : ∀ o ∈ T.outcomes observe s, U.HasCompletion (receive o))
    (right : ∀ o ∈ T'.outcomes observe' t, U.HasCompletion (receive o)) :
    (system T U observe receive).outcomes (jointOutput observeB) (.upstream s) =
      (system T' U observe' receive).outcomes (jointOutput observeB) (.upstream t) ↔
    T.outcomes observe s = T'.outcomes observe' t := by
  rw [joint_outcomes_eq_iff_completingInputs]
  have hl : completingInputs T U observe receive s = T.outcomes observe s :=
    Set.ext fun o => ⟨And.left, fun ho => ⟨ho, left o ho⟩⟩
  have hr : completingInputs T' U observe' receive t = T'.outcomes observe' t :=
    Set.ext fun o => ⟨And.left, fun ho => ⟨ho, right o ho⟩⟩
  rw [hl, hr]

end MinervaOrder.Spine.Passage

/-- info: 'MinervaOrder.Spine.Passage.none_not_mem_joint_outcomes' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.none_not_mem_joint_outcomes

/-- info: 'MinervaOrder.Spine.Passage.joint_outcomes_eq_iff_completingInputs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.joint_outcomes_eq_iff_completingInputs

/-- info: 'MinervaOrder.Spine.Passage.joint_outcomes_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.joint_outcomes_cancel
