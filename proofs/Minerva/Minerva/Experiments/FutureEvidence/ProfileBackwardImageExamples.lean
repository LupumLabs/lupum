import Minerva.Experiments.FutureEvidence.ProfileBackwardImage

/-! Selective completeness, unbounded ambient data, and genuinely delayed multiplication. -/

namespace Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension ProfileBackwardImage

section Basic

variable {C : Type} [SemilatticeSup C] [OrderBot C]

/-- The current Nat component is transient; only the second component survives propagation. -/
def projection : Propagation (ℕ × C) where
  map x := (0, x.2)
  bottom := rfl
  join _ _ := rfl
  idempotent _ := rfl

theorem fixed_first (b : Fixed (projection (C := C))) : b.1.1 = 0 :=
  (congrArg Prod.fst b.2).symm

theorem ambient_no_countable_bound : ¬ ∃ b : ℕ × C, ∀ n, (n, (⊥ : C)) ≤ b := by
  rintro ⟨b, bound⟩
  exact Nat.not_succ_le_self b.1 (bound (b.1 + 1)).1

end Basic

section Complete

variable {C : Type} [CompleteLattice C]

theorem projection_complete : HasIncreasingSups (projection (C := C)) := by
  intro u _
  refine ⟨⟨(0, ⨆ n, (u n).1.2), rfl⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(fixed_first (u n)).le, le_iSup (fun j => (u j).1.2) n⟩
  · intro b bound
    exact ⟨Nat.zero_le _, iSup_le (fun n => (bound (Set.mem_range_self n)).2)⟩

theorem projection_futureSup {m : ℕ} (d : Tail (ℕ × C) m) (k : { k : ℕ // m ≤ k }) :
    (futureSup projection projection_complete d k).1.2 = ⨆ n, (d (after k n)).2 := by
  apply le_antisymm
  · have bound : futureSup projection projection_complete d k ≤
        (⟨(0, ⨆ n, (d (after k n)).2), rfl⟩ : Fixed (projection (C := C))) := by
      apply imageSup_le
      intro n
      exact ⟨le_rfl, le_iSup (fun n => (d (after k n)).2) n⟩
    exact bound.2
  · exact iSup_le (fun n => (image_le_futureSup projection projection_complete d k n).2)

theorem projection_formula {m : ℕ} (d : Tail (ℕ × C) m) (k : { k : ℕ // m ≤ k }) :
    (realize projection projection_complete d).1 k =
      ((d k).1, (d k).2 ⊔ ⨆ n, (d (after k n)).2) := by
  apply Prod.ext
  · change (d k).1 ⊔ (futureSup projection projection_complete d k).1.1 = (d k).1
    rw [fixed_first]
    exact sup_bot_eq _
  · change (d k).2 ⊔ (futureSup projection projection_complete d k).1.2 = _
    rw [projection_futureSup]

end Complete

abbrev BooleanData := ℕ × Set Unit

def lateDatum (N : ℕ) : Tail BooleanData 0 := fun k =>
  (k.1, if k.1 = N then Set.univ else ∅)

def emptyDatum : Tail BooleanData 0 := fun k => (k.1, ∅)

theorem late_agrees_on_prefix (H : ℕ) (k : { k : ℕ // 0 ≤ k }) (within : k.1 ≤ H) :
    lateDatum (H + 1) k = emptyDatum k := by
  have different : k.1 ≠ H + 1 := by omega
  simp only [lateDatum, emptyDatum, if_neg different]

theorem arbitrarily_late_influence (H : ℕ) :
    (realize projection projection_complete (lateDatum (H + 1))).1 ⟨0, le_rfl⟩ ≠
      (realize projection projection_complete emptyDatum).1 ⟨0, le_rfl⟩ := by
  intro same
  have first := congrArg Prod.snd same
  rw [projection_formula, projection_formula] at first
  dsimp only at first
  have member : () ∈ (lateDatum (H + 1) ⟨0, le_rfl⟩).2 ⊔
      ⨆ n, (lateDatum (H + 1) (after ⟨0, le_rfl⟩ n)).2 := by
    apply Set.mem_union_right
    apply Set.mem_iUnion.mpr
    refine ⟨H, ?_⟩
    simp [lateDatum, after, Nat.add_comm]
  rw [first] at member
  simp [emptyDatum] at member

def truth : Fixed (projection (C := Set Unit)) := ⟨(0, Set.univ), rfl⟩

theorem boolean_fixed_cases (b : Fixed (projection (C := Set Unit))) :
    b = fixedBottom projection ∨ b = truth := by
  classical
  by_cases present : () ∈ b.1.2
  · right
    apply Subtype.ext
    apply Prod.ext (fixed_first b)
    ext u
    cases u
    simp only [truth, Set.mem_univ, iff_true]
    exact present
  · left
    apply Subtype.ext
    apply Prod.ext (fixed_first b)
    ext u
    cases u
    change () ∈ b.1.2 ↔ False
    exact iff_false_intro present

theorem boolean_fixed_distinct : fixedBottom (projection (C := Set Unit)) ≠ truth := by
  intro same
  have sets := congrArg (fun b => b.1.2) same
  change (∅ : Set Unit) = Set.univ at sets
  have membership := congrArg (fun s : Set Unit => () ∈ s) sets
  simp at membership

set_option backward.isDefEq.respectTransparency false in
/-- A genuine thin delayed profile, not a raw tuple or an assumed future evaluator. -/
def delayed (N : ℕ) : Behavior (values (projection (C := Set Unit))) 0 where
  app {n} _ := if N ≤ n then {constant projection n truth} else ∅
  transport := by
    intro n k f g a member
    by_cases hn : N ≤ n
    · rw [if_pos hn] at member
      change Value projection n at a
      change a ∈ ({constant projection n truth} : Finset (Value projection n)) at member
      rw [Finset.mem_singleton] at member
      subst a
      have hk : N ≤ k := hn.trans (leOfHom g)
      change constant projection k truth ∈ (if N ≤ k then _ else _)
      rw [if_pos hk]
      exact Finset.mem_singleton_self _
    · rw [if_neg hn] at member
      exact False.elim (Finset.notMem_empty a member)

theorem delayed_current_empty (N : ℕ) (positive : 0 < N) : (delayed N).app (𝟙 0) = ∅ := by
  exact if_neg (by omega)

set_option backward.isDefEq.respectTransparency false in
theorem delayed_value (N : ℕ) :
    evaluate projection projection_complete (delayed N) = constant projection 0 truth := by
  apply (joins projection).antisymm
  · apply evaluate_least
    intro n f a member k
    by_cases hn : N ≤ n
    · change a ∈ (if N ≤ n then _ else _) at member
      rw [if_pos hn] at member
      change Value projection n at a
      change a ∈ ({constant projection n truth} : Finset (Value projection n)) at member
      rw [Finset.mem_singleton] at member
      subst a
      exact le_rfl
    · change a ∈ (if N ≤ n then _ else _) at member
      rw [if_neg hn] at member
      exact False.elim (Finset.notMem_empty a member)
  · intro k
    let n := max N k.1
    have born : constant projection n truth ∈ (delayed N).app (homOfLE (Nat.zero_le n)) := by
      change _ ∈ (if N ≤ n then _ else _)
      rw [if_pos (le_max_left _ _)]
      exact Finset.mem_singleton_self _
    have lower := evaluate_upper projection projection_complete (delayed N) n
      (homOfLE (Nat.zero_le n)) _ born ⟨n, le_rfl⟩
    have moved := map_mono projection lower
    have earlier := image_antitone projection (evaluate projection projection_complete (delayed N))
      (i := k) (j := ⟨n, Nat.zero_le n⟩) (le_max_right _ _)
    change (0, Set.univ) ≤ (evaluate projection projection_complete (delayed N)).1 k
    exact ⟨Nat.zero_le _, (moved.trans earlier).2⟩

noncomputable def outer (N : ℕ) : Behavior (diagram (values (projection (C := Set Unit)))) 0 :=
  Behavior.pure (delayed N)

set_option backward.isDefEq.respectTransparency false in
theorem outer_join_current_empty (N : ℕ) (positive : 0 < N) :
    (outer N).join.app (𝟙 0) = ∅ := by
  unfold outer
  rw [join_pure]
  exact delayed_current_empty N positive

set_option backward.isDefEq.respectTransparency false in
theorem outer_present_inner_delayed (N : ℕ) (positive : 0 < N) :
    (outer N).app (𝟙 0) = {delayed N} ∧
      (delayed N).app (𝟙 0) = ∅ ∧
      (outer N).join.app (𝟙 0) = ∅ ∧
      evaluate projection projection_complete (outer N).join = constant projection 0 truth ∧
      evaluate projection projection_complete
        ((outer N).map (algebra projection projection_complete).a) = constant projection 0 truth := by
  have mapped : evaluate projection projection_complete
      ((outer N).map (algebra projection projection_complete).a) = constant projection 0 truth := by
    unfold outer
    rw [Behavior.map_pure]
    exact (Algebra.action_pure (algebra projection projection_complete) 0 _).trans (delayed_value N)
  refine ⟨Behavior.pure_current _, delayed_current_empty N positive,
    outer_join_current_empty N positive, ?_, mapped⟩
  exact (Algebra.action_join (algebra projection projection_complete) 0 (outer N)).trans mapped

def identityNat : Propagation ℕ where
  map := id
  bottom := rfl
  join _ _ := rfl
  idempotent _ := rfl

theorem identity_no_image_sups : ¬ HasIncreasingSups identityNat := by
  intro complete
  let u : ℕ → Fixed identityNat := fun n => ⟨n, rfl⟩
  obtain ⟨b, bound, _⟩ := complete u (fun _ _ h => h)
  exact Nat.not_succ_le_self b.1 (bound (Set.mem_range_self (b.1 + 1)))

theorem identity_no_full_action :
    ¬ Nonempty (OrderedDiagram.StableSuprema (joins identityNat).ordered) := by
  rw [nonempty_suprema_iff]
  exact identity_no_image_sups

theorem identity_births_no_bound :
    ¬ ∃ x, (joins identityNat).ordered.UpperBound
      (imageBirths identityNat (fun n => ⟨n, rfl⟩) 0) x := by
  rintro ⟨x, bound⟩
  let n := x.1 ⟨0, le_rfl⟩ + 1
  have lower := bound n (homOfLE (Nat.zero_le n)) (constant identityNat n ⟨n, rfl⟩)
    (imageBirths_member identityNat (fun n => ⟨n, rfl⟩) (homOfLE (Nat.zero_le n))) ⟨n, le_rfl⟩
  have earlier := image_antitone identityNat x (i := ⟨0, le_rfl⟩) (j := ⟨n, Nat.zero_le n⟩)
    (Nat.zero_le n)
  exact Nat.not_succ_le_self _ (lower.trans earlier)

end Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.fixed_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.fixed_first

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.ambient_no_countable_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.ambient_no_countable_bound

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection_complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection_complete

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection_futureSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection_futureSup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.projection_formula

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.BooleanData' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.BooleanData

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.lateDatum' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.lateDatum

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.emptyDatum' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.emptyDatum

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.late_agrees_on_prefix' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.late_agrees_on_prefix

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.arbitrarily_late_influence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.arbitrarily_late_influence

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.truth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.truth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.boolean_fixed_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.boolean_fixed_cases

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.boolean_fixed_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.boolean_fixed_distinct

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.delayed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.delayed_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.delayed_current_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.delayed_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.delayed_value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.outer

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.outer_join_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.outer_join_current_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.outer_present_inner_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.outer_present_inner_delayed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identityNat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identityNat

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identity_no_image_sups' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identity_no_image_sups

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identity_no_full_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identity_no_full_action

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identity_births_no_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBackwardImageExamples.identity_births_no_bound
