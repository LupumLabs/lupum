import Lupum.Order.JoinCapacity

/-!
# Reducing the number of ranks in a column

Merging two consecutive ranks in one column commutes with pair joins. A merge
that destroys incomparability has a witness at its lower rank, deficient in
that column. Counting these witnesses bounds the height of a reduced column
by the width of the certified outputs.
-/

namespace Lupum.Order.JoinCapacity

variable {C I : Type*} [DecidableEq C]

/-- Identify `k` and `k + 1` in column `c`, shifting the higher ranks down. -/
def merge (c : C) (k : ℕ) (p : C → ℕ) (d : C) : ℕ :=
  if d = c ∧ k < p d then p d - 1 else p d

theorem merge_le (c : C) (k : ℕ) (p : C → ℕ) : merge c k p ≤ p := by
  intro d
  unfold merge
  split
  · exact Nat.sub_le _ _
  · exact le_rfl

theorem merge_column_mono (c : C) (k : ℕ) {p q : C → ℕ} {d : C} (h : p d ≤ q d) :
    merge c k p d ≤ merge c k q d := by
  unfold merge
  by_cases hdc : d = c
  · subst d
    simp only [true_and]
    split <;> split <;> omega
  · simp only [hdc, false_and, ↓reduceIte, h]

theorem merge_sup (c : C) (k : ℕ) (p q : C → ℕ) :
    merge c k (p ⊔ q) = merge c k p ⊔ merge c k q := by
  funext d
  have hm : Monotone (fun t : ℕ => if d = c ∧ k < t then t - 1 else t) :=
    fun {a b} h => merge_column_mono c k (p := fun _ => a) (q := fun _ => b) (d := d) h
  exact hm.map_max (a := p d) (b := q d)

/-- A gap is essential when merging its two ranks makes two distinct indices
comparable. The original family will be an antichain by the pair hypotheses. -/
def Essential (x : I → C → ℕ) (c : C) (k : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ merge c k (x j) ≤ merge c k (x i)

variable {x : I → C → ℕ} {Y : Finset (C → ℕ)} {w k h : ℕ} {c : C}

/-- The lower witness dominates the upper witness in all the other columns. -/
theorem essential_projection (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) (he : Essential x c k) :
    ∃ i j, i ≠ j ∧ x i c = k ∧ x j c = k + 1 ∧ ∀ d, d ≠ c → x j d ≤ x i d := by
  obtain ⟨i, j, hij, hle⟩ := he
  have hoff (d : C) (hd : d ≠ c) : x j d ≤ x i d := by
    simpa only [merge, hd, false_and, ↓reduceIte] using hle d
  have hlt : x i c < x j c := by
    by_contra! h
    have hji : x j ≤ x i := by
      intro d
      by_cases hd : d = c
      · exact hd.symm ▸ h
      · exact hoff d hd
    exact hout i (sup_eq_left.mpr hji ▸ hpair i j hij)
  have hc := hle c
  simp only [merge, true_and] at hc
  have hranks : x i c = k ∧ x j c = k + 1 := by split at hc <;> split at hc <;> omega
  exact ⟨i, j, hij, hranks.1, hranks.2, hoff⟩

/-- Conversely, the projection test suffices for a merge to create comparability. -/
theorem essential_of_projection {i j : I} (hij : i ≠ j) (hi : x i c = k)
    (hj : x j c = k + 1) (hoff : ∀ d, d ≠ c → x j d ≤ x i d) : Essential x c k := by
  refine ⟨i, j, hij, ?_⟩
  intro d
  by_cases hd : d = c
  · subst d
    simp [merge, hi, hj]
  · exact merge_column_mono c k (hoff d hd)

variable [Fintype C]

/-- Each essential gap uses one incidence at its lower rank. -/
theorem essential_deficiency (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) (he : Essential x c k) :
    ∃ i, x i c = k ∧ c ∈ deficiencies (x i) Y := by
  obtain ⟨i, j, hij, hi, _, hoff⟩ := essential_projection hout hpair he
  exact ⟨i, hi, deficient_of_projection hout hpair hij hoff⟩

variable [Fintype I]

/-- Distinct essential gaps require distinct rows deficient in the column. -/
theorem card_essential_le (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) (hwidth : WidthAtMost Y w)
    {gaps : Finset ℕ} (he : ∀ k ∈ gaps, Essential x c k) : gaps.card ≤ w := by
  let S := Finset.univ.filter fun i => c ∈ deficiencies (x i) Y
  have hsub : gaps ⊆ S.image (fun i => x i c) := by
    intro k hk
    obtain ⟨i, hi, hc⟩ := essential_deficiency hout hpair (he k hk)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hi⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (coordinate_bound hpair hwidth c))

/-- When all gaps from zero to height `h` are essential, `h` is at most the width. -/
theorem height_le (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) (hwidth : WidthAtMost Y w)
    (he : ∀ k < h, Essential x c k) : h ≤ w := by
  rw [← Finset.card_range h]
  exact card_essential_le hout hpair hwidth fun k hk => he k (Finset.mem_range.mp hk)

omit [DecidableEq C] [Fintype I] in
/-- Lift an antichain of images by choosing one preimage for each of its members. -/
theorem WidthAtMost.image_of_monotone {f : (C → ℕ) → C → ℕ} (hw : WidthAtMost Y w)
    (hf : Monotone f) : WidthAtMost (Y.image f) w := by
  classical
  intro A hsub ha
  have hex (a : A) : ∃ y ∈ Y, f y = a.val := Finset.mem_image.mp (hsub a.property)
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    exact (hg a).2.symm.trans ((congrArg f he).trans (hg b).2)
  have hmem : Finset.univ.image g ⊆ Y := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hg a).1
  have hanti : IsAntichain (· ≤ ·) (↑(Finset.univ.image g) : Set (C → ℕ)) := by
    intro y hy z hz hne hle
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    have hab : a.val ≤ b.val := by simpa only [(hg a).2, (hg b).2] using hf hle
    exact hne (congrArg g (Subtype.ext (ha.eq a.property b.property hab)))
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    using hw _ hmem hanti

omit [Fintype I] in
/-- Merging never increases the width of the image. -/
theorem merge_width (hwidth : WidthAtMost Y w) (c : C) (k : ℕ) :
    WidthAtMost (Y.image (merge c k)) w :=
  hwidth.image_of_monotone fun _ _ h d => merge_column_mono c k (h d)

/-- A nonessential merge leaves the points incomparable. Extra outputs in the
image can collide with these points, so discard just those outputs. -/
theorem merge_feasible (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y)
    (hwidth : WidthAtMost Y w) (he : ¬ Essential x c k) :
    ∃ Z : Finset (C → ℕ), (∀ i, merge c k (x i) ∉ Z) ∧
      (∀ i j, i ≠ j → merge c k (x i) ⊔ merge c k (x j) ∈ Z) ∧ WidthAtMost Z w := by
  classical
  let z := merge c k ∘ x
  let Z := (Y.image (merge c k)).filter fun q => ∀ i, z i ≠ q
  refine ⟨Z, fun i hi => (Finset.mem_filter.mp hi).2 i rfl, ?_, ?_⟩
  · intro i j hij
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hpair i j hij, merge_sup _ _ _ _⟩, ?_⟩
    intro r hr
    have hir : z i ≤ z r := hr.symm ▸ le_sup_left
    have hjr : z j ≤ z r := hr.symm ▸ le_sup_right
    by_cases hri : r = i
    · exact he ⟨r, j, hri.symm ▸ hij, hjr⟩
    · exact he ⟨r, i, hri, hir⟩
  · intro A hA hanti
    exact merge_width hwidth c k A (hA.trans (Finset.filter_subset _ _)) hanti

/-- Minimize total rank among feasible coarsenings of the column orders.
Every gap below an occupied rank must then be essential, including the gap
above zero. Thus every resulting rank is at most the original width budget. -/
theorem exists_reduced (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) (hwidth : WidthAtMost Y w) :
    ∃ (z : I → C → ℕ) (Z : Finset (C → ℕ)), z ≤ x ∧
      (∀ i j c, x i c ≤ x j c → z i c ≤ z j c) ∧
      (∀ i, z i ∉ Z) ∧ (∀ i j, i ≠ j → z i ⊔ z j ∈ Z) ∧ WidthAtMost Z w ∧
      (∀ i c k, k < z i c → Essential z c k) ∧ ∀ i c, z i c ≤ w := by
  classical
  let P (n : ℕ) := ∃ (z : I → C → ℕ) (Z : Finset (C → ℕ)), z ≤ x ∧
    (∀ i j c, x i c ≤ x j c → z i c ≤ z j c) ∧
    (∀ i, z i ∉ Z) ∧ (∀ i j, i ≠ j → z i ⊔ z j ∈ Z) ∧ WidthAtMost Z w ∧
    (∑ i, ∑ c, z i c) = n
  have hex : ∃ n, P n := ⟨_, x, Y, le_rfl, fun _ _ _ h => h, hout, hpair, hwidth, rfl⟩
  obtain ⟨z, Z, hzx, hmono, ho, hp, hw, hsum⟩ := Nat.find_spec hex
  have hess (i : I) (c : C) (k : ℕ) (hi : k < z i c) : Essential z c k := by
    by_contra he
    obtain ⟨Z', ho', hp', hw'⟩ := merge_feasible hp hw he
    let z' := merge c k ∘ z
    have hle : z' ≤ z := fun j => merge_le c k (z j)
    have hmin : Nat.find hex ≤ ∑ j, ∑ d, z' j d :=
      Nat.find_min' hex ⟨z', Z', hle.trans hzx,
        fun a b d hab => merge_column_mono c k (hmono a b d hab), ho', hp', hw', rfl⟩
    rw [← hsum] at hmin
    apply hmin.not_gt
    refine Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun d _ => hle j d)
      ⟨i, Finset.mem_univ _, ?_⟩
    refine Finset.sum_lt_sum (fun d _ => hle i d) ⟨c, Finset.mem_univ _, ?_⟩
    change merge c k (z i) c < z i c
    simp only [merge, hi, and_self, ↓reduceIte]
    omega
  exact ⟨z, Z, hzx, hmono, ho, hp, hw, hess, fun i c => height_le ho hp hw (hess i c)⟩

end Lupum.Order.JoinCapacity

/-- info: 'Lupum.Order.JoinCapacity.merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.merge

/-- info: 'Lupum.Order.JoinCapacity.merge_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.merge_le

/-- info: 'Lupum.Order.JoinCapacity.merge_column_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.merge_column_mono

/-- info: 'Lupum.Order.JoinCapacity.merge_sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.merge_sup

/-- info: 'Lupum.Order.JoinCapacity.Essential' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.Essential

/-- info: 'Lupum.Order.JoinCapacity.essential_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.essential_projection

/-- info: 'Lupum.Order.JoinCapacity.essential_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.essential_of_projection

/-- info: 'Lupum.Order.JoinCapacity.essential_deficiency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.essential_deficiency

/-- info: 'Lupum.Order.JoinCapacity.card_essential_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.card_essential_le

/-- info: 'Lupum.Order.JoinCapacity.height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.height_le

/-- info: 'Lupum.Order.JoinCapacity.WidthAtMost.image_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.WidthAtMost.image_of_monotone

/-- info: 'Lupum.Order.JoinCapacity.merge_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.merge_width

/-- info: 'Lupum.Order.JoinCapacity.merge_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.merge_feasible

/-- info: 'Lupum.Order.JoinCapacity.exists_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.exists_reduced
