import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Finite

/-!
# Width and pair joins in a product of chains

For a family of points outside a finite set `Y`, suppose each join of two different
indices belongs to `Y`. Count the coordinates where some minimal certificate above
a point increases its value. Each coordinate occurs at most `w` times when `Y`
has width at most `w`. A point with only one such coordinate is the strict minimum
in that column. Together these give the bound, Lemmas T3 and T4, without
any assumption that coordinate values are distinct.
-/

namespace Lupum.Order.JoinCapacity

variable {C α I : Type*} [LinearOrder α]

/-- Every antichain of distinct certified outputs has size at most `w`. -/
def WidthAtMost (Y : Finset (C → α)) (w : ℕ) : Prop :=
  ∀ A : Finset (C → α), A ⊆ Y → IsAntichain (· ≤ ·) (A : Set (C → α)) → A.card ≤ w

variable [Fintype C]

/-- All coordinates increasing at some minimal member of `Y` above `p`. -/
noncomputable def deficiencies (p : C → α) (Y : Finset (C → α)) : Finset C := by
  classical
  exact Finset.univ.filter fun c => ∃ y, Minimal (fun z => z ∈ Y ∧ p ≤ z) y ∧ p c < y c

variable {p q : C → α} {Y : Finset (C → α)} {c : C}

theorem mem_deficiencies :
    c ∈ deficiencies p Y ↔ ∃ y, Minimal (fun z => z ∈ Y ∧ p ≤ z) y ∧ p c < y c := by
  classical
  simp only [deficiencies, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Descend from any certificate `q` above `p` to a minimal one. A coordinate
increasing there also increases at `q`. -/
theorem exists_deficiency (hout : p ∉ Y) (hq : q ∈ Y) (hpq : p ≤ q) :
    ∃ c ∈ deficiencies p Y, p c < q c := by
  let S := {z | z ∈ Y ∧ p ≤ z ∧ z ≤ q}
  have hfin : S.Finite := Y.finite_toSet.subset fun _ hz => hz.1
  obtain ⟨y, ⟨hy, hpy, hyq⟩, hmin⟩ := hfin.exists_minimal ⟨q, hq, hpq, le_rfl⟩
  have hne : p ≠ y := fun he => hout (he.symm ▸ hy)
  obtain ⟨c, hc⟩ := (Pi.lt_def.mp (lt_of_le_of_ne hpy hne)).2
  refine ⟨c, mem_deficiencies.mpr ⟨y, ⟨⟨hy, hpy⟩, ?_⟩, hc⟩, hc.trans_le (hyq c)⟩
  exact fun z hz hzy => hmin ⟨hz.1, hz.2, hzy.trans hyq⟩ hzy

variable {x : I → C → α} {w : ℕ}

/-- T4. The sole deficient coordinate must increase on taking the join with
any other point, so the first point is the strict column minimum. -/
theorem singleton_strict_min (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y)
    {i j : I} (hs : deficiencies (x i) Y = {c}) (hne : i ≠ j) :
    x i c < x j c := by
  obtain ⟨k, hk, hlt⟩ := exists_deficiency (hout i) (hpair i j hne) le_sup_left
  rw [hs, Finset.mem_singleton] at hk
  subst k
  exact (lt_max_iff.mp hlt).resolve_left (lt_irrefl _)

/-- If another point lies below this projection, its pair join forces
a deficiency in the omitted column. Thus rows omitting that deficiency
form an antichain even after projection. -/
theorem deficient_of_projection (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) {i j : I} (hne : i ≠ j)
    (hoff : ∀ d, d ≠ c → x j d ≤ x i d) : c ∈ deficiencies (x i) Y := by
  obtain ⟨d, hd, hlt⟩ := exists_deficiency (hout i) (hpair i j hne) le_sup_left
  have eq : d = c := by
    by_contra ne
    exact hlt.not_ge (max_le le_rfl (hoff d ne))
  exact eq ▸ hd

variable [Fintype I]

/-- Number of points with a single deficient coordinate. -/
noncomputable def singletonCount (x : I → C → α) (Y : Finset (C → α)) : ℕ :=
  (Finset.univ.filter fun i => (deficiencies (x i) Y).card = 1).card

private theorem singleton_map (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) :
    let S := Finset.univ.filter fun i => (deficiencies (x i) Y).card = 1
    ∃ f : S → C, Function.Injective f ∧ ∀ i : S, deficiencies (x i) Y = {f i} := by
  classical
  let S := Finset.univ.filter fun i => (deficiencies (x i) Y).card = 1
  have hex (i : S) : ∃ c, deficiencies (x i) Y = {c} :=
    Finset.card_eq_one.mp (Finset.mem_filter.mp i.property).2
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    have hlt := singleton_strict_min hout hpair (hf i) hne
    rw [he] at hlt
    exact (singleton_strict_min hout hpair (hf j) (Ne.symm hne)).not_ge hlt.le
  exact ⟨f,hinj,hf⟩

theorem singletonCount_le (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) :
    singletonCount x Y ≤ Fintype.card C := by
  obtain ⟨f, hinj, _⟩ := singleton_map hout hpair
  unfold singletonCount
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

variable [DecidableEq C]

/-- T3. Choosing one minimal certificate for each point deficient in column `c`
gives an antichain with no repeated outputs. -/
theorem coordinate_bound (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y)
    (hwidth : WidthAtMost Y w) (c : C) :
    (Finset.univ.filter fun i => c ∈ deficiencies (x i) Y).card ≤ w := by
  classical
  let S := Finset.univ.filter fun i => c ∈ deficiencies (x i) Y
  have hex (i : S) : ∃ y, Minimal (fun z => z ∈ Y ∧ x i ≤ z) y ∧ x i c < y c :=
    mem_deficiencies.mp (Finset.mem_filter.mp i.property).2
  choose f hf using hex
  have reflect (i j : S) (hle : f i ≤ f j) : i = j := by
    apply Subtype.ext
    by_contra hne
    have hsup : x i ⊔ x j ≤ f j := sup_le ((hf i).1.1.2.trans hle) (hf j).1.1.2
    have hback := (hf j).1.2 ⟨hpair i j hne, le_sup_right⟩ hsup
    exact (max_lt ((hf i).2.trans_le (hle c)) (hf j).2).not_ge (hback c)
  have hinj : Function.Injective f := fun i j he => reflect i j he.le
  have hsub : Finset.univ.image f ⊆ Y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact (hf i).1.1.1
  have hanti : IsAntichain (· ≤ ·) (↑(Finset.univ.image f) : Set (C → α)) := by
    intro y hy z hz hne hle
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hne (congrArg f (reflect i j hle))
  simpa only [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    using hwidth _ hsub hanti

private theorem double_count (x : I → C → α) (Y : Finset (C → α)) :
    ∑ i, (deficiencies (x i) Y).card =
      ∑ c : C, (Finset.univ.filter fun i => c ∈ deficiencies (x i) Y).card := by
  calc
    _ = ∑ i, ∑ c : C, if c ∈ deficiencies (x i) Y then 1 else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.card_eq_sum_ite (Finset.subset_univ _)
    _ = ∑ c : C, ∑ i, if c ∈ deficiencies (x i) Y then 1 else 0 := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_boole, Nat.cast_id]

/-- Double counting the incidence relation bounds the sum of all deficiencies. -/
theorem incidence_bound (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y)
    (hwidth : WidthAtMost Y w) :
    ∑ i, (deficiencies (x i) Y).card ≤ Fintype.card C * w := by
  rw [double_count]
  calc
    _ ≤ ∑ _ : C, w := Finset.sum_le_sum fun c _ => coordinate_bound hpair hwidth c
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

omit [DecidableEq C] in
private theorem row_bound (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y) (htwo : 2 ≤ Fintype.card I) (i : I) :
    2 ≤ (deficiencies (x i) Y).card + if (deficiencies (x i) Y).card = 1 then 1 else 0 := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp htwo
  obtain ⟨j, hne⟩ := exists_ne i
  obtain ⟨c, hc, _⟩ := exists_deficiency (hout i) (hpair i j hne.symm) le_sup_left
  have hpos := Finset.card_pos.mpr (show (deficiencies (x i) Y).Nonempty from ⟨c, hc⟩)
  split <;> omega

/-- Each point contributes at least two incidences except for the singletons.
Keeping their actual count gives the representation-dependent bound. -/
theorem refined_bound (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y)
    (htwo : 2 ≤ Fintype.card I) (hwidth : WidthAtMost Y w) :
    2 * Fintype.card I ≤ Fintype.card C * w + singletonCount x Y := by
  calc
    _ = ∑ _ : I, 2 := by rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i, ((deficiencies (x i) Y).card +
        if (deficiencies (x i) Y).card = 1 then 1 else 0) := by
      exact Finset.sum_le_sum fun i _ => row_bound hout hpair htwo i
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      exact Nat.add_le_add_right (incidence_bound hpair hwidth) _

/-- Universal incidence bound for a family of at least two excluded points
whose pair joins all lie in a set of width at most `w`. -/
theorem bound (hout : ∀ i, x i ∉ Y)
    (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y)
    (htwo : 2 ≤ Fintype.card I) (hwidth : WidthAtMost Y w) :
    2 * Fintype.card I ≤ Fintype.card C * (w + 1) := by
  rw [Nat.mul_succ]
  exact (refined_bound hout hpair htwo hwidth).trans
    (Nat.add_le_add_left (singletonCount_le hout hpair) _)

/-- Equality forces a strict minimum of each singleton type, saturated
columns and no row with more than two deficiencies. -/
theorem saturated (hout : ∀ i, x i ∉ Y) (hpair : ∀ i j, i ≠ j → x i ⊔ x j ∈ Y)
    (htwo : 2 ≤ Fintype.card I) (hw : WidthAtMost Y w)
    (tight : 2 * Fintype.card I = Fintype.card C * (w + 1)) :
    (∀ c, ∃ i, deficiencies (x i) Y = {c}) ∧
    (∀ c, (Finset.univ.filter fun i => c ∈ deficiencies (x i) Y).card = w) ∧
    (∀ i, (deficiencies (x i) Y).card = 1 ∨ (deficiencies (x i) Y).card = 2) := by
  rw [Nat.mul_succ] at tight
  have single : singletonCount x Y = Fintype.card C := by
    have := refined_bound hout hpair htwo hw
    have := singletonCount_le hout hpair
    omega
  have rows := fun i (_ : i ∈ Finset.univ) => row_bound hout hpair htwo i
  have total := Finset.sum_le_sum rows
  rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    Finset.card_univ, Nat.nsmul_eq_mul, mul_comm] at total
  have full : ∑ i, (deficiencies (x i) Y).card = Fintype.card C * w := by
    have := incidence_bound hpair hw
    unfold singletonCount at single
    omega
  refine ⟨?_,?_,?_⟩
  · obtain ⟨f, inj, spec⟩ := singleton_map hout hpair
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,by simpa only [Fintype.card_coe, singletonCount] using single⟩
    intro c
    obtain ⟨i,rfl⟩ := bij.2 c
    exact ⟨i,spec i⟩
  · intro c
    apply (Finset.sum_eq_sum_iff_of_le (fun d _ => coordinate_bound hpair hw d)).mp _ c
      (Finset.mem_univ _)
    rw [← double_count, full, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
  · have eq := (Finset.sum_eq_sum_iff_of_le rows).mp (by
      rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
        Finset.card_univ, Nat.nsmul_eq_mul, mul_comm, full]
      unfold singletonCount at single
      omega)
    intro i
    specialize eq i (Finset.mem_univ _)
    split at eq <;> omega

end Lupum.Order.JoinCapacity

/-- info: 'Lupum.Order.JoinCapacity.WidthAtMost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.WidthAtMost

/-- info: 'Lupum.Order.JoinCapacity.deficiencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.deficiencies

/-- info: 'Lupum.Order.JoinCapacity.mem_deficiencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.mem_deficiencies

/-- info: 'Lupum.Order.JoinCapacity.exists_deficiency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.exists_deficiency

/-- info: 'Lupum.Order.JoinCapacity.singleton_strict_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.singleton_strict_min

/-- info: 'Lupum.Order.JoinCapacity.deficient_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.deficient_of_projection

/-- info: 'Lupum.Order.JoinCapacity.singletonCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.singletonCount

/-- info: 'Lupum.Order.JoinCapacity.singletonCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.singletonCount_le

/-- info: 'Lupum.Order.JoinCapacity.coordinate_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.coordinate_bound

/-- info: 'Lupum.Order.JoinCapacity.incidence_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.incidence_bound

/-- info: 'Lupum.Order.JoinCapacity.refined_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.refined_bound

/-- info: 'Lupum.Order.JoinCapacity.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.bound

/-- info: 'Lupum.Order.JoinCapacity.saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.saturated
