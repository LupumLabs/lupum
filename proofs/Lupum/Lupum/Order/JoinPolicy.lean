import Lupum.Order.JoinCapacity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset

/-!
# Realizing a monotone policy with maximum registers

Every subset of facts is admissible. A decoder must include every successful
summary, but may also include some failures. Restricting it to the success
image gives an exact decoder precisely when every maximal failure is separated.
-/

namespace Lupum.Order.JoinCapacity

variable {C α K U I : Type*} [LinearOrder α]

/-- A chain assignment certifies the width only of the outputs it covers. -/
theorem width_of_cover [Fintype K] {Y : Finset (C → α)} (color : (C → α) → K)
    (same : ∀ a ∈ Y, ∀ b ∈ Y, color a = color b → a ≤ b ∨ b ≤ a) :
    WidthAtMost Y (Fintype.card K) := by
  intro A sub anti
  have inj : Function.Injective (fun x : A => color x) := by
    intro x y e
    apply Subtype.ext
    by_contra ne
    rcases same x (sub x.property) y (sub y.property) e with h | h
    · exact anti x.property y.property ne h
    · exact anti y.property x.property (Ne.symm ne) h
  simpa using Fintype.card_le_of_injective _ inj

variable [OrderBot α] (label : U → C → α)

/-- A coordinate maximum needs a single witness. Their union need not
itself be a successful input. -/
theorem small_support [Fintype C] (s : Finset U) :
    ∃ t ⊆ s, t.card ≤ Fintype.card C ∧ t.sup label = s.sup label := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact ⟨∅, Finset.Subset.refl _, Nat.zero_le _, rfl⟩
  choose pick mem eq using fun c : C => s.exists_mem_eq_sup h (fun i => label i c)
  let t := Finset.univ.image pick
  have sub : t ⊆ s := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem c
  refine ⟨t, sub, Finset.card_image_le, le_antisymm (Finset.sup_mono sub) ?_⟩
  intro c
  rw [Finset.sup_apply, eq]
  exact (Finset.le_sup (f := label) (Finset.mem_image_of_mem pick (Finset.mem_univ c))) c

variable {p : Finset U → Prop} {F : Finset U}

/-- Adding a missing fact must change the code of a maximal failure.
Equivalently, no successful set has that code. -/
theorem separation_iff (hp : Monotone p) (hf : Maximal (fun s => ¬ p s) F) :
    (∀ s, p s → s.sup label ≠ F.sup label) ↔
    ∀ u ∉ F, ¬ label u ≤ F.sup label := by
  classical
  constructor
  · intro exclude u absent dominated
    have win : p (insert u F) := by
      by_contra lose
      exact absent (hf.2 lose (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
    exact exclude _ win (by rw [Finset.sup_insert, sup_eq_right.mpr dominated])
  · intro outside s win eq
    obtain ⟨u, hu, miss⟩ := Finset.not_subset.mp (show ¬ s ⊆ F from fun h => hf.1 (hp h win))
    exact outside u miss (eq ▸ (Finset.le_sup (f := label) hu))

variable {Y : Finset (C → α)}

/-- Tightening a decoder that protects every maximal failure gives exact answers. -/
theorem exact_image [Fintype U] (hp : Monotone p)
    (accept : ∀ s, p s → s.sup label ∈ Y)
    (protect : ∀ F, Maximal (fun s => ¬ p s) F → F.sup label ∉ Y) (s : Finset U) :
    (∃ t, p t ∧ t.sup label = s.sup label) ↔ p s := by
  classical
  refine ⟨?_, fun h => ⟨s,h,rfl⟩⟩
  rintro ⟨t, ht, e⟩
  by_contra lose
  let below := {u : Finset U | s ⊆ u ∧ ¬ p u}
  obtain ⟨F, ⟨sub,fail⟩, maxF⟩ := below.toFinite.exists_maximal ⟨s, Finset.Subset.refl _, lose⟩
  have maximal : Maximal (fun u => ¬ p u) F :=
    ⟨fail,fun _ hu h => maxF ⟨sub.trans h,hu⟩ h⟩
  apply protect F maximal
  have hit := accept (t ∪ F) (hp Finset.subset_union_left ht)
  rwa [Finset.sup_union, e, sup_eq_right.mpr (Finset.sup_mono sub)] at hit

/-- Check one-fact extensions instead of guessing a decoder. -/
theorem exact_iff [Fintype U] (hp : Monotone p) :
    (∀ s, (∃ t, p t ∧ t.sup label = s.sup label) ↔ p s) ↔
    ∀ F, Maximal (fun s => ¬ p s) F → ∀ u ∉ F, ¬ label u ≤ F.sup label := by
  classical
  constructor
  · intro exact F hf
    exact (separation_iff label hp hf).mp fun t ht e => hf.1 ((exact F).mp ⟨t,ht,e⟩)
  · intro separate
    let image := (Finset.univ.filter p).image (fun t => t.sup label)
    refine exact_image label (Y := image) hp (fun t ht =>
      Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩, rfl⟩) ?_
    intro F hf hit
    obtain ⟨t, ht, e⟩ := Finset.mem_image.mp hit
    exact (separation_iff label hp hf).mpr (separate F hf) t (Finset.mem_filter.mp ht).2 e

/-- Distinct maximal failures win together, even if the decoder admits
false positives elsewhere. -/
theorem policy_bound [Fintype C] [Fintype I] {w : ℕ} (failures : I → Finset U)
    (distinct : Function.Injective failures)
    (maximal : ∀ i, Maximal (fun s => ¬ p s) (failures i))
    (accept : ∀ s, p s → s.sup label ∈ Y)
    (protect : ∀ i, (failures i).sup label ∉ Y)
    (two : 2 ≤ Fintype.card I) (width : WidthAtMost Y w) :
    2 * Fintype.card I ≤ Fintype.card C * (w + 1) := by
  classical
  apply bound (x := fun i => (failures i).sup label) protect _ two width
  intro i j ne
  rw [← Finset.sup_union]
  apply accept
  by_contra lose
  exact ne (distinct (le_antisymm
    (Finset.subset_union_left.trans ((maximal j).2 lose Finset.subset_union_right))
    (Finset.subset_union_right.trans ((maximal i).2 lose Finset.subset_union_left))))

/-- In an all-facts policy, each protected omission forces its own strict
column maximum, independent of the width budget. -/
theorem omission_bound [Fintype C] [DecidableEq U] (s : Finset U) (selected : Finset U)
    (sub : selected ⊆ s) (win : s.sup label ∈ Y)
    (lose : ∀ i ∈ selected, (s.erase i).sup label ∉ Y) :
    selected.card ≤ Fintype.card C := by
  classical
  have drop (i : selected) : ∃ c, (s.erase i.val).sup label c < label i.val c := by
    by_contra! h
    have eq : s.sup label = (s.erase i.val).sup label := by
      conv => lhs; rw [← Finset.insert_erase (sub i.property), Finset.sup_insert]
      exact sup_eq_right.mpr h
    exact lose _ i.property (eq ▸ win)
  choose key strict using drop
  have leads (i j : selected) (ne : i ≠ j) : label j.val (key i) < label i.val (key i) := by
    have mem := Finset.mem_erase.mpr ⟨show j.val ≠ i.val from fun h => ne (Subtype.ext h.symm),
      sub j.property⟩
    exact lt_of_le_of_lt (Finset.le_sup (f := label) mem (key i)) (strict i)
  have inj : Function.Injective key := by
    intro i j eq
    by_contra ne
    have h := leads i j ne
    rw [eq] at h
    exact (leads j i (Ne.symm ne)).not_ge h.le
  simpa using Fintype.card_le_of_injective key inj

end Lupum.Order.JoinCapacity

/-- info: 'Lupum.Order.JoinCapacity.width_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.width_of_cover

/-- info: 'Lupum.Order.JoinCapacity.small_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.small_support

/-- info: 'Lupum.Order.JoinCapacity.separation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.separation_iff

/-- info: 'Lupum.Order.JoinCapacity.exact_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.exact_image

/-- info: 'Lupum.Order.JoinCapacity.exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.exact_iff

/-- info: 'Lupum.Order.JoinCapacity.policy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.policy_bound

/-- info: 'Lupum.Order.JoinCapacity.omission_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.JoinCapacity.omission_bound
