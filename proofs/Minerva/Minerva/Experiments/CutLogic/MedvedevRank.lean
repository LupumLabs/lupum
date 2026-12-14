import Minerva.Experiments.CutLogic.MedvedevCover
import Mathlib.Order.KrullDimension
import Mathlib.Data.Set.Card

/-!
# The Medvedev cover needs the puncture and the full rank

The question. `MedvedevCover` maps the Medvedev frame on the `|E|` events of a finite
nonempty poset `E` onto `J(E) - {E}`. Could the complete cut be kept, or fewer events used?
Neither: a p-morphism never lengthens the strict chains above a world, the strict chains above
a nonempty set of events in a Medvedev frame have at most one step fewer than the set has
elements, and the empty cut starts a chain through every cut size.

What the module owns:

* `coheight_apply_le_of_upLift`: for a monotone map with the back condition, Mathlib's
  `Order.coheight` of an image is at most that of the source world;
* `coheight_medvedev_le`: a nonempty set of `k` events has coheight at most `k - 1` in its
  Medvedev frame;
* `card_sub_ncard_le_coheight` and `card_sub_one_sub_ncard_le_coheight`: in `J(E)` and in
  `J(E) - {E}`, for a finite poset `E`, a cut with `s` events has coheight at least `|E| - s`,
  respectively `|E| - 1 - s`, by adding a minimal missing event (`exists_insert_isLowerSet`);
* `not_isImage_medvedev_lowerSet`: for a finite nonempty poset `E`, no p-morphism maps the
  Medvedev frame on `E` onto `J(E)`: the cover fails without the puncture;
* `not_isImage_medvedev_punctured_of_card_lt`: for finite types `ι` with fewer elements than
  `E`, no p-morphism maps `Medvedev ι` onto `J(E) - {E}`: the rank `|E|` is least possible.

Reused, not owned: `Order.coheight`, `Order.coheight_le_coe_iff` and
`Order.coheight_add_one_le` from Mathlib.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.ResidualReindexing Order

universe u v

/-- A p-morphism never raises the coheight of a world. -/
theorem coheight_apply_le_of_upLift {W : Type u} {V : Type v} [Preorder W] [Preorder V]
    (f : W →o V) (lifts : UpLift f) (x : W) : coheight (f x) ≤ coheight x := by
  refine ENat.forall_natCast_le_iff_le.mp fun n => ?_
  induction n generalizing x with
  | zero => exact fun _ => zero_le
  | succ n ih =>
    intro above
    obtain ⟨y, lt, high⟩ : ∃ y > f x, (n : ℕ∞) ≤ coheight y := by
      by_contra none
      push Not at none
      have bounded : coheight (f x) ≤ n := coheight_le_coe_iff.mpr none
      have : ((n + 1 : ℕ) : ℕ∞) ≤ n := above.trans bounded
      exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)
    obtain ⟨x', xx', rfl⟩ := lifts lt.le
    have strict : x < x' := lt_of_le_not_ge xx' fun back => lt.not_ge (f.monotone back)
    calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ coheight x' + 1 := by gcongr; exact ih x' high
      _ ≤ coheight x := coheight_add_one_le strict

/-- A nonempty set of `k` events has coheight at most `k - 1` in its Medvedev frame. -/
theorem coheight_medvedev_le {ι : Type u} (R : Medvedev ι) :
    coheight R ≤ ((OrderDual.ofDual R).1.card - 1 : ℕ) := by
  suffices ∀ n : ℕ, ∀ R : Medvedev ι, (OrderDual.ofDual R).1.card ≤ n →
      coheight R ≤ (n - 1 : ℕ) from this _ R le_rfl
  intro n
  induction n with
  | zero =>
    intro R small
    exact absurd (Finset.card_pos.mpr (OrderDual.ofDual R).2) (by omega)
  | succ n ih =>
    intro R small
    refine coheight_le_coe_iff.mpr fun S above => ?_
    have strict : (OrderDual.ofDual S).1 ⊂ (OrderDual.ofDual R).1 := above
    have card := Finset.card_lt_card strict
    have positive := Finset.card_pos.mpr (OrderDual.ofDual S).2
    calc coheight S ≤ (n - 1 : ℕ) := ih S (by omega)
      _ < (n + 1 - 1 : ℕ) := by exact_mod_cast (show n - 1 < n + 1 - 1 by omega)

section Cuts

variable {E : Type u} [PartialOrder E] [Fintype E]

/-- A proper cut extends by one event to a cut: add a minimal missing event. -/
theorem exists_insert_isLowerSet {X : LowerSet E} (proper : X ≠ ⊤) :
    ∃ y, y ∉ X ∧ IsLowerSet (insert y (X : Set E)) := by
  obtain ⟨y, minimal⟩ := (Set.toFinite (X : Set E)ᶜ).exists_minimal
    (by obtain ⟨e, out⟩ := exists_not_mem_of_ne_top proper; exact ⟨e, out⟩)
  refine ⟨y, minimal.1, ?_⟩
  rintro a b below (rfl | inX)
  · by_cases inX : b ∈ X
    · exact Or.inr inX
    · exact Or.inl (le_antisymm below (minimal.2 inX below))
  · exact Or.inr (X.lower below inX)

/-- The cut `X` with one more event. -/
def insertCut (X : LowerSet E) {y : E} (lower : IsLowerSet (insert y (X : Set E))) :
    LowerSet E :=
  ⟨insert y (X : Set E), lower⟩

omit [Fintype E] in
theorem lt_insertCut {X : LowerSet E} {y : E} (out : y ∉ X)
    (lower : IsLowerSet (insert y (X : Set E))) : X < insertCut X lower :=
  lt_of_le_of_ne (fun _ member => Or.inr member) fun equal =>
    out (equal ▸ (Or.inl rfl : y ∈ insert y (X : Set E)))

theorem ncard_insertCut {X : LowerSet E} {y : E} (out : y ∉ X)
    (lower : IsLowerSet (insert y (X : Set E))) :
    ((insertCut X lower : LowerSet E) : Set E).ncard = (X : Set E).ncard + 1 :=
  Set.ncard_insert_of_notMem out

theorem ncard_lt_card_of_ne_top {X : LowerSet E} (proper : X ≠ ⊤) :
    (X : Set E).ncard < Fintype.card E := by
  obtain ⟨e, out⟩ := exists_not_mem_of_ne_top proper
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun equal => out ?_)
  rw [← SetLike.mem_coe, equal]
  exact Set.mem_univ e

/-- In `J(E)`, a cut with `s` events has coheight at least `|E| - s`. -/
theorem card_sub_ncard_le_coheight (X : LowerSet E) :
    ((Fintype.card E - (X : Set E).ncard : ℕ) : ℕ∞) ≤ coheight X := by
  suffices ∀ k : ℕ, ∀ X : LowerSet E, Fintype.card E - (X : Set E).ncard = k →
      (k : ℕ∞) ≤ coheight X from this _ X rfl
  intro k
  induction k with
  | zero => exact fun _ _ => zero_le
  | succ k ih =>
    intro X gap
    have proper : X ≠ ⊤ := by
      rintro rfl
      simp [Set.ncard_univ, Nat.card_eq_fintype_card] at gap
    obtain ⟨y, out, lower⟩ := exists_insert_isLowerSet proper
    have next := ih (insertCut X lower) (by rw [ncard_insertCut out lower]; omega)
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ coheight (insertCut X lower) + 1 := by gcongr
      _ ≤ coheight X := coheight_add_one_le (lt_insertCut out lower)

/-- In `J(E) - {E}`, a cut with `s` events has coheight at least `|E| - 1 - s`. -/
theorem card_sub_one_sub_ncard_le_coheight (X : Punctured (LowerSet E)) :
    ((Fintype.card E - 1 - (X.1 : Set E).ncard : ℕ) : ℕ∞) ≤ coheight X := by
  suffices ∀ k : ℕ, ∀ X : Punctured (LowerSet E), Fintype.card E - 1 - (X.1 : Set E).ncard = k →
      (k : ℕ∞) ≤ coheight X from this _ X rfl
  intro k
  induction k with
  | zero => exact fun _ _ => zero_le
  | succ k ih =>
    intro X gap
    obtain ⟨y, out, lower⟩ := exists_insert_isLowerSet X.2
    have size := ncard_insertCut out lower
    have proper : insertCut X.1 lower ≠ ⊤ := fun equal => by
      have whole := congrArg (fun Z : LowerSet E => (Z : Set E).ncard) equal
      simp only [LowerSet.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card] at whole
      omega
    have next := ih ⟨insertCut X.1 lower, proper⟩ (by
      change Fintype.card E - 1 - ((insertCut X.1 lower : LowerSet E) : Set E).ncard = k
      omega)
    calc ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ coheight (⟨insertCut X.1 lower, proper⟩ : Punctured (LowerSet E)) + 1 := by gcongr
      _ ≤ coheight X := coheight_add_one_le (show X.1 < insertCut X.1 lower from
          lt_insertCut out lower)

/-- Without the puncture there is no cover: no p-morphism maps the Medvedev frame on a finite
nonempty poset `E` onto `J(E)`. -/
theorem not_isImage_medvedev_lowerSet [Nonempty E] : ¬IsImage (Medvedev E) (LowerSet E) := by
  rintro ⟨f, lifts, onto⟩
  obtain ⟨R, bottom⟩ := onto ⊥
  have low : ((Fintype.card E : ℕ) : ℕ∞) ≤ coheight (⊥ : LowerSet E) := by
    simpa using card_sub_ncard_le_coheight (⊥ : LowerSet E)
  rw [← bottom] at low
  have high := (coheight_apply_le_of_upLift f lifts R).trans (coheight_medvedev_le R)
  have small := Finset.card_le_univ (OrderDual.ofDual R).1
  have positive := Fintype.card_pos (α := E)
  have := Nat.cast_le.mp (low.trans high)
  omega

/-- The rank `|E|` is least possible: no p-morphism maps the Medvedev frame on fewer events
onto `J(E) - {E}`. -/
theorem not_isImage_medvedev_punctured_of_card_lt {ι : Type v} [Fintype ι]
    (fewer : Fintype.card ι < Fintype.card E) :
    ¬IsImage (Medvedev ι) (Punctured (LowerSet E)) := by
  rintro ⟨f, lifts, onto⟩
  haveI : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  let root : Punctured (LowerSet E) := ⟨⊥, lowerSet_bot_ne_top (E := E)⟩
  obtain ⟨R, bottom⟩ := onto root
  have low : ((Fintype.card E - 1 : ℕ) : ℕ∞) ≤ coheight root := by
    simpa [root] using card_sub_one_sub_ncard_le_coheight root
  rw [← bottom] at low
  have high := (coheight_apply_le_of_upLift f lifts R).trans (coheight_medvedev_le R)
  have small := Finset.card_le_univ (OrderDual.ofDual R).1
  have positive := Finset.card_pos.mpr (OrderDual.ofDual R).2
  have := Nat.cast_le.mp (low.trans high)
  omega

end Cuts

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.coheight_apply_le_of_upLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.coheight_apply_le_of_upLift

/-- info: 'Minerva.Experiments.CutLogic.coheight_medvedev_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.coheight_medvedev_le

/-- info: 'Minerva.Experiments.CutLogic.exists_insert_isLowerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_insert_isLowerSet

/-- info: 'Minerva.Experiments.CutLogic.lt_insertCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.lt_insertCut

/-- info: 'Minerva.Experiments.CutLogic.ncard_insertCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.ncard_insertCut

/-- info: 'Minerva.Experiments.CutLogic.ncard_lt_card_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.ncard_lt_card_of_ne_top

/-- info: 'Minerva.Experiments.CutLogic.card_sub_ncard_le_coheight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.card_sub_ncard_le_coheight

/-- info: 'Minerva.Experiments.CutLogic.card_sub_one_sub_ncard_le_coheight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.card_sub_one_sub_ncard_le_coheight

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_medvedev_lowerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_medvedev_lowerSet

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_medvedev_punctured_of_card_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_medvedev_punctured_of_card_lt
