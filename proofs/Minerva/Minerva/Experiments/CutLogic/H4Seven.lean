import Minerva.Experiments.CutLogic.BinaryLayerWitness
import Minerva.Experiments.CutLogic.EnabledCapacityExamples

/-! Saturation at the seven-event frontier of H₄. Theorems here quantify over all
finite antimatroid families, with the full event count at a maximal root representative. -/

namespace Minerva.Experiments.CutLogic.H4Seven

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing
open BinaryLayerWitness (Target world)

variable {α : Type*} [DecidableEq α] {A : Family α}
variable {V : Type*} [PartialOrder V]

def first (i : Bool) : Target := world (if i then 2 else 1)
def second (i : Bool) : Target := world (if i then 4 else 3)
private def third (i : Bool) : Target := world (if i then 6 else 5)
private def peak (i : Bool) : Target := world (if i then 8 else 7)

theorem root_cover (i : Bool) : world 0 ⋖ first i :=
  ⟨by revert i; decide, fun v low high => by revert i v low high; decide⟩

theorem first_cover (i j : Bool) : first i ⋖ second j :=
  ⟨by revert i j; decide, fun v low high => by revert i j v low high; decide⟩

def second_bowtie (i : Bool) : BowtieAt (second i) where
  middle := third
  peak := peak
  middle_inj := by intro a b; revert a b; decide
  peak_inj := by intro a b; revert a b; decide
  cover j := ⟨by revert i j; decide, fun v low high => by revert i j v low high; decide⟩
  below := by decide
  maximal := by intro j v; revert j v; decide
  exhaustive := by revert i; decide

private theorem cover_eq_of_le {q a b : V} (ha : q ⋖ a) (hb : q ⋖ b) (ab : a ≤ b) :
    a = b :=
  (hb.eq_or_eq ha.le ab).resolve_left ha.ne.symm

private theorem proper_of_subset_world {s : Finset α} {Y : FeasiblePunctured A} (sub : s ⊆ Y.1) :
    s ≠ carrier A := fun eq => Y.2.2 (Finset.Subset.antisymm (feasible_le_carrier ⟨_, Y.2.1⟩)
      (calc carrier A = s := eq.symm
            _ ⊆ Y.1 := sub))

/-- An enabled base event appearing inside a lift of a target cover forces the
whole cover label at any other extension containing that event. -/
private theorem cover_le_of_shared_event {f : FeasiblePunctured A →o V}
    {X Y P : FeasiblePunctured A} (last : MaximalFiber f X)
    (XY : X ≤ Y) (XP : X ≤ P) (cy : f X ⋖ f Y) {e : α} (he : e ∈ enabled A X.1)
    (ey : e ∈ Y.1) (ep : e ∈ P.1) : f Y ≤ f P := by
  let U : FeasiblePunctured A := ⟨_, (mem_enabled.mp he).2,
    proper_of_subset_world (Y := Y) (Finset.insert_subset ey XY)⟩
  have gt := last.lt_map (show X < U from Finset.ssubset_insert (mem_enabled.mp he).1)
  have label := (cy.eq_or_eq gt.le (f.monotone (show U ≤ Y from
    Finset.insert_subset ey XY))).resolve_left gt.ne'
  exact label ▸ f.monotone (show U ≤ P from Finset.insert_subset ep XP)

/-- A cross-pair under a unit lifting a grandchild has that grandchild's
image whenever its two root events occur in opposite child fibres. -/
private theorem cross_pair_label {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    {X Y Z L : FeasiblePunctured A} (last : MaximalFiber f X) (XY : X ≤ Y) (XZ : X ≤ Z)
    (cy : f X ⋖ f Y) (cz : f X ⋖ f Z) (diff : f Y ≠ f Z) {a b : α}
    (aS : a ∈ enabled A X.1) (bS : b ∈ enabled A X.1) (az : a ∈ Z.1) (by' : b ∈ Y.1)
    (valL : L.1 = insert a Y.1) (grand : f Y ⋖ f L) :
    ∃ P : FeasiblePunctured A, P.1 = X.1 ∪ {a, b} ∧ f P = f L := by
  have subL : X.1 ∪ {a, b} ⊆ L.1 := by
    rw [valL]
    exact Finset.union_subset ((show X.1 ⊆ Y.1 from XY).trans (Finset.subset_insert a _))
      (Finset.insert_subset (Finset.mem_insert_self _ _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem by')))
  let P : FeasiblePunctured A := ⟨_, union_mem_of_subset_enabled anti X.2.1
    (Finset.insert_subset aS (Finset.singleton_subset_iff.mpr bS)),
    proper_of_subset_world (Y := L) subL⟩
  have XP : X ≤ P := Finset.subset_union_left
  have yP := cover_le_of_shared_event last XY XP cy bS by' (Finset.mem_union_right _ (by simp))
  have zP := cover_le_of_shared_event last XZ XP cz aS az (Finset.mem_union_right _ (by simp))
  have neqY : f P ≠ f Y := fun eq => diff (cover_eq_of_le cz cy (eq ▸ zP)).symm
  exact ⟨P, rfl, (grand.eq_or_eq yP (f.monotone (show P ≤ L from subL))).resolve_left neqY⟩

/-- Two incompatible off-diagonal pairs force the same indexed event on both sides. -/
theorem common_lift_of_one_defect (S T R : Finset α) (defect : S.card + 1 = T.card + R.card) (sub : S ⊆ T ∪ R)
    (a b : Bool ↪ α) (ha : ∀ i, a i ∈ T) (hb : ∀ i, b i ∈ R)
    (clash : ∀ i, a i ∈ S → b (!i) ∈ S → a i ∉ R → b (!i) ∉ T → False) :
    ∃ k, a k = b k ∧ T ∩ R = {a k} ∧ S = T ∪ R := by
  classical
  have count := Finset.card_union_add_card_inter T R
  have upper := Finset.card_le_card sub
  by_cases dis : Disjoint T R
  · have full := Finset.card_union_of_disjoint dis
    have gap : ((T ∪ R) \ S).card = 1 := by rw [Finset.card_sdiff_of_subset sub]; omega
    obtain ⟨z, only⟩ := Finset.card_eq_one.mp gap
    have culprit (i : Bool) : a i = z ∨ b (!i) = z := by
      by_contra! neither
      have inS {e : α} (h : e ∈ T ∪ R) (ne : e ≠ z) : e ∈ S := by
        by_contra absent
        have inside : e ∈ (T ∪ R) \ S := Finset.mem_sdiff.mpr ⟨h, absent⟩
        rw [only] at inside
        exact ne (Finset.mem_singleton.mp inside)
      exact clash i (inS (Finset.mem_union_left _ (ha i)) neither.1)
        (inS (Finset.mem_union_right _ (hb (!i))) neither.2)
        (Finset.disjoint_left.mp dis (ha i)) (Finset.disjoint_right.mp dis (hb (!i)))
    have x := culprit false
    have y := culprit true
    simp only [Bool.not_false, Bool.not_true] at x y
    have ab (i j : Bool) : a i ≠ b j := fun eq =>
      Finset.disjoint_left.mp dis (ha i) (eq ▸ hb j)
    grind [a.injective.ne Bool.false_ne_true, b.injective.ne Bool.false_ne_true,
      ab false false, ab true true]
  · have pos : 0 < (T ∩ R).card := Finset.card_pos.mpr
      (Finset.not_disjoint_iff_nonempty_inter.mp dis)
    obtain ⟨z, inter⟩ := Finset.card_eq_one.mp (show (T ∩ R).card = 1 by omega)
    have eqS := Finset.eq_of_subset_of_card_le sub (by omega)
    have culprit (i : Bool) : a i = z ∨ b (!i) = z := by
      by_contra! neither
      have unique {e : α} (et : e ∈ T) (er : e ∈ R) : e = z :=
        Finset.mem_singleton.mp (inter ▸ (Finset.mem_inter.mpr ⟨et, er⟩ : e ∈ T ∩ R))
      exact clash i (eqS ▸ Finset.mem_union_left _ (ha i))
        (eqS ▸ Finset.mem_union_right _ (hb (!i)))
        (fun ar => neither.1 (unique (ha i) ar))
        (fun bt => neither.2 (unique bt (hb (!i))))
    have x := culprit false
    have y := culprit true
    simp only [Bool.not_false, Bool.not_true] at x y
    rcases x with xa | xb <;> rcases y with ya | yb
    · exact False.elim (a.injective.ne Bool.false_ne_true (xa.trans ya.symm))
    · exact ⟨false, xa.trans yb.symm, xa ▸ inter, eqS⟩
    · exact ⟨true, ya.trans xb.symm, ya ▸ inter, eqS⟩
    · exact False.elim (b.injective.ne Bool.false_ne_true (yb.trans xb.symm))

/-- The elementary one-defect dichotomy, before comparing actual lifts. -/
theorem one_defect_alternatives (S T R : Finset α) (sub : S ⊆ T ∪ R)
    (defect : S.card + 1 = T.card + R.card) :
    (T ∩ R).card ≤ 1 ∧
    ((∃ h, T ∩ R = {h} ∧ S = T ∪ R) ∨
     (Disjoint T R ∧ ∃ g, (T ∪ R) \ S = {g})) := by
  have count := Finset.card_union_add_card_inter T R
  have le := Finset.card_le_card sub
  refine ⟨by omega, ?_⟩
  by_cases dis : Disjoint T R
  · have union := Finset.card_union_of_disjoint dis
    exact Or.inr ⟨dis, Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset sub]; omega)⟩
  · have pos := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp dis)
    obtain ⟨h, eq⟩ := Finset.card_eq_one.mp (show (T ∩ R).card = 1 by omega)
    exact Or.inl ⟨h, eq, Finset.eq_of_subset_of_card_le sub (by omega)⟩

/-- Any maximal lifts of the two first-layer worlds must both attain their
four-event upper bounds if a maximal root representative enables seven. -/
theorem saturated_children {f : FeasiblePunctured A →o Target}
    (anti : Antimatroid A) (lifts : UpLift f) {X Y Z : FeasiblePunctured A}
    (last : MaximalFiber f X) (root : f X = world 0) (seven : (enabled A X.1).card = 7)
    (XY : X ≤ Y) (XZ : X ≤ Z) (lastY : MaximalFiber f Y) (lastZ : MaximalFiber f Z)
    (fy : f Y = first false) (fz : f Z = first true) :
    (enabled A Y.1).card = 4 ∧ (enabled A Z.1).card = 4 ∧
    enabled A X.1 ⊆ enabled A Y.1 ∪ enabled A Z.1 := by
  have bound {W : FeasiblePunctured A} (w : MaximalFiber f W) (i : Bool) (hit : f W = first i) :
      (enabled A W.1).card ≤ 4 :=
    enabled_card_le_four_of_aligned_bowties anti lifts w (hit ▸ first_cover i false)
      (hit ▸ first_cover i true) (by decide) (second_bowtie false) (second_bowtie true) (fun _ => rfl)
  have cy : f X ⋖ f Y := root ▸ fy ▸ root_cover false
  have cz : f X ⋖ f Z := root ▸ fz ▸ root_cover true
  have diff : f Y ≠ f Z := by rw [fy, fz]; decide
  have strict := enabled_card_lt_add_of_distinct_grandchildren anti lifts last lastY lastZ
    XY XZ cy cz diff (fy ▸ first_cover false false) (fz ▸ first_cover true true)
    (show second false ≠ second true by decide)
  have by' := bound lastY false fy
  have bz := bound lastZ true fz
  exact ⟨by omega, by omega, enabled_subset_of_two_covers anti last XY XZ cy cz diff⟩

/-- A proper extension by a fresh event reaching a specified target world. -/
def UnitHit (f : FeasiblePunctured A →o V) (Y : FeasiblePunctured A) (e : α) (q : V) : Prop :=
  e ∉ Y.1 ∧ ∃ U : FeasiblePunctured A, U.1 = insert e Y.1 ∧ f U = q

theorem UnitHit.enabled {f : FeasiblePunctured A →o V} {Y : FeasiblePunctured A}
    {e : α} {q : V} (hit : UnitHit f Y e q) : e ∈ enabled A Y.1 := by
  obtain ⟨fresh, U, added, _⟩ := hit
  exact mem_enabled.mpr ⟨fresh, added ▸ U.2.1⟩

theorem no_unitHit_of_present {f : FeasiblePunctured A →o V} {Y : FeasiblePunctured A}
    {e : α} {q : V} (present : e ∈ Y.1) : ¬ UnitHit f Y e q := fun hit => hit.1 present

/-- At seven, the spare alternative is impossible. The shared event uniquely
lifts the same second-layer world from each child, among every actual unit lift. -/
theorem forced_common_unit {f : FeasiblePunctured A →o Target}
    (anti : Antimatroid A) (lifts : UpLift f) {X Y Z : FeasiblePunctured A}
    (last : MaximalFiber f X) (root : f X = world 0) (seven : (enabled A X.1).card = 7)
    (XY : X ≤ Y) (XZ : X ≤ Z) (lastY : MaximalFiber f Y) (lastZ : MaximalFiber f Z)
    (fy : f Y = first false) (fz : f Z = first true) :
    ∃ h k, enabled A X.1 = enabled A Y.1 ∪ enabled A Z.1 ∧
      enabled A Y.1 ∩ enabled A Z.1 = {h} ∧
      (∀ e, UnitHit f Y e (second k) ↔ e = h) ∧
      (∀ e, UnitHit f Z e (second k) ↔ e = h) := by
  classical
  have cy : f X ⋖ f Y := root ▸ fy ▸ root_cover false
  have cz : f X ⋖ f Z := root ▸ fz ▸ root_cover true
  have diff : f Y ≠ f Z := by rw [fy, fz]; decide
  have pick {P : FeasiblePunctured A} (w : MaximalFiber f P) (i : Bool) (hp : f P = first i) :
      ∃ a : Bool ↪ α, ∀ k, a k ∈ enabled A P.1 ∧ UnitHit f P (a k) (second k) := by
    choose e feasible proper active hit using fun k => w.exists_coverLift anti lifts (hp ▸ first_cover i k)
    refine ⟨⟨e, ?_⟩, fun k =>
      ⟨active k, (mem_enabled.mp (active k)).1, ⟨_, feasible k, proper k⟩, rfl, hit k⟩⟩
    intro i j eq
    have source : (⟨_, feasible i, proper i⟩ : FeasiblePunctured A) = ⟨_, feasible j, proper j⟩ :=
      Subtype.ext (congrArg (fun a => insert a P.1) eq)
    have same := (hit i).symm.trans ((congrArg f source).trans (hit j))
    exact (by decide : ∀ i j, second i = second j → i = j) i j same
  obtain ⟨a, ha⟩ := pick lastY false fy
  obtain ⟨b, hb⟩ := pick lastZ true fz
  obtain ⟨fourY, fourZ, sub⟩ := saturated_children anti lifts last root seven XY XZ lastY lastZ fy fz
  have clash {i j : Bool} (ij : i ≠ j) {e g : α} (he : UnitHit f Y e (second i))
      (hg : UnitHit f Z g (second j)) (eS : e ∈ enabled A X.1) (gS : g ∈ enabled A X.1)
      (eZ : e ∉ enabled A Z.1) (gY : g ∉ enabled A Y.1) : False := by
    obtain ⟨_, U, uVal, uHit⟩ := he
    obtain ⟨_, V, vVal, vHit⟩ := hg
    have ez : e ∈ Z.1 := by by_contra h; exact eZ (mem_enabled_of_le anti XZ Z.2.1 eS h)
    have gy : g ∈ Y.1 := by by_contra h; exact gY (mem_enabled_of_le anti XY Y.2.1 gS h)
    obtain ⟨P, pVal, pHit⟩ := cross_pair_label anti last XY XZ cy cz diff eS gS ez gy uVal
      (fy ▸ uHit ▸ first_cover false i)
    obtain ⟨Q, qVal, qHit⟩ := cross_pair_label anti last XZ XY cz cy diff.symm gS eS gy ez vVal
      (fz ▸ vHit ▸ first_cover true j)
    have eq : P = Q := Subtype.ext (by rw [pVal, qVal, Finset.pair_comm])
    have same := (pHit.trans uHit).symm.trans ((congrArg f eq).trans (qHit.trans vHit))
    exact ij ((by decide : ∀ i j, second i = second j → i = j) i j same)
  have ne (i : Bool) : i ≠ !i := by cases i <;> decide
  obtain ⟨k, shared, one, union⟩ := common_lift_of_one_defect _ _ _ (by omega) sub a b
    (fun i => (ha i).1) (fun i => (hb i).1)
    (fun i => clash (ne i) (ha i).2 (hb (!i)).2)
  have unique {e : α} (ey : e ∈ enabled A Y.1) (ez : e ∈ enabled A Z.1) : e = a k :=
    Finset.mem_singleton.mp (one ▸ (Finset.mem_inter.mpr ⟨ey,ez⟩ : e ∈ _ ∩ _))
  refine ⟨a k, k, union, one, fun e => ⟨fun hit => ?_, fun eq => eq ▸ (ha k).2⟩,
    fun e => ⟨fun hit => ?_, fun eq => eq ▸ shared ▸ (hb k).2⟩⟩
  · have ey := hit.enabled
    by_contra outside
    exact clash (ne k) hit (hb (!k)).2 (union ▸ Finset.mem_union_left _ ey)
      (union ▸ Finset.mem_union_right _ (hb (!k)).1) (fun ez => outside (unique ey ez))
      (fun by' => b.injective.ne (ne k).symm ((unique by' (hb (!k)).1).trans shared))
  · have ez := hit.enabled
    by_contra outside
    exact clash (ne k).symm (ha (!k)).2 hit (union ▸ Finset.mem_union_left _ (ha (!k)).1)
      (union ▸ Finset.mem_union_right _ ez)
      (fun az => a.injective.ne (ne k).symm (unique (ha (!k)).1 az)) (fun ey => outside (unique ey ez))

/-- If the collection of all currently enabled events does not exhaust the
residual carrier, their full feasible union has a persistent maximal colour.
One coatom event outside the entire enabled cube certifies that same maximum
above every proper or full subset of the currently enabled events. -/
theorem persistent_peak_of_unexhausted {f : FeasiblePunctured A →o V}
    (anti : Antimatroid A) (lifts : UpLift f) (X : FeasiblePunctured A)
    (hidden : X.1 ∪ enabled A X.1 ≠ carrier A) :
    ∃ m e, IsMax m ∧ e ∈ endpointBlock f X m ∧ e ∉ X.1 ∪ enabled A X.1 ∧
      ∀ P : FeasiblePunctured A, P.1 ⊆ X.1 ∪ enabled A X.1 → f P ≤ m := by
  let F : FeasiblePunctured A := ⟨_, union_mem_of_subset_enabled anti X.2.1 Finset.Subset.rfl, hidden⟩
  obtain ⟨M, FM, maxM⟩ := Finite.exists_le_maximal (p := fun _ : FeasiblePunctured A => True) (a := F) trivial
  have mx : IsMax (f M) := isMax_map_of_upLift lifts (fun _ h => maxM.2 trivial h)
  have XF : X ≤ F := Finset.subset_union_left
  obtain ⟨e, colour, missing⟩ := (endpointBlock_survives_iff anti lifts XF mx).mp (f.monotone FM)
  exact ⟨f M, e, mx, colour, missing, fun P sub => f.monotone ((show P ≤ F from sub).trans FM)⟩

set_option maxRecDepth 10000 in
/-- The checked six-event witness has maximal opposite children whose two shared
events lift the two middle labels in opposite orders. The seven-event assumption
in the forced common-unit theorem cannot be lowered to six. -/
theorem six_event_regression :
    let Y : BinaryLayerWitness.Source := ⟨{1,2}, by decide⟩
    let Z : BinaryLayerWitness.Source := ⟨{0,3}, by decide⟩
    let f : BinaryLayerWitness.Source →o Target := ⟨BinaryLayerWitness.label,
      fun _ y h => (BinaryLayerWitness.principalFuture _ _).mp ⟨y, h, rfl⟩⟩
    MaximalFiber f Y ∧ MaximalFiber f Z ∧ f Y = first false ∧ f Z = first true ∧
    enabled BinaryLayerWitness.cube Y.1 ∩ enabled BinaryLayerWitness.cube Z.1 = {4,5} ∧
    ∀ k e, ¬ (UnitHit f Y e (second k) ∧ UnitHit f Z e (second k)) := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, by decide, ?_⟩
  · intro y; revert y; decide
  · intro z; revert z; decide
  · unfold UnitHit
    decide

end Minerva.Experiments.CutLogic.H4Seven
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.common_lift_of_one_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.common_lift_of_one_defect
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.one_defect_alternatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.one_defect_alternatives
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.saturated_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.saturated_children
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.forced_common_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.forced_common_unit
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.six_event_regression' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.six_event_regression
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.persistent_peak_of_unexhausted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.persistent_peak_of_unexhausted
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.root_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.root_cover
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.first_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.first_cover
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.UnitHit.enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.UnitHit.enabled
/-- info: 'Minerva.Experiments.CutLogic.H4Seven.no_unitHit_of_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Seven.no_unitHit_of_present
