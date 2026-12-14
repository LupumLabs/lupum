import Minerva.Experiments.CutLogic.H4Rigidity

/-! A maximal root representative of the four-layer target enables at most six
events. The Boolean six-event witness attains the bound. -/

namespace Minerva.Experiments.CutLogic.H4ExactCapacity

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing
open BinaryLayerWitness (Target world)
open H4Seven (first second root_cover first_cover second_bowtie UnitHit)
open H4Rigidity (third peak secondCone second_profile_of_three profile_extra_hit)

variable {α : Type*} [DecidableEq α] {A : Family α}
variable {f : FeasiblePunctured A →o Target}

private theorem proper_of_subset_world {s : Finset α} {Y : FeasiblePunctured A}
    (sub : s ⊆ Y.1) : s ≠ carrier A := fun eq => Y.2.2
  (Finset.Subset.antisymm (feasible_le_carrier ⟨_, Y.2.1⟩) (eq ▸ sub))

private theorem unitHit_label_eq {Y : FeasiblePunctured A} {e : α} {p q : Target}
    (hp : UnitHit f Y e p) (hq : UnitHit f Y e q) : p = q := by
  obtain ⟨U, uVal, uHit⟩ := hp.2
  obtain ⟨V, vVal, vHit⟩ := hq.2
  have same : U = V := Subtype.ext (uVal.trans vVal.symm)
  exact uHit.symm.trans (same ▸ vHit)

private theorem enabled_in_carrier {Y : FeasiblePunctured A} {e : α}
    (live : e ∈ enabled A Y.1) : e ∈ carrier A := (Finset.mem_filter.mp live).1

private theorem mem_enabled_iff_of_full {Y : FeasiblePunctured A}
    (full : Y.1 ∪ enabled A Y.1 = carrier A) {e : α} :
    e ∈ enabled A Y.1 ↔ e ∈ carrier A ∧ e ∉ Y.1 := by
  constructor
  · exact fun live => ⟨enabled_in_carrier live, (mem_enabled.mp live).1⟩
  · rintro ⟨inside, absent⟩
    rw [← full] at inside
    exact (Finset.mem_union.mp inside).resolve_left absent

private theorem unit_residual (anti : Antimatroid A) {Y C : FeasiblePunctured A}
    {h : α} (cVal : C.1 = insert h Y.1) (full : Y.1 ∪ enabled A Y.1 = carrier A) :
    enabled A C.1 = (enabled A Y.1).erase h ∧ C.1 ∪ enabled A C.1 = carrier A := by
  have YC : Y ≤ C := by change Y.1 ⊆ C.1; rw [cVal]; exact Finset.subset_insert _ _
  have live {e : α} : e ∈ enabled A C.1 ↔ e ∈ carrier A ∧ e ∉ C.1 := by
    refine ⟨fun hc => ⟨enabled_in_carrier hc, (mem_enabled.mp hc).1⟩, ?_⟩
    rintro ⟨inside, outside⟩
    exact mem_enabled_of_le anti YC C.2.1
      ((mem_enabled_iff_of_full full).mpr ⟨inside, fun hy => outside (YC hy)⟩) outside
  constructor
  · ext e
    rw [live, cVal]
    simp only [Finset.mem_insert, not_or, Finset.mem_erase, mem_enabled_iff_of_full full]
    tauto
  · ext e
    simp only [Finset.mem_union, live]
    have sub := feasible_le_carrier ⟨_, C.2.1⟩
    refine ⟨fun h => h.elim (fun hc => sub hc) And.left, ?_⟩
    intro inside
    by_cases present : e ∈ C.1
    · exact Or.inl present
    · exact Or.inr ⟨inside, present⟩

private structure SaturatedPair (f : FeasiblePunctured A →o Target)
    (X Y Z : FeasiblePunctured A) (h : α) (k : Bool) : Prop where
  four_left : (enabled A Y.1).card = 4
  four_right : (enabled A Z.1).card = 4
  union_enabled : enabled A X.1 = enabled A Y.1 ∪ enabled A Z.1
  inter_enabled : enabled A Y.1 ∩ enabled A Z.1 = {h}
  full_left : Y.1 ∪ enabled A Y.1 = carrier A
  full_right : Z.1 ∪ enabled A Z.1 = carrier A
  unique_left : ∀ e, UnitHit f Y e (second k) ↔ e = h
  unique_right : ∀ e, UnitHit f Z e (second k) ↔ e = h

private theorem SaturatedPair.symm {X Y Z : FeasiblePunctured A} {h : α} {k : Bool}
    (pair : SaturatedPair f X Y Z h k) : SaturatedPair f X Z Y h k where
  four_left := pair.four_right
  four_right := pair.four_left
  union_enabled := pair.union_enabled.trans (Finset.union_comm _ _)
  inter_enabled := (Finset.inter_comm _ _).trans pair.inter_enabled
  full_left := pair.full_right
  full_right := pair.full_left
  unique_left := pair.unique_right
  unique_right := pair.unique_left

private theorem SaturatedPair.shared {X Y Z : FeasiblePunctured A} {h : α} {k : Bool}
    (pair : SaturatedPair f X Y Z h k) : h ∈ enabled A Y.1 ∧ h ∈ enabled A Z.1 :=
  Finset.mem_inter.mp (pair.inter_enabled ▸ Finset.mem_singleton_self h)

private theorem saturated_pair (anti : Antimatroid A) (lifts : UpLift f)
    {X Y Z : FeasiblePunctured A} (last : MaximalFiber f X) (root : f X = world 0)
    (seven : (enabled A X.1).card = 7) (XY : X ≤ Y) (XZ : X ≤ Z)
    (lastY : MaximalFiber f Y) (lastZ : MaximalFiber f Z) {i : Bool}
    (fy : f Y = first i) (fz : f Z = first (!i)) : ∃ h k, SaturatedPair f X Y Z h k := by
  have oriented {U V : FeasiblePunctured A} (XU : X ≤ U) (XV : X ≤ V)
      (lastU : MaximalFiber f U) (lastV : MaximalFiber f V)
      (fu : f U = first false) (fv : f V = first true) : ∃ h k, SaturatedPair f X U V h k := by
    obtain ⟨uFour, vFour, _⟩ := H4Seven.saturated_children anti lifts last root seven
      XU XV lastU lastV fu fv
    obtain ⟨h, k, union, inter, uUnique, vUnique⟩ := H4Seven.forced_common_unit anti lifts
      last root seven XU XV lastU lastV fu fv
    exact ⟨h, k, uFour, vFour, union, inter,
      H4Rigidity.first_carrier_eq_of_unique_unit anti lifts lastU fu uFour uUnique,
      H4Rigidity.first_carrier_eq_of_unique_unit anti lifts lastV fv vFour vUnique,
      uUnique, vUnique⟩
  cases i
  · exact oriented XY XZ lastY lastZ fy fz
  · obtain ⟨h, k, pair⟩ := oriented XZ XY lastZ lastY fz fy
    exact ⟨h, k, pair.symm⟩

/-- With the opposite representative fixed, the shared unit cut is independent
of the choice of this maximal first-layer representative. -/
private theorem SaturatedPair.left_unit_val {X Y Z C : FeasiblePunctured A} {h : α} {k : Bool}
    (pair : SaturatedPair f X Y Z h k) (cVal : C.1 = insert h Y.1) :
    C.1 = carrier A \ (enabled A X.1 \ enabled A Z.1) := by
  have hY := pair.shared.1
  have hZ := pair.shared.2
  have YCarrier := feasible_le_carrier ⟨_, Y.2.1⟩
  ext e
  simp only [cVal, pair.union_enabled, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro (rfl | inside)
    · exact ⟨enabled_in_carrier hY, fun missing => missing.2 hZ⟩
    · exact ⟨YCarrier inside, fun missing => (mem_enabled.mp (missing.1.resolve_right missing.2)).1 inside⟩
  · rintro ⟨inside, keeps⟩
    rcases Finset.mem_union.mp (pair.full_left ▸ inside) with inY | liveY
    · exact Or.inr inY
    · apply Or.inl
      have liveZ : e ∈ enabled A Z.1 := by
        by_contra absent
        exact keeps ⟨Or.inl liveY, absent⟩
      exact Finset.mem_singleton.mp (pair.inter_enabled ▸ Finset.mem_inter.mpr ⟨liveY, liveZ⟩)

private theorem equal_left_of_saturated_pairs {X Y Y' Z : FeasiblePunctured A} {h h' : α} {k k' : Bool}
    (pair : SaturatedPair f X Y Z h k) (pair' : SaturatedPair f X Y' Z h' k') : Y = Y' := by
  obtain ⟨fresh, C, cVal, cHit⟩ := (pair.unique_left h).mpr rfl
  obtain ⟨fresh', C', cVal', cHit'⟩ := (pair'.unique_left h').mpr rfl
  have eqC : C = C' := Subtype.ext ((pair.left_unit_val cVal).trans (pair'.left_unit_val cVal').symm)
  have eqLabel : second k' = second k := cHit'.symm.trans (eqC ▸ cHit)
  have eqEvent : h' = h := (pair.unique_right h').mp (eqLabel ▸ (pair'.unique_right h').mpr rfl)
  have insert_eq : insert h Y.1 = insert h' Y'.1 := cVal.symm.trans (eqC ▸ cVal')
  have erase_eq := congrArg (fun s : Finset α => s.erase h) insert_eq
  have erase_eq' : (insert h Y.1).erase h = (insert h' Y'.1).erase h' := eqEvent ▸ erase_eq
  exact Subtype.ext ((Finset.erase_insert fresh).symm.trans (erase_eq'.trans (Finset.erase_insert fresh')))

/-- Each first-layer fibre above a seven-enabled maximal root has a greatest representative. -/
private theorem first_greatest (anti : Antimatroid A) (lifts : UpLift f)
    {X Y Z : FeasiblePunctured A} (last : MaximalFiber f X) (root : f X = world 0)
    (seven : (enabled A X.1).card = 7) (XY : X ≤ Y) (XZ : X ≤ Z)
    (lastY : MaximalFiber f Y) (lastZ : MaximalFiber f Z) {i : Bool}
    (fy : f Y = first i) (fz : f Z = first (!i)) {U : FeasiblePunctured A}
    (XU : X ≤ U) (fu : f U = first i) : U ≤ Y := by
  obtain ⟨Y', UY', y'u, lastY'⟩ := exists_le_maximalFiber f U
  obtain ⟨h, k, pair⟩ := saturated_pair anti lifts last root seven XY XZ lastY lastZ fy fz
  obtain ⟨h', k', pair'⟩ := saturated_pair anti lifts last root seven (XU.trans UY') XZ
    lastY' lastZ (y'u.trans fu) fz
  exact (equal_left_of_saturated_pairs pair pair').symm ▸ UY'

private theorem SaturatedPair.opposite_mem {X Y Z : FeasiblePunctured A} {h e : α} {k : Bool}
    (pair : SaturatedPair f X Y Z h k) (live : e ∈ enabled A Y.1) (distinct : e ≠ h) :
    e ∈ enabled A X.1 ∧ e ∈ Z.1 := by
  have carrierMem := enabled_in_carrier live
  rw [← pair.full_right] at carrierMem
  refine ⟨pair.union_enabled ▸ Finset.mem_union_left _ live, ?_⟩
  exact (Finset.mem_union.mp carrierMem).resolve_right fun both =>
    distinct (Finset.mem_singleton.mp (pair.inter_enabled ▸ Finset.mem_inter.mpr ⟨live, both⟩))

private theorem SaturatedPair.residual_event {X Y Z C : FeasiblePunctured A} {h a : α} {k : Bool}
    (pair : SaturatedPair f X Y Z h k) (erase : enabled A C.1 = (enabled A Y.1).erase h)
    (live : a ∈ enabled A C.1) : a ≠ h ∧ a ∈ enabled A Y.1 ∧ a ∈ enabled A X.1 ∧ a ∈ Z.1 := by
  rw [erase, Finset.mem_erase] at live
  exact ⟨live.1, live.2, pair.opposite_mem live.2 live.1⟩

/-- The shared event already lifts the common second-layer label from the root. -/
private theorem shared_root_unit {X Y Z : FeasiblePunctured A} {h : α} {k : Bool}
    (last : MaximalFiber f X) (root : f X = world 0) (XY : X ≤ Y)
    (pair : SaturatedPair f X Y Z h k)
    (greatestY : ∀ {P}, X ≤ P → f P = first false → P ≤ Y)
    (greatestZ : ∀ {P}, X ≤ P → f P = first true → P ≤ Z) :
    UnitHit f X h (second k) := by
  obtain ⟨freshY, C, cVal, cHit⟩ := (pair.unique_left h).mpr rfl
  have hS : h ∈ enabled A X.1 := pair.union_enabled ▸ Finset.mem_union_left _ pair.shared.1
  have sub : insert h X.1 ⊆ C.1 := by
    rw [cVal]
    exact Finset.insert_subset (Finset.mem_insert_self _ _) ((show X.1 ⊆ Y.1 from XY).trans (Finset.subset_insert _ _))
  obtain ⟨freshX, feasible⟩ := mem_enabled.mp hS
  let H : FeasiblePunctured A := ⟨_, feasible, proper_of_subset_world sub⟩
  have XH : X < H := Finset.ssubset_insert freshX
  have hH : h ∈ H.1 := Finset.mem_insert_self _ _
  have upper : f H ≤ second k := cHit ▸ f.monotone (show H ≤ C from sub)
  refine ⟨freshX, H, rfl, ?_⟩
  rcases (show ∀ k v, v ≤ second k →
      v = world 0 ∨ v = first false ∨ v = first true ∨ v = second k by decide) k (f H) upper
    with base | left | right | hit
  · exact ((last.lt_map XH).ne (root.trans base.symm)).elim
  · exact (freshY (greatestY XH.le left hH)).elim
  · exact (((pair.unique_right h).mpr rfl).1 (greatestZ XH.le right hH)).elim
  · exact hit

private theorem root_event_forces_first {X Y P : FeasiblePunctured A} {i : Bool} {a : α}
    (last : MaximalFiber f X) (root : f X = world 0) (XY : X ≤ Y) (XP : X ≤ P)
    (fy : f Y = first i) (aS : a ∈ enabled A X.1) (aY : a ∈ Y.1) (aP : a ∈ P.1) :
    first i ≤ f P := by
  have subY : insert a X.1 ⊆ Y.1 := Finset.insert_subset aY XY
  let U : FeasiblePunctured A := ⟨_, (mem_enabled.mp aS).2, proper_of_subset_world subY⟩
  have strict := last.lt_map (show X < U from Finset.ssubset_insert (mem_enabled.mp aS).1)
  have cover : f X ⋖ f Y := root ▸ fy ▸ root_cover i
  have label := (cover.eq_or_eq strict.le (f.monotone (show U ≤ Y from subY))).resolve_left strict.ne'
  exact (label.trans fy) ▸ f.monotone (show U ≤ P from Finset.insert_subset aP XP)

private theorem crossing_label {X Y Z P : FeasiblePunctured A} {a b : α} {k : Bool}
    (last : MaximalFiber f X) (root : f X = world 0) (XY : X ≤ Y) (XZ : X ≤ Z) (XP : X ≤ P)
    (fy : f Y = first false) (fz : f Z = first true)
    (aS : a ∈ enabled A X.1) (bS : b ∈ enabled A X.1) (aZ : a ∈ Z.1) (bY : b ∈ Y.1)
    (aP : a ∈ P.1) (bP : b ∈ P.1) (upper : f P ≤ second k) : f P = second k :=
  (show ∀ k v, first false ≤ v → first true ≤ v → v ≤ second k → v = second k by decide) k (f P)
    (root_event_forces_first last root XY XP fy bS bY bP)
    (root_event_forces_first last root XZ XP fz aS aZ aP) upper

private theorem pair_subset {s : Finset α} {a b : α} (aS : a ∈ s) (bS : b ∈ s) :
    ({a, b} : Finset α) ⊆ s :=
  Finset.insert_subset aS (Finset.singleton_subset_iff.mpr bS)

private theorem pair_card_le (a b : α) : ({a, b} : Finset α).card ≤ 2 :=
  (Finset.card_insert_le a {b}).trans (by simp)

private theorem triple_card_le (a b c : α) : ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le a {b, c}).trans (Nat.add_le_add_right (pair_card_le b c) 1)

private def visibleCut (anti : Antimatroid A) (X : FeasiblePunctured A)
    (seven : (enabled A X.1).card = 7) (s : Finset α) (sub : s ⊆ enabled A X.1)
    (small : s.card ≤ 3) : FeasiblePunctured A :=
  ⟨X.1 ∪ s, union_mem_of_subset_enabled anti X.2.1 sub, fun full => by
    have all : enabled A X.1 ⊆ s := by
      intro e active
      have eMem := enabled_in_carrier active
      rw [← full] at eMem
      exact (Finset.mem_union.mp eMem).resolve_left (mem_enabled.mp active).1
    have bound := Finset.card_le_card all
    omega⟩

private theorem child_unit_of_crossing {Y P W : FeasiblePunctured A} {e h : α} {i k : Bool}
    (live : e ∈ enabled A Y.1) (different : e ≠ h)
    (unique : ∀ a, UnitHit f Y a (second k) ↔ a = h)
    (below : P.1 ⊆ insert e Y.1) (above : insert e Y.1 ⊆ W.1)
    (pLabel : f P = second k) (wLabel : f W = third i) : UnitHit f Y e (third i) := by
  obtain ⟨fresh, feasible⟩ := mem_enabled.mp live
  let U : FeasiblePunctured A := ⟨_, feasible, proper_of_subset_world above⟩
  have lower : second k ≤ f U := pLabel ▸ f.monotone (show P ≤ U from below)
  have upper : f U ≤ third i := wLabel ▸ f.monotone (show U ≤ W from above)
  have other : f U ≠ second k := fun eq => different ((unique e).mp ⟨fresh, U, rfl, eq⟩)
  exact ⟨fresh, U, rfl, ((second_bowtie k).cover i |>.eq_or_eq lower upper).resolve_left other⟩

/-- Units with opposite third-layer labels on the two sides force the crossed
pair at the root and carry those third-layer labels down to the child units. -/
private theorem crossed_units (anti : Antimatroid A)
    {X Y Z C D : FeasiblePunctured A} {h a b : α} {k i : Bool}
    (last : MaximalFiber f X) (root : f X = world 0) (seven : (enabled A X.1).card = 7)
    (XY : X ≤ Y) (XZ : X ≤ Z) (fy : f Y = first false) (fz : f Z = first true)
    (pair : SaturatedPair f X Y Z h k) (hHit : UnitHit f X h (second k))
    (cVal : C.1 = insert h Y.1) (dVal : D.1 = insert h Z.1)
    (aHit : UnitHit f C a (third i)) (bHit : UnitHit f D b (third (!i))) :
    (∃ P : FeasiblePunctured A, P.1 = X.1 ∪ {a, b} ∧ f P = second k) ∧
    UnitHit f Y a (third i) ∧ UnitHit f Z b (third (!i)) := by
  obtain ⟨aNe, aY, aS, aZ⟩ := pair.residual_event (unit_residual anti cVal pair.full_left).1 aHit.enabled
  obtain ⟨bNe, bZ, bS, bY⟩ := pair.symm.residual_event (unit_residual anti dVal pair.full_right).1 bHit.enabled
  obtain ⟨H, hVal, hLabel⟩ := hHit.2
  obtain ⟨U, uVal, uLabel⟩ := aHit.2
  obtain ⟨V, vVal, vLabel⟩ := bHit.2
  let T := visibleCut anti X seven {h, a, b}
    (Finset.insert_subset hHit.enabled (pair_subset aS bS)) (triple_card_le h a b)
  let P := visibleCut anti X seven {a, b} (pair_subset aS bS) ((pair_card_le a b).trans (by decide))
  have HT : H ≤ T := by
    change H.1 ⊆ X.1 ∪ {h, a, b}
    rw [hVal]
    exact Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) Finset.subset_union_left
  have TU : T ≤ U := by
    change X.1 ∪ {h, a, b} ⊆ U.1
    rw [uVal, cVal]
    refine Finset.union_subset ((show X.1 ⊆ Y.1 from XY).trans ?_) (Finset.insert_subset ?_ (pair_subset ?_ ?_))
    · exact (Finset.subset_insert h _).trans (Finset.subset_insert a _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem bY)
  have TV : T ≤ V := by
    change X.1 ∪ {h, a, b} ⊆ V.1
    rw [vVal, dVal]
    refine Finset.union_subset ((show X.1 ⊆ Z.1 from XZ).trans ?_) (Finset.insert_subset ?_ (pair_subset ?_ ?_))
    · exact (Finset.subset_insert h _).trans (Finset.subset_insert b _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem aZ)
    · exact Finset.mem_insert_self _ _
  have tLabel := (show ∀ i k v, second k ≤ v → v ≤ third i → v ≤ third (!i) → v = second k by decide)
    i k (f T) (hLabel ▸ f.monotone HT) (uLabel ▸ f.monotone TU) (vLabel ▸ f.monotone TV)
  have PT : P ≤ T := Finset.union_subset_union_right (Finset.subset_insert _ _)
  have aP : a ∈ P.1 := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have bP : b ∈ P.1 := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have pLabel := crossing_label last root XY XZ Finset.subset_union_left fy fz aS bS aZ bY
    aP bP (tLabel ▸ f.monotone PT)
  refine ⟨⟨P, rfl, pLabel⟩, child_unit_of_crossing aY aNe pair.unique_left ?_ ?_ pLabel uLabel,
    child_unit_of_crossing bZ bNe pair.unique_right ?_ ?_ pLabel vLabel⟩
  · exact Finset.union_subset ((show X.1 ⊆ Y.1 from XY).trans (Finset.subset_insert _ _))
      (pair_subset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem bY))
  · rw [uVal, cVal]
    exact Finset.insert_subset (Finset.mem_insert_self _ _)
      ((Finset.subset_insert h _).trans (Finset.subset_insert a _))
  · exact Finset.union_subset ((show X.1 ⊆ Z.1 from XZ).trans (Finset.subset_insert _ _))
      (pair_subset (Finset.mem_insert_of_mem aZ) (Finset.mem_insert_self _ _))
  · rw [vVal, dVal]
    exact Finset.insert_subset (Finset.mem_insert_self _ _)
      ((Finset.subset_insert h _).trans (Finset.subset_insert b _))

private theorem profile_middle_hit {C : FeasiblePunctured A} {B : BowtieAt (f C)}
    (p : BowtieProfile B) (i : Bool) : UnitHit f C (p.event i) (B.middle i) := by
  refine ⟨((mem_enabled (A := A)).mp ?_).1, p.unit i, p.unit_val i, p.unit_label i⟩
  rw [p.active]
  cases i <;> simp

/-- Once crossing fixes both middle units, the other second-layer cover has to
lift at the remaining event. -/
private theorem extra_lifts_other_second (anti : Antimatroid A) (lifts : UpLift f)
    {Y C : FeasiblePunctured A} {h : α} {k : Bool} (lastY : MaximalFiber f Y)
    (fy : f Y = first false) {cLabel : f C = second k} (p : BowtieProfile (secondCone cLabel))
    (res : enabled A C.1 = (enabled A Y.1).erase h) (hHit : UnitHit f Y h (second k))
    (middles : ∀ i, UnitHit f Y (p.event i) (third i)) : UnitHit f Y p.extra (second (!k)) := by
  obtain ⟨g, feasible, proper, live, hit⟩ := lastY.exists_coverLift anti lifts (fy ▸ first_cover false (!k))
  have gHit : UnitHit f Y g (second (!k)) := ⟨(mem_enabled.mp live).1, ⟨_, feasible, proper⟩, rfl, hit⟩
  have gNe : g ≠ h := fun eq =>
    (show ∀ k, second (!k) ≠ second k by decide) k (unitHit_label_eq (eq ▸ gHit) hHit)
  have notMiddle (i : Bool) : g ≠ p.event i := fun eq =>
    (show ∀ k i, second k ≠ third i by decide) (!k) i (unitHit_label_eq (eq ▸ gHit) (middles i))
  have gC : g ∈ enabled A C.1 := res ▸ Finset.mem_erase.mpr ⟨gNe, live⟩
  rw [p.active] at gC
  simp only [Finset.mem_insert, Finset.mem_singleton] at gC
  have gExtra := (gC.resolve_left (notMiddle false)).resolve_left (notMiddle true)
  exact gExtra ▸ gHit

/-- With a third-layer unit below the base extension, a residual middle unit
of a three-event bowtie keeps that label. -/
private theorem middle_survives (anti : Antimatroid A) (lifts : UpLift f)
    {Y G : FeasiblePunctured A} {a c h : α} {k i m : Bool}
    (gVal : G.1 = insert c Y.1) (gLabel : f G = second k)
    (full : G.1 ∪ enabled A G.1 = carrier A) (three : (enabled A G.1).card = 3)
    (aLive : a ∈ enabled A G.1) (aNe : a ≠ h)
    (hHit : UnitHit f G h (peak m)) (aHit : UnitHit f Y a (third i)) :
    UnitHit f G a (third i) := by
  obtain ⟨p⟩ := second_profile_of_three anti lifts gLabel full three
  have hNotMiddle (j : Bool) : h ≠ p.event j := fun eq =>
    (show ∀ m j, peak m ≠ third j by decide) m j (unitHit_label_eq (eq ▸ hHit) (profile_middle_hit p j))
  have hLive := hHit.enabled
  rw [p.active] at hLive aLive
  simp only [Finset.mem_insert, Finset.mem_singleton] at hLive aLive
  have hExtra : h = p.extra := (hLive.resolve_left (hNotMiddle false)).resolve_left (hNotMiddle true)
  have aMiddle : ∃ j, a = p.event j := by
    rcases aLive with left | right | extra
    · exact ⟨false, left⟩
    · exact ⟨true, right⟩
    · exact (aNe (extra.trans hExtra.symm)).elim
  obtain ⟨j, aEvent⟩ := aMiddle
  obtain ⟨U, uVal, uLabel⟩ := aHit.2
  have below : U ≤ p.unit j := by
    change U.1 ⊆ (p.unit j).1
    rw [uVal, p.unit_val, gVal, aEvent]
    exact Finset.insert_subset (Finset.mem_insert_self _ _)
      ((Finset.subset_insert c _).trans (Finset.subset_insert (p.event j) _))
  have colourOrder : third i ≤ third j := calc
    third i = f U := uLabel.symm
    _ ≤ f (p.unit j) := f.monotone below
    _ = third j := p.unit_label j
  have labels := (show ∀ i j, third i ≤ third j → third i = third j by decide) i j colourOrder
  have hit : UnitHit f G a (third j) := aEvent ▸ profile_middle_hit p j
  exact labels ▸ hit

private theorem saturated_pair_impossible (anti : Antimatroid A) (lifts : UpLift f)
    {X Y Z : FeasiblePunctured A} {h : α} {k : Bool}
    (last : MaximalFiber f X) (root : f X = world 0) (seven : (enabled A X.1).card = 7)
    (XY : X ≤ Y) (XZ : X ≤ Z) (lastY : MaximalFiber f Y)
    (fy : f Y = first false) (fz : f Z = first true)
    (pair : SaturatedPair f X Y Z h k) (sharedRoot : UnitHit f X h (second k)) : False := by
  obtain ⟨_, C, cVal, cLabel⟩ := (pair.unique_left h).mpr rfl
  obtain ⟨_, D, dVal, dLabel⟩ := (pair.unique_right h).mpr rfl
  obtain ⟨cErase, cFull⟩ := unit_residual anti cVal pair.full_left
  obtain ⟨dErase, dFull⟩ := unit_residual anti dVal pair.full_right
  have cThree : (enabled A C.1).card = 3 := by
    rw [cErase, Finset.card_erase_of_mem pair.shared.1, pair.four_left]
  have dThree : (enabled A D.1).card = 3 := by
    rw [dErase, Finset.card_erase_of_mem pair.shared.2, pair.four_right]
  obtain ⟨leftProfile⟩ := second_profile_of_three anti lifts cLabel cFull cThree
  obtain ⟨rightProfile⟩ := second_profile_of_three anti lifts dLabel dFull dThree
  have cross (i : Bool) := crossed_units anti (i := i) last root seven XY XZ fy fz pair sharedRoot cVal dVal
    (profile_middle_hit leftProfile i) (profile_middle_hit rightProfile (!i))
  let a := leftProfile.event false
  let b := rightProfile.event true
  let c := leftProfile.extra
  obtain ⟨⟨P, pVal, pLabel⟩, aLeft, bRight⟩ := cross false
  have leftMiddles (i : Bool) : UnitHit f Y (leftProfile.event i) (third i) := (cross i).2.1
  obtain ⟨_, G, gVal, gLabel⟩ := extra_lifts_other_second anti lifts lastY fy leftProfile cErase
    ((pair.unique_left h).mpr rfl) leftMiddles
  have extraHit := profile_extra_hit anti lifts leftProfile
  obtain ⟨aNe, aY, aS, aZ⟩ := pair.residual_event cErase (profile_middle_hit leftProfile false).enabled
  obtain ⟨_, _, bS, bY⟩ := pair.symm.residual_event dErase (profile_middle_hit rightProfile true).enabled
  obtain ⟨cNe, cY, cS, cZ⟩ := pair.residual_event cErase extraHit.enabled
  obtain ⟨gErase, gFull⟩ := unit_residual anti gVal pair.full_left
  have gThree : (enabled A G.1).card = 3 := by
    rw [gErase, Finset.card_erase_of_mem cY, pair.four_left]
  have hG : h ∈ enabled A G.1 := gErase ▸ Finset.mem_erase.mpr ⟨cNe.symm, pair.shared.1⟩
  have aG : a ∈ enabled A G.1 := gErase ▸ Finset.mem_erase.mpr ⟨(leftProfile.fresh false).symm, aY⟩
  obtain ⟨M, mVal, mLabel⟩ := extraHit.2
  have hGHit : UnitHit f G h (peak leftProfile.colour) := by
    refine ⟨(mem_enabled.mp hG).1, M, ?_, mLabel⟩
    rw [mVal, cVal, gVal, Finset.insert_comm]
  obtain ⟨_, U, uVal, uLabel⟩ := middle_survives anti lifts gVal gLabel gFull gThree aG aNe hGHit aLeft
  obtain ⟨V, vVal, vLabel⟩ := bRight.2
  let R := visibleCut anti X seven {c, b} (pair_subset cS bS) ((pair_card_le c b).trans (by decide))
  have RG : R ≤ G := by
    change X.1 ∪ {c, b} ⊆ G.1
    rw [gVal]
    exact Finset.union_subset ((show X.1 ⊆ Y.1 from XY).trans (Finset.subset_insert _ _))
      (pair_subset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem bY))
  have cR : c ∈ R.1 := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have bR : b ∈ R.1 := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have rLabel := crossing_label last root XY XZ Finset.subset_union_left fy fz cS bS cZ bY
    cR bR (gLabel ▸ f.monotone RG)
  -- The two crossing pairs lie in the same proper three-event cut.
  let W := visibleCut anti X seven {a, c, b}
    (Finset.insert_subset aS (pair_subset cS bS)) (triple_card_le a c b)
  have PW : P ≤ W := by
    change P.1 ⊆ X.1 ∪ {a, c, b}
    rw [pVal]
    exact Finset.union_subset_union_right (pair_subset (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))))
  have RW : R ≤ W := Finset.union_subset_union_right (Finset.subset_insert _ _)
  have WU : W ≤ U := by
    change X.1 ∪ {a, c, b} ⊆ U.1
    rw [uVal, gVal]
    refine Finset.union_subset ((show X.1 ⊆ Y.1 from XY).trans ?_)
      (Finset.insert_subset ?_ (pair_subset ?_ ?_))
    · exact (Finset.subset_insert c _).trans (Finset.subset_insert a _)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem bY)
  have WV : W ≤ V := by
    change X.1 ∪ {a, c, b} ⊆ V.1
    rw [vVal]
    exact Finset.union_subset ((show X.1 ⊆ Z.1 from XZ).trans (Finset.subset_insert _ _))
      (Finset.insert_subset (Finset.mem_insert_of_mem aZ)
        (pair_subset (Finset.mem_insert_of_mem cZ) (Finset.mem_insert_self _ _)))
  exact (show ∀ k v, second k ≤ v → second (!k) ≤ v → v ≤ third false → v ≤ third true → False by decide)
    k (f W) (pLabel ▸ f.monotone PW) (rLabel ▸ f.monotone RW)
    (uLabel ▸ f.monotone WU) (vLabel ▸ f.monotone WV)

/-- The four-layer target bounds the enabled count at every maximal root
representative in a finite antimatroid, with any number of disabled events. -/
theorem capacity_le_six (anti : Antimatroid A) (lifts : UpLift f)
    {X : FeasiblePunctured A} (last : MaximalFiber f X) (root : f X = world 0) :
    (enabled A X.1).card ≤ 6 := by
  have atMostSeven := BinaryLayerWitness.capacity_le_seven anti lifts last root
  by_contra! tooMany
  have seven : (enabled A X.1).card = 7 := by omega
  obtain ⟨y, Xy, yLabel⟩ := lifts (root ▸ (root_cover false).le)
  obtain ⟨z, Xz, zLabel⟩ := lifts (root ▸ (root_cover true).le)
  obtain ⟨Y, yY, fy, lastY⟩ := exists_le_maximalFiber f y
  obtain ⟨Z, zZ, fz, lastZ⟩ := exists_le_maximalFiber f z
  have XY := Xy.trans yY
  have XZ := Xz.trans zZ
  have yHit := fy.trans yLabel
  have zHit := fz.trans zLabel
  obtain ⟨h, k, pair⟩ := saturated_pair anti lifts last root seven XY XZ lastY lastZ yHit zHit
  have greatestY {P : FeasiblePunctured A} (XP : X ≤ P) (label : f P = first false) : P ≤ Y :=
    first_greatest anti lifts last root seven XY XZ lastY lastZ yHit zHit XP label
  have greatestZ {P : FeasiblePunctured A} (XP : X ≤ P) (label : f P = first true) : P ≤ Z :=
    first_greatest anti lifts last root seven XZ XY lastZ lastY zHit yHit XP label
  have rootHit := shared_root_unit last root XY pair greatestY greatestZ
  exact saturated_pair_impossible anti lifts last root seven XY XZ lastY yHit zHit pair rootHit

/-- The Boolean six-event source attains the bound with a singleton root fibre. -/
theorem capacity_six_attained :
    ∃ f : BinaryLayerWitness.Source →o Target,
      UpLift f ∧ Function.Surjective f ∧
      (∀ x : BinaryLayerWitness.Source, f x = world 0 ↔ x = BinaryLayerWitness.root) ∧
      MaximalFiber f BinaryLayerWitness.root ∧
      (enabled BinaryLayerWitness.cube BinaryLayerWitness.root.1).card = 6 := by
  obtain ⟨f, lifts, onto, root, last, _⟩ := BinaryLayerWitness.capacity_exceeds_five
  exact ⟨f, lifts, onto, root, last, BinaryLayerWitness.enabled_at_root⟩

end Minerva.Experiments.CutLogic.H4ExactCapacity

/-- info: 'Minerva.Experiments.CutLogic.H4ExactCapacity.capacity_le_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4ExactCapacity.capacity_le_six
/-- info: 'Minerva.Experiments.CutLogic.H4ExactCapacity.capacity_six_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4ExactCapacity.capacity_six_attained
