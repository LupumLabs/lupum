import Minerva.Experiments.CutLogic.H4Seven

/-!
# Rigidity of a unique second-layer unit in H₄

The Boolean three-event future at a second-layer world determines the labels of
its three units. At a maximal first-layer representative with four enabled events,
a unique unit lifting one second-layer world forces those four events to exhaust
the residual carrier.
-/

namespace Minerva.Experiments.CutLogic.H4Rigidity

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing
open BinaryLayerWitness (Target)
open H4Seven (first second second_bowtie UnitHit)

variable {α : Type*} [DecidableEq α] {A : Family α}
variable {V : Type*} [PartialOrder V]

/-- The common third layer of the two second-layer futures. -/
abbrev third (i : Bool) : Target := (second_bowtie false).middle i

/-- The common pair of maxima of the two second-layer futures. -/
abbrev peak (i : Bool) : Target := (second_bowtie false).peak i

/-- The named second-layer future at a source label. Its middle and peak
projections reduce independently of the equality proof. -/
def secondCone {q : Target} {k : Bool} (label : q = second k) : BowtieAt q where
  middle := third
  peak := peak
  middle_inj := (second_bowtie k).middle_inj
  peak_inj := (second_bowtie k).peak_inj
  cover j := label ▸ (second_bowtie k).cover j
  below := (second_bowtie k).below
  maximal := (second_bowtie k).maximal
  exhaustive v h := (second_bowtie k).exhaustive v (label ▸ h)

private theorem proper_of_subset_world {s : Finset α} {X : FeasiblePunctured A}
    (sub : s ⊆ X.1) : s ≠ carrier A := fun eq =>
  X.2.2 (Finset.Subset.antisymm (feasible_le_carrier ⟨_, X.2.1⟩) (eq ▸ sub))

/-- A proper cut omitting a named endpoint lies below that endpoint's coatom. -/
theorem le_label_of_omits_endpoint {f : FeasiblePunctured A →o V} {C X : FeasiblePunctured A}
    {e : α} {m : V} (endpoint : e ∈ endpointBlock f C m) (absent : e ∉ X.1) : f X ≤ m := by
  obtain ⟨_, _, M, valM, labelM⟩ := endpoint
  apply labelM ▸ f.monotone (show X ≤ M from ?_)
  change X.1 ⊆ M.1
  change M.1 = _ at valM
  rw [valM]
  exact fun _ h => Finset.mem_erase.mpr
    ⟨fun eq => absent (eq ▸ h), feasible_le_carrier ⟨_, X.2.1⟩ h⟩

private theorem profile_middle_active {f : FeasiblePunctured A →o V} {C : FeasiblePunctured A}
    {B : BowtieAt (f C)} (p : BowtieProfile B) (i : Bool) : p.event i ∈ enabled A C.1 := by
  rw [p.active]
  cases i <;> simp

private theorem profile_extra_active {f : FeasiblePunctured A →o V} {C : FeasiblePunctured A}
    {B : BowtieAt (f C)} (p : BowtieProfile B) : p.extra ∈ enabled A C.1 := by
  rw [p.active]
  simp

/-- The sole unit other than the two middle lifts already has the common
peak label of the two coatoms containing it. -/
theorem profile_extra_hit {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    (lifts : UpLift f) {C : FeasiblePunctured A} {B : BowtieAt (f C)} (p : BowtieProfile B) :
    UnitHit f C p.extra (B.peak p.colour) := by
  have middle := profile_middle_active p false
  have absent : p.event false ∉ insert p.extra C.1 := by
    simp [Ne.symm (p.fresh false), (mem_enabled.mp middle).1]
  obtain ⟨extraFresh, feasible⟩ := mem_enabled.mp (profile_extra_active p)
  let U : FeasiblePunctured A := ⟨_, feasible, fun eq =>
    absent (by rw [eq]; exact (Finset.mem_filter.mp middle).1)⟩
  have CU : C ≤ U := Finset.subset_insert _ _
  have low := le_label_of_omits_endpoint (p.middle_endpoint false) (X := U) absent
  have distinct : B.peak p.colour ≠ B.peak (!p.colour) :=
    B.peak_inj.ne (by cases p.colour <;> decide)
  have noOther : ¬ f U ≤ B.peak (!p.colour) := by
    intro below
    obtain ⟨e, ep, missing⟩ :=
      (endpointBlock_survives_iff anti lifts CU (B.maximal (!p.colour))).mp below
    have inTrio := (Finset.mem_union.mp (p.full ▸ ep.1)).resolve_left ep.2.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at inTrio
    have omitMiddle (i : Bool) : e ≠ p.event i := fun eq =>
      Set.disjoint_left.mp (endpointBlock_disjoint f C distinct) (eq ▸ p.middle_endpoint i) ep
    exact inTrio.elim (omitMiddle false) fun tail => tail.elim (omitMiddle true)
      (fun eq => missing (eq ▸ Finset.mem_insert_self _ _))
  have rootBelow : f C ≤ B.peak (!p.colour) := (B.cover false).le.trans (B.below false _)
  have strict : f C < f U := lt_of_le_of_ne (f.monotone CU) (fun eq => noOther (eq ▸ rootBelow))
  rcases B.exhaustive _ strict with ⟨i, atMiddle⟩ | ⟨i, atPeak⟩
  · exact False.elim (noOther (atMiddle ▸ B.below i _))
  · exact ⟨extraFresh, U, rfl, le_antisymm low (atPeak ▸ B.maximal i (atPeak ▸ low))⟩

private theorem erase_of_union_triple {s E : Finset α} {a b e : α}
    (full : s ∪ {a, b, e} = E) (absent : e ∉ s) (ae : a ≠ e) (be : b ≠ e) :
    E.erase e = insert b (insert a s) := by
  subst E
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  grind

/-- The two middle units join at one peak. Adding the extra event to either
middle unit gives the opposite peak. Together with the three unit labels this
lists every proper extension in the Boolean three-event future. -/
theorem profile_coatom_hits {f : FeasiblePunctured A →o V} {C : FeasiblePunctured A}
    {B : BowtieAt (f C)} (p : BowtieProfile B) :
    UnitHit f (p.unit false) (p.event true) (B.peak (!p.colour)) ∧
    ∀ j, UnitHit f (p.unit j) p.extra (B.peak p.colour) := by
  constructor
  · obtain ⟨_, _, M, valM, labelM⟩ := p.extra_endpoint
    change M.1 = (carrier A).erase p.extra at valM
    refine ⟨by simp [p.unit_val, p.injective.ne Bool.false_ne_true.symm,
      (mem_enabled.mp (profile_middle_active p true)).1], M, ?_, labelM⟩
    rw [valM, p.unit_val, erase_of_union_triple p.full (mem_enabled.mp (profile_extra_active p)).1
      (p.fresh false).symm (p.fresh true).symm]
  · intro j
    obtain ⟨_, _, M, valM, labelM⟩ := p.middle_endpoint (!j)
    change M.1 = (carrier A).erase (p.event (!j)) at valM
    have full : C.1 ∪ {p.event j, p.extra, p.event (!j)} = carrier A := by
      refine Eq.trans ?_ p.full
      congr 1
      cases j <;> ext x <;> simp [or_comm, or_left_comm, or_assoc]
    refine ⟨by simp [p.unit_val, p.fresh j, (mem_enabled.mp (profile_extra_active p)).1],
      M, ?_, labelM⟩
    rw [valM, p.unit_val, erase_of_union_triple full
      (mem_enabled.mp (profile_middle_active p (!j))).1
      (p.injective.ne (by cases j <;> decide)) (p.fresh (!j))]

/-- A bowtie base with only three remaining carrier events is maximal in its
fibre. Two successive strict target lifts and the deleted completion already
require three further source events. -/
theorem second_maximal_of_three_remaining {f : FeasiblePunctured A →o Target} (lifts : UpLift f)
    {C : FeasiblePunctured A} {k : Bool} (label : f C = second k)
    (small : (carrier A).card ≤ C.1.card + 3) : MaximalFiber f C := by
  intro Y CY same
  by_contra bigger
  have cY := Finset.card_lt_card (show C.1 ⊂ Y.1 from lt_of_le_not_ge CY bigger)
  have middle : f Y < third false := by
    rw [same, label]
    exact ((second_bowtie k).cover false).lt
  have top : third false < peak false := by decide
  obtain ⟨U, YU, uLabel⟩ := lifts middle.le
  obtain ⟨P, UP, pLabel⟩ := lifts (uLabel ▸ top.le)
  have yU := Finset.card_lt_card (show Y.1 ⊂ U.1 from lt_of_le_of_ne YU
    (fun eq => middle.ne (eq ▸ uLabel)))
  have uP := Finset.card_lt_card (show U.1 ⊂ P.1 from lt_of_le_of_ne UP
    (fun eq => top.ne (uLabel.symm.trans (eq ▸ pLabel))))
  have pC : P.1.card < (carrier A).card := Finset.card_lt_card
    (lt_of_le_of_ne (feasible_le_carrier ⟨_, P.2.1⟩) P.2.2)
  omega

/-- The three-event profile at a Boolean second-layer future. Maximality of
the fibre follows from the exact residual size. -/
theorem second_profile_of_three {f : FeasiblePunctured A →o Target} (anti : Antimatroid A)
    (lifts : UpLift f) {C : FeasiblePunctured A} {k : Bool} (label : f C = second k)
    (full : C.1 ∪ enabled A C.1 = carrier A) (three : (enabled A C.1).card = 3) :
    Nonempty (BowtieProfile (secondCone label)) := by
  have dis : Disjoint C.1 (enabled A C.1) :=
    Finset.disjoint_left.mpr fun _ inside active => (mem_enabled.mp active).1 inside
  have size := Finset.card_union_of_disjoint dis
  rw [full, three] at size
  exact exists_bowtieProfile anti lifts (second_maximal_of_three_remaining lifts label size.le)
    (secondCone label) three

private theorem peak_of_both_middles : ∀ (v : Target) (m : Bool),
    (∀ j, third j ≤ v) → v ≤ peak m → v = peak m := by decide

private theorem middle_of_both_peaks : ∀ (k m : Bool) (v : Target),
    second k < v → v ≤ peak m → v ≤ peak (!m) → ∃ j, v = third j := by decide

private theorem first_covBy_second (i k : Bool) : first i ⋖ second k :=
  ⟨by revert i k; decide, fun v low high => by revert i k v low high; decide⟩

/-- Project a maximal second-layer profile back to a smaller representative of
that label. If all three profile events remain enabled there and their units
leave the fibre, a proper feasible union would lie above both peak-labelled cuts. -/
private theorem projected_profile_exhausts {f : FeasiblePunctured A →o Target}
    (anti : Antimatroid A) {U C : FeasiblePunctured A} (UC : U ≤ C) {k : Bool}
    (labelC : f C = second k) (p : BowtieProfile (secondCone labelC))
    (live : enabled A C.1 ⊆ enabled A U.1)
    (strictUnit : ∀ e ∈ enabled A C.1, ∀ W : FeasiblePunctured A,
      W.1 = insert e U.1 → second k < f W) :
    U.1 ∪ enabled A C.1 = carrier A := by
  by_contra proper
  let T : FeasiblePunctured A := ⟨_, union_mem_of_subset_enabled anti U.2.1 live, proper⟩
  let cut (s : Finset α) (hs : s ⊆ enabled A C.1) : FeasiblePunctured A :=
    ⟨U.1 ∪ s, union_mem_of_subset_enabled anti U.2.1 (hs.trans live),
      proper_of_subset_world (X := T) (Finset.union_subset_union_right hs)⟩
  have inT (s : Finset α) (hs : s ⊆ enabled A C.1) : cut s hs ≤ T :=
    Finset.union_subset_union_right hs
  let unit (e : α) (he : e ∈ enabled A C.1) := cut {e} (Finset.singleton_subset_iff.mpr he)
  have unitVal (e : α) (he : e ∈ enabled A C.1) : (unit e he).1 = insert e U.1 := by
    simp [unit, cut]
  have unitLe {e : α} {s : Finset α} (hs : s ⊆ enabled A C.1) (es : e ∈ s) :
      unit e (hs es) ≤ cut s hs := Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr es)
  have midLive := profile_middle_active p
  have extraLive := profile_extra_active p
  have middleUnit (j : Bool) : f (unit (p.event j) (midLive j)) = third j := by
    have below : unit (p.event j) (midLive j) ≤ p.unit j := by
      change (unit (p.event j) (midLive j)).1 ⊆ (p.unit j).1
      rw [unitVal _ (midLive j), p.unit_val j]
      exact Finset.insert_subset_insert _ UC
    have above := strictUnit _ (midLive j) _ (unitVal _ (midLive j))
    exact (((second_bowtie k).cover j).eq_or_eq above.le
      ((p.unit_label j) ▸ f.monotone below)).resolve_left above.ne'
  let pair : Finset α := {p.event false, p.event true}
  have member (j : Bool) : p.event j ∈ pair := by cases j <;> simp [pair]
  have pairLive : pair ⊆ enabled A C.1 :=
    Finset.insert_subset (midLive false) (Finset.singleton_subset_iff.mpr (midLive true))
  have pairOmits : p.extra ∉ (cut pair pairLive).1 := by
    change p.extra ∉ U.1 ∪ {p.event false, p.event true}
    simp [(mem_enabled.mp (live extraLive)).1, p.fresh false, p.fresh true]
  have pairLabel := peak_of_both_middles (f (cut pair pairLive)) (!p.colour)
    (fun j => middleUnit j ▸ f.monotone (unitLe pairLive (member j)))
    (le_label_of_omits_endpoint p.extra_endpoint pairOmits)
  have belowT : peak (!p.colour) ≤ f T := pairLabel ▸ f.monotone (inT pair pairLive)
  have topLabel : f T = peak (!p.colour) :=
    le_antisymm ((second_bowtie k).maximal _ belowT) belowT
  let G := unit p.extra extraLive
  have omitFirst : p.event false ∉ G.1 := by
    rw [show G.1 = insert p.extra U.1 from unitVal _ extraLive]
    simp [(p.fresh false).symm, (mem_enabled.mp (live (midLive false))).1]
  obtain ⟨j, atG⟩ := middle_of_both_peaks k p.colour (f G)
    (strictUnit _ extraLive _ (unitVal _ extraLive))
    (le_label_of_omits_endpoint (p.middle_endpoint false) omitFirst)
    (topLabel ▸ f.monotone (inT _ (Finset.singleton_subset_iff.mpr extraLive)))
  let mixed : Finset α := {p.extra, p.event (!j)}
  have mixedLive : mixed ⊆ enabled A C.1 :=
    Finset.insert_subset extraLive (Finset.singleton_subset_iff.mpr (midLive (!j)))
  let W := cut mixed mixedLive
  have both (i : Bool) : third i ≤ f W := by
    by_cases same : i = j
    · exact same ▸ atG ▸ f.monotone (unitLe mixedLive (Finset.mem_insert_self _ _))
    · have opp : i = !j := by cases i <;> cases j <;> simp_all
      exact opp ▸ middleUnit (!j) ▸ f.monotone (unitLe mixedLive (by simp [mixed]))
  have notSelf : j ≠ !j := by cases j <;> decide
  have omitMiddle : p.event j ∉ W.1 := by
    change p.event j ∉ U.1 ∪ {p.extra, p.event (!j)}
    simp [(mem_enabled.mp (live (midLive j))).1, (p.fresh j).symm, p.injective.ne notSelf]
  have wLabel := peak_of_both_middles _ p.colour both
    (le_label_of_omits_endpoint (p.middle_endpoint j) omitMiddle)
  have impossible : peak p.colour ≤ peak (!p.colour) :=
    wLabel ▸ topLabel ▸ f.monotone (inT mixed mixedLive)
  exact (by decide : ∀ m, ¬ peak m ≤ peak (!m)) p.colour impossible

/-- Each enabled base event occurring in a representative of a cover has that
cover label on its own unit, by maximality of the base fibre. -/
private theorem unitHit_of_mem_cover {f : FeasiblePunctured A →o V} {Y P : FeasiblePunctured A}
    (last : MaximalFiber f Y) (YP : Y ≤ P) {q : V} (cover : f Y ⋖ q) (label : f P = q)
    {e : α} (active : e ∈ enabled A Y.1) (member : e ∈ P.1) : UnitHit f Y e q := by
  have sub : insert e Y.1 ⊆ P.1 := Finset.insert_subset member YP
  obtain ⟨fresh, feasible⟩ := mem_enabled.mp active
  let W : FeasiblePunctured A := ⟨_, feasible, proper_of_subset_world sub⟩
  have strict := last.lt_map (show Y < W from Finset.ssubset_insert fresh)
  exact ⟨fresh, W, rfl, (cover.eq_or_eq strict.le (label ▸ f.monotone (show W ≤ P from sub))).resolve_left
    strict.ne'⟩

/-- At a maximal first-layer representative with four enabled events, a unique
unit to one second-layer world forces the four events to exhaust the carrier
outside the representative. -/
theorem first_carrier_eq_of_unique_unit {f : FeasiblePunctured A →o Target}
    (anti : Antimatroid A) (lifts : UpLift f) {Y : FeasiblePunctured A}
    (last : MaximalFiber f Y) {i k : Bool} (label : f Y = first i)
    (four : (enabled A Y.1).card = 4) {h : α}
    (unique : ∀ e, UnitHit f Y e (second k) ↔ e = h) :
    Y.1 ∪ enabled A Y.1 = carrier A := by
  obtain ⟨hFresh, U, unitVal, unitLabel⟩ := (unique h).2 rfl
  have YU : Y ≤ U := by change Y.1 ⊆ U.1; rw [unitVal]; exact Finset.subset_insert _ _
  have cover : f Y ⋖ second k := label ▸ first_covBy_second i k
  have hLive : h ∈ enabled A Y.1 := mem_enabled.mpr ⟨hFresh, unitVal ▸ U.2.1⟩
  obtain ⟨C, UC, same, lastC⟩ := exists_le_maximalFiber f U
  have labelC := same.trans unitLabel
  have YC := YU.trans UC
  have persists : (enabled A Y.1).erase h ⊆ enabled A C.1 := by
    intro e he
    obtain ⟨ne, active⟩ := Finset.mem_erase.mp he
    exact mem_enabled_of_le anti YC C.2.1 active (fun inside =>
      ne ((unique e).1 (unitHit_of_mem_cover last YC cover labelC active inside)))
  have count : ((enabled A Y.1).erase h).card = 3 := by
    rw [Finset.card_erase_of_mem hLive, four]
  have cap := bowtie_enabled_le_three anti lifts lastC (secondCone labelC)
  have remaining : (enabled A Y.1).erase h = enabled A C.1 :=
    Finset.eq_of_subset_of_card_le persists (count ▸ cap)
  obtain ⟨p⟩ := exists_bowtieProfile anti lifts lastC (secondCone labelC) (remaining ▸ count)
  have live {e : α} (he : e ∈ enabled A C.1) : e ≠ h ∧ e ∈ enabled A Y.1 :=
    Finset.mem_erase.mp (remaining ▸ he)
  have projected := projected_profile_exhausts anti UC labelC p
    (fun e he => mem_enabled_of_le anti YU U.2.1 (live he).2 (fun mem => (mem_enabled.mp he).1 (UC mem)))
    (by
      intro e he W valW
      have UW : U ≤ W := by change U.1 ⊆ W.1; rw [valW]; exact Finset.subset_insert _ _
      refine lt_of_le_of_ne (unitLabel ▸ f.monotone UW) fun eq => ?_
      exact (live he).1 ((unique e).1 (unitHit_of_mem_cover last (YU.trans UW) cover eq.symm
        (live he).2 (valW ▸ Finset.mem_insert_self _ _))))
  rw [unitVal, ← remaining, Finset.insert_union, ← Finset.union_insert,
    Finset.insert_erase hLive] at projected
  exact projected

end Minerva.Experiments.CutLogic.H4Rigidity

/-- info: 'Minerva.Experiments.CutLogic.H4Rigidity.le_label_of_omits_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Rigidity.le_label_of_omits_endpoint
/-- info: 'Minerva.Experiments.CutLogic.H4Rigidity.profile_extra_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Rigidity.profile_extra_hit
/-- info: 'Minerva.Experiments.CutLogic.H4Rigidity.profile_coatom_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Rigidity.profile_coatom_hits
/-- info: 'Minerva.Experiments.CutLogic.H4Rigidity.second_maximal_of_three_remaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Rigidity.second_maximal_of_three_remaining
/-- info: 'Minerva.Experiments.CutLogic.H4Rigidity.second_profile_of_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Rigidity.second_profile_of_three
/-- info: 'Minerva.Experiments.CutLogic.H4Rigidity.first_carrier_eq_of_unique_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H4Rigidity.first_carrier_eq_of_unique_unit
