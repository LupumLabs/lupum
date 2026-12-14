import Minerva.Experiments.CutLogic.EndpointBlocks

/-!
# Enabled capacity of a bowtie future

From a maximal representative of the base fibre, any lift of a target cover
retains a distinct enabled event for every sibling. For a maximal representative
of the five-world bowtie base, two events witnessing the middle worlds and any
third enabled event exhaust the remaining carrier. The equality case identifies
the colours of the three source coatoms. Two bowtie children sharing their
middle layer give an upper bound of four at a maximal parent representative.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing

universe u v

variable {α : Type u} [DecidableEq α] {A : Family α}
variable {V : Type v} [PartialOrder V]

/-- A five-world bowtie above `q`, with all four edges from its middle layer
to its maximal layer. Worlds outside this future are unrestricted. -/
structure BowtieAt (q : V) where
  middle : Bool → V
  peak : Bool → V
  middle_inj : Function.Injective middle
  peak_inj : Function.Injective peak
  cover : ∀ i, q ⋖ middle i
  below : ∀ i j, middle i ≤ peak j
  maximal : ∀ i, IsMax (peak i)
  exhaustive : ∀ y, q < y → (∃ i, y = middle i) ∨ ∃ i, y = peak i

private theorem cover_eq_of_le {q a b : V} (ha : q ⋖ a) (hb : q ⋖ b) (ab : a ≤ b) :
    a = b :=
  (hb.eq_or_eq ha.le ab).resolve_left ha.ne.symm

private theorem bool_complement_ne (i : Bool) : (!i) ≠ i := by cases i <;> decide

private theorem BowtieAt.peak_of_joint {q y : V} (B : BowtieAt q)
    (h : ∀ i, B.middle i ≤ y) : ∃ i, y = B.peak i := by
  rcases B.exhaustive y ((B.cover false).lt.trans_le (h false)) with ⟨i, rfl⟩ | hit
  · exact False.elim (bool_complement_ne i (B.middle_inj
      (cover_eq_of_le (B.cover (!i)) (B.cover i) (h (!i)))))
  · exact hit

private theorem BowtieAt.not_peak_le_other {q : V} (B : BowtieAt q) (i : Bool) :
    ¬B.peak i ≤ B.peak (!i) := fun h =>
  bool_complement_ne i (B.peak_inj (le_antisymm (B.maximal i h) h))

private theorem BowtieAt.middle_of_two_peaks {q y : V} (B : BowtieAt q) (strict : q < y)
    (i : Bool) (left : y ≤ B.peak i) (right : y ≤ B.peak (!i)) :
    ∃ b, y = B.middle b := by
  rcases B.exhaustive y strict with hit | ⟨j, rfl⟩
  · exact hit
  · have same := le_antisymm left (B.maximal j left)
    exact False.elim (B.not_peak_le_other i (same ▸ right))

/-- Each enabled event of a maximal base representative survives in at least
one of any two distinct target-cover lifts. -/
theorem enabled_subset_of_two_covers {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    {X Y Z : FeasiblePunctured A} (last : MaximalFiber f X) (XY : X ≤ Y) (XZ : X ≤ Z)
    (cy : f X ⋖ f Y) (cz : f X ⋖ f Z) (diff : f Y ≠ f Z) :
    enabled A X.1 ⊆ enabled A Y.1 ∪ enabled A Z.1 := by
  intro e he
  by_cases inY : e ∈ Y.1
  · apply Finset.mem_union_right
    apply mem_enabled_of_le anti XZ Z.2.1 he
    intro inZ
    have sub : insert e X.1 ⊆ Y.1 := Finset.insert_subset inY XY
    have proper : insert e X.1 ≠ carrier A := fun eq =>
      Y.2.2 (Finset.Subset.antisymm (feasible_le_carrier ⟨_, Y.2.1⟩)
        (calc carrier A = insert e X.1 := eq.symm
              _ ⊆ Y.1 := sub))
    let U : FeasiblePunctured A := ⟨_, (mem_enabled.mp he).2, proper⟩
    have strict := last.lt_map (show X < U from Finset.ssubset_insert (mem_enabled.mp he).1)
    have eqY := (cy.eq_or_eq strict.le (f.monotone (show U ≤ Y from sub))).resolve_left strict.ne'
    have eqZ := (cz.eq_or_eq strict.le (f.monotone (show U ≤ Z from
      Finset.insert_subset inZ XZ))).resolve_left strict.ne'
    exact diff (eqY.symm.trans eqZ)
  · exact Finset.mem_union_left _ (mem_enabled_of_le anti XY Y.2.1 he inY)

/-- The enabled counts at two distinct cover lifts bound the count at a maximal
parent representative. -/
theorem enabled_card_le_add_of_two_covers {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    {X Y Z : FeasiblePunctured A} (last : MaximalFiber f X) (XY : X ≤ Y) (XZ : X ≤ Z)
    (cy : f X ⋖ f Y) (cz : f X ⋖ f Z) (diff : f Y ≠ f Z) :
    (enabled A X.1).card ≤ (enabled A Y.1).card + (enabled A Z.1).card :=
  (Finset.card_le_card (enabled_subset_of_two_covers anti last XY XZ cy cz diff)).trans
    (Finset.card_union_le _ _)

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

/-- For maximal representatives of the base and both children, the additive
bound is strict if each child has a further cover and those labels differ.
Equality would put the events of these further lifts into opposite branches.
Their feasible pair would lie above both branch labels and below both covers. -/
theorem enabled_card_lt_add_of_distinct_grandchildren {f : FeasiblePunctured A →o V}
    (anti : Antimatroid A) (lifts : UpLift f) {X Y Z : FeasiblePunctured A}
    (last : MaximalFiber f X) (lastY : MaximalFiber f Y) (lastZ : MaximalFiber f Z)
    (XY : X ≤ Y) (XZ : X ≤ Z) (cy : f X ⋖ f Y) (cz : f X ⋖ f Z) (diff : f Y ≠ f Z)
    {v w : V} (yv : f Y ⋖ v) (zw : f Z ⋖ w) (vw : v ≠ w) :
    (enabled A X.1).card < (enabled A Y.1).card + (enabled A Z.1).card := by
  classical
  let S := enabled A X.1
  let T := enabled A Y.1
  let R := enabled A Z.1
  change S.card < T.card + R.card
  by_contra! tight
  have sub : S ⊆ T ∪ R := enabled_subset_of_two_covers anti last XY XZ cy cz diff
  have exactSet := Finset.eq_of_subset_of_card_le sub ((Finset.card_union_le _ _).trans tight)
  have disjoint := Finset.card_union_eq_card_add_card.mp
    (le_antisymm (Finset.card_union_le T R) (tight.trans (Finset.card_le_card sub)))
  obtain ⟨a, fa, pa, liveA, hitA⟩ := lastY.exists_coverLift anti lifts yv
  obtain ⟨b, fb, pb, liveB, hitB⟩ := lastZ.exists_coverLift anti lifts zw
  let Y' : FeasiblePunctured A := ⟨_, fa, pa⟩
  let Z' : FeasiblePunctured A := ⟨_, fb, pb⟩
  have aS : a ∈ S := exactSet ▸ Finset.mem_union_left _ liveA
  have bS : b ∈ S := exactSet ▸ Finset.mem_union_right _ liveB
  have az : a ∈ Z.1 := by
    by_contra absent
    exact Finset.disjoint_left.mp disjoint liveA (mem_enabled_of_le anti XZ Z.2.1 aS absent)
  have by' : b ∈ Y.1 := by
    by_contra absent
    exact Finset.disjoint_right.mp disjoint liveB (mem_enabled_of_le anti XY Y.2.1 bS absent)
  obtain ⟨P, pVal, pHit⟩ := cross_pair_label (L := Y') anti last XY XZ cy cz diff
    aS bS az by' rfl (show f Y ⋖ f Y' from hitA ▸ yv)
  obtain ⟨Q, qVal, qHit⟩ := cross_pair_label (L := Z') anti last XZ XY cz cy diff.symm
    bS aS by' az rfl (show f Z ⋖ f Z' from hitB ▸ zw)
  have same : P = Q := Subtype.ext (by rw [pVal, qVal, Finset.pair_comm])
  exact vw ((pHit.trans hitA).symm.trans ((congrArg f same).trans (qHit.trans hitB)))

/-- From a maximal base representative, every sibling of the lifted target
cover injects into the events enabled at any lift of that cover. -/
theorem sibling_card_le_enabled {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    (lifts : UpLift f) {X Y : FeasiblePunctured A} (last : MaximalFiber f X)
    (XY : X ≤ Y) (child : f X ⋖ f Y) (siblings : Finset V)
    (other : ∀ v ∈ siblings, f X ⋖ v ∧ v ≠ f Y) :
    siblings.card ≤ (enabled A Y.1).card := by
  classical
  have step (v : siblings) := last.exists_coverLift anti lifts (other v.1 v.2).1
  choose e feasible proper active value using step
  let into (v : siblings) : enabled A Y.1 := ⟨e v,
    mem_enabled_of_le anti XY Y.2.1 (active v) fun here => by
      have leY : (⟨insert (e v) X.1, feasible v, proper v⟩ : FeasiblePunctured A) ≤ Y :=
        Finset.insert_subset here XY
      exact (other v.1 v.2).2 (cover_eq_of_le (other v.1 v.2).1 child
        ((value v) ▸ f.monotone leY))⟩
  apply Finset.card_le_card_of_injective (f := into)
  intro a b same
  have ee : e a = e b := congrArg Subtype.val same
  have source : (⟨insert (e a) X.1, feasible a, proper a⟩ : FeasiblePunctured A) =
      ⟨insert (e b) X.1, feasible b, proper b⟩ := Subtype.ext (congrArg (fun a => insert a X.1) ee)
  exact Subtype.ext ((value a).symm.trans ((congrArg f source).trans (value b)))

/-- The two selected middle events both belong to the endpoint block opposite
the image of their pair. -/
private theorem bowtie_middle_endpoints {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    (lifts : UpLift f) {X P : FeasiblePunctured A} (B : BowtieAt (f X))
    (e : Bool → α) (U : Bool → FeasiblePunctured A)
    (valU : ∀ i, (U i).1 = insert (e i) X.1) (label : ∀ i, f (U i) = B.middle i)
    (pairVal : P.1 = X.1 ∪ {e false, e true}) (m : Bool) (pairPeak : f P = B.peak m) :
    ∀ i, e i ∈ endpointBlock f X (B.peak (!m)) := by
  let opp := B.peak (!m)
  have XP : X ≤ P := by change X.1 ⊆ P.1; rw [pairVal]; exact Finset.subset_union_left
  have blockPair {a : α} (ha : a ∈ endpointBlock f X opp) : a ∈ P.1 := by
    by_contra missing
    have sees := (endpointBlock_survives_iff anti lifts XP (B.maximal (!m))).2 ⟨a, ha, missing⟩
    exact B.not_peak_le_other m (pairPeak ▸ sees)
  have endpoints (i : Bool) : e (!i) ∈ endpointBlock f X opp := by
    have XU : X ≤ U i := by change X.1 ⊆ (U i).1; rw [valU]; exact Finset.subset_insert _ _
    obtain ⟨a, member, absent⟩ :=
      (endpointBlock_survives_iff anti lifts XU (B.maximal (!m))).1 (label i ▸ B.below i (!m))
    have pairMem := Finset.mem_union.mp (pairVal ▸ blockPair member)
    have inEnds : a ∈ ({e false, e true} : Finset α) := pairMem.resolve_left fun ax => absent (XU ax)
    have ne : a ≠ e i := fun h => absent (valU i ▸ h ▸ Finset.mem_insert_self _ _)
    have eq : a = e (!i) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at inEnds
      cases i <;> simp_all
    exact eq ▸ member
  intro i
  simpa using endpoints (!i)

/-- At a maximal bowtie base representative, two units lifting opposite middle
worlds and any third enabled event exhaust the residual carrier. -/
theorem bowtie_triple_eq_carrier {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    (lifts : UpLift f) {X : FeasiblePunctured A} (last : MaximalFiber f X)
    (B : BowtieAt (f X)) (e : Bool → α) (U : Bool → FeasiblePunctured A)
    (valU : ∀ i, (U i).1 = insert (e i) X.1) (label : ∀ i, f (U i) = B.middle i)
    (g : α) (active : g ∈ enabled A X.1) (fresh : ∀ i, g ≠ e i) :
    X.1 ∪ {e false, e true, g} = carrier A := by
  classical
  have outside (i : Bool) : e i ∉ X.1 := by
    intro inside
    have same : U i = X := Subtype.ext ((valU i).trans (Finset.insert_eq_of_mem inside))
    exact (B.cover i).ne (same ▸ label i)
  have live (i : Bool) : e i ∈ enabled A X.1 := mem_enabled.mpr ⟨outside i, valU i ▸ (U i).2.1⟩
  have distinct : Function.Injective e := by
    intro i j h
    have eqU : U i = U j := Subtype.ext (by rw [valU, valU, h])
    exact B.middle_inj ((label i).symm.trans ((congrArg f eqU).trans (label j)))
  let T : Finset α := {e false, e true, g}
  have available : T ⊆ enabled A X.1 := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [live false, live true, active]
  by_contra proper
  change X.1 ∪ T ≠ carrier A at proper
  let point (s : Finset α) (hs : s ⊆ T) : FeasiblePunctured A :=
    ⟨X.1 ∪ s, union_mem_of_subset_enabled anti X.2.1 (hs.trans available), fun eq =>
      proper (Finset.Subset.antisymm (feasible_le_carrier
        ⟨_, union_mem_of_subset_enabled anti X.2.1 available⟩)
        (calc carrier A = X.1 ∪ s := eq.symm
              _ ⊆ X.1 ∪ T := Finset.union_subset_union_right hs))⟩
  let pair : Finset α := {e false, e true}
  have inPair (i : Bool) : e i ∈ pair := by cases i <;> simp [pair]
  have pairSub : pair ⊆ T := by simp [pair, T]
  let P := point pair pairSub
  let Z := point T Finset.Subset.rfl
  have XP : X ≤ P := Finset.subset_union_left
  have PZ : P ≤ Z := Finset.union_subset_union_right pairSub
  have UP (i : Bool) : U i ≤ P := by
    change (U i).1 ⊆ X.1 ∪ pair
    rw [valU]
    exact Finset.insert_subset (Finset.mem_union_right _ (inPair i)) Finset.subset_union_left
  obtain ⟨m, pairPeak⟩ := B.peak_of_joint (fun i => label i ▸ f.monotone (UP i))
  have peakZ : f Z = B.peak m :=
    le_antisymm (B.maximal m (pairPeak ▸ f.monotone PZ)) (pairPeak ▸ f.monotone PZ)
  let opp := B.peak (!m)
  have endpoints (i : Bool) : e (!i) ∈ endpointBlock f X opp :=
    bowtie_middle_endpoints anti lifts B e U valU label rfl m pairPeak (!i)
  have inTg : g ∈ T := by simp [T]
  let G := point {g} (Finset.singleton_subset_iff.mpr inTg)
  have XG : X ≤ G := Finset.subset_union_left
  have strict : f X < f G := lt_of_le_of_ne (f.monotone XG) fun eq =>
    (mem_enabled.mp active).1 (last XG eq.symm (Finset.mem_union_right _ (Finset.mem_singleton_self g)))
  have GZ : G ≤ Z := Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr inTg)
  have seesOpp : f G ≤ opp := (endpointBlock_survives_iff anti lifts XG (B.maximal (!m))).2
    ⟨_, endpoints false, by simpa [G, point, outside] using (fresh true).symm⟩
  obtain ⟨b, atG⟩ := B.middle_of_two_peaks strict m (peakZ ▸ f.monotone GZ) seesOpp
  let cross : Finset α := {g, e (!b)}
  have crossSub : cross ⊆ T := Finset.insert_subset inTg
    (Finset.singleton_subset_iff.mpr (pairSub (inPair (!b))))
  let H := point cross crossSub
  have XH : X ≤ H := Finset.subset_union_left
  have GH : G ≤ H := Finset.union_subset_union_right (Finset.singleton_subset_iff.mpr
    (Finset.mem_insert_self _ _))
  have UH : U (!b) ≤ H := by
    change (U (!b)).1 ⊆ X.1 ∪ cross
    rw [valU]
    exact Finset.insert_subset (Finset.mem_union_right _ (by simp [cross])) Finset.subset_union_left
  obtain ⟨j, atH⟩ := B.peak_of_joint (y := f H) (by
    intro i
    by_cases eq : i = b
    · exact eq ▸ atG ▸ f.monotone GH
    · have h : i = !b := by cases b <;> cases i <;> simp_all
      exact h ▸ label (!b) ▸ f.monotone UH)
  have belowM : f H ≤ B.peak m := peakZ ▸ f.monotone (show H ≤ Z from
    Finset.union_subset_union_right crossSub)
  have samePeak : f H = B.peak m := le_antisymm belowM (atH ▸ B.maximal j (atH ▸ belowM))
  have seesBoth : f H ≤ opp := (endpointBlock_survives_iff anti lifts XH (B.maximal (!m))).2
    ⟨e b, by simpa using endpoints (!b), by
      change e b ∉ X.1 ∪ {g, e (!b)}
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rintro (inside | equal | equal)
      · exact outside b inside
      · exact fresh b equal.symm
      · exact bool_complement_ne b (distinct equal.symm)⟩
  exact B.not_peak_le_other m (samePeak ▸ seesBoth)

/-- At capacity three a bowtie residual is a full Boolean cube. The two
middle units determine one coatom colour, and the third the opposite colour. -/
structure BowtieProfile {f : FeasiblePunctured A →o V} {X : FeasiblePunctured A}
    (B : BowtieAt (f X)) where
  event : Bool → α
  extra : α
  injective : Function.Injective event
  fresh : ∀ i, extra ≠ event i
  active : enabled A X.1 = {event false, event true, extra}
  full : X.1 ∪ {event false, event true, extra} = carrier A
  unit : Bool → FeasiblePunctured A
  unit_val : ∀ i, (unit i).1 = insert (event i) X.1
  unit_label : ∀ i, f (unit i) = B.middle i
  colour : Bool
  middle_endpoint : ∀ i, event i ∈ endpointBlock f X (B.peak colour)
  extra_endpoint : extra ∈ endpointBlock f X (B.peak (!colour))

/-- The coatom-colour profile at a maximal bowtie base with three enabled events. -/
theorem exists_bowtieProfile {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    (lifts : UpLift f) {X : FeasiblePunctured A} (last : MaximalFiber f X)
    (B : BowtieAt (f X)) (three : (enabled A X.1).card = 3) : Nonempty (BowtieProfile B) := by
  classical
  choose e feasible proper live hit using fun i => last.exists_coverLift anti lifts (B.cover i)
  let U (i : Bool) : FeasiblePunctured A := ⟨insert (e i) X.1, feasible i, proper i⟩
  have inj : Function.Injective e := by
    intro i j h
    have eqU : U i = U j := Subtype.ext (congrArg (fun a => insert a X.1) h)
    exact B.middle_inj ((hit i).symm.trans ((congrArg f eqU).trans (hit j)))
  let pair : Finset α := {e false, e true}
  have two : pair.card = 2 := by simp [pair, inj.ne Bool.false_ne_true]
  obtain ⟨g, active, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show pair.card < (enabled A X.1).card by omega)
  have fresh (i : Bool) : g ≠ e i := fun h => missing (h ▸ (by cases i <;> simp [pair]))
  let trio : Finset α := {e false, e true, g}
  have liveSet : trio ⊆ enabled A X.1 := Finset.insert_subset (live false)
    (Finset.insert_subset (live true) (Finset.singleton_subset_iff.mpr active))
  have size : trio.card = 3 := by simp [trio, inj.ne Bool.false_ne_true, (fresh false).symm,
    (fresh true).symm]
  have full := bowtie_triple_eq_carrier anti lifts last B e U (fun _ => rfl) hit g active fresh
  have gCarrier := (Finset.mem_filter.mp active).1
  have pairSub : pair ⊆ enabled A X.1 :=
    Finset.insert_subset (live false) (Finset.singleton_subset_iff.mpr (live true))
  let P : FeasiblePunctured A := ⟨X.1 ∪ pair, union_mem_of_subset_enabled anti X.2.1 pairSub,
    fun eq => ((Finset.mem_union.mp (show g ∈ X.1 ∪ pair by rw [eq]; exact gCarrier)).elim (mem_enabled.mp active).1 missing)⟩
  have below (i : Bool) : U i ≤ P := Finset.insert_subset
    (Finset.mem_union_right _ (by cases i <;> simp [pair])) Finset.subset_union_left
  obtain ⟨m, label⟩ := B.peak_of_joint (fun i => hit i ▸ f.monotone (below i))
  refine ⟨⟨e, g, inj, fresh, (Finset.eq_of_subset_of_card_le liveSet (by omega)).symm, full,
    U, fun _ => rfl, hit, !m, bowtie_middle_endpoints anti lifts B e U (fun _ => rfl)
      hit rfl m label, ?_⟩⟩
  have erased : P.1 = (carrier A).erase g := by
    have pairErase : X.1 ∪ pair = (X.1 ∪ {e false, e true, g}).erase g := by
      ext a
      simp only [pair, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      grind [mem_enabled.mp active, fresh false, fresh true]
    exact pairErase.trans (congrArg (fun s => Finset.erase s g) full)
  simpa only [Bool.not_not] using
    (show g ∈ endpointBlock f X (B.peak m) from ⟨gCarrier, (mem_enabled.mp active).1, P, erased, label⟩)

/-- A maximal base representative of the five-world bowtie enables at most
three events in any finite antimatroid source. -/
theorem bowtie_enabled_le_three {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    (lifts : UpLift f) {X : FeasiblePunctured A} (last : MaximalFiber f X)
    (B : BowtieAt (f X)) : (enabled A X.1).card ≤ 3 := by
  classical
  choose e feasible proper live label using fun i => last.exists_coverLift anti lifts (B.cover i)
  let U (i : Bool) : FeasiblePunctured A := ⟨insert (e i) X.1, feasible i, proper i⟩
  by_cases third : ∃ g ∈ enabled A X.1, ∀ i, g ≠ e i
  · obtain ⟨g, active, fresh⟩ := third
    have full := bowtie_triple_eq_carrier anti lifts last B e U (fun _ => rfl) label g active fresh
    have sub : enabled A X.1 ⊆ {e false, e true, g} := by
      intro a ha
      have info := mem_enabled.mp ha
      have inside := feasible_le_carrier ⟨_, info.2⟩ (Finset.mem_insert_self a X.1)
      rw [← full] at inside
      exact (Finset.mem_union.mp inside).resolve_left info.1
    exact (Finset.card_le_card sub).trans (by
      have first := Finset.card_insert_le (e false) {e true, g}
      have second := Finset.card_insert_le (e true) {g}
      simp only [Finset.card_singleton] at second
      omega)
  · have sub : enabled A X.1 ⊆ {e false, e true} := by
      intro a ha
      by_contra missing
      apply third
      exact ⟨a, ha, fun i eq => missing (eq ▸ (by cases i <;> simp))⟩
    exact (Finset.card_le_card sub).trans (by
      have h := Finset.card_insert_le (e false) {e true}
      simp only [Finset.card_singleton] at h
      omega)

/-- Two bowtie children force at most five enabled events at a maximal parent
representative, even when their upper layers differ. -/
theorem enabled_card_le_five_of_bowtie_children {f : FeasiblePunctured A →o V}
    (anti : Antimatroid A) (lifts : UpLift f) {X : FeasiblePunctured A} (last : MaximalFiber f X)
    {c d : V} (cy : f X ⋖ c) (cz : f X ⋖ d) (diff : c ≠ d)
    (B : BowtieAt c) (D : BowtieAt d) : (enabled A X.1).card ≤ 5 := by
  obtain ⟨y, Xy, fy⟩ := lifts cy.le
  obtain ⟨z, Xz, fz⟩ := lifts cz.le
  obtain ⟨Y, yY, fY, lastY⟩ := exists_le_maximalFiber f y
  obtain ⟨Z, zZ, fZ, lastZ⟩ := exists_le_maximalFiber f z
  have Yc := fY.trans fy
  have Zd := fZ.trans fz
  obtain ⟨i, split⟩ : ∃ i, B.middle false ≠ D.middle i := by
    by_cases h : B.middle false = D.middle false
    · exact ⟨true, fun h' => Bool.false_ne_true (D.middle_inj (h.symm.trans h'))⟩
    · exact ⟨false, h⟩
  have strict := enabled_card_lt_add_of_distinct_grandchildren anti lifts last lastY lastZ
    (Xy.trans yY) (Xz.trans zZ) (Yc ▸ cy) (Zd ▸ cz) (Yc ▸ Zd ▸ diff)
    (Yc ▸ B.cover false) (Zd ▸ D.cover i) split
  have capY := bowtie_enabled_le_three anti lifts lastY (Yc ▸ B)
  have capZ := bowtie_enabled_le_three anti lifts lastZ (Zd ▸ D)
  omega

/-- Five root events covered by two three-event child sets leave room for
one repeated event. If the two off-diagonal pairs cannot be private root
events, this repeated event has the same middle index at both children. -/
private theorem common_middle_of_five (S T R : Finset α) (five : S.card = 5)
    (threeT : T.card = 3) (threeR : R.card = 3) (sub : S ⊆ T ∪ R)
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

private theorem BowtieProfile.mid_active {f : FeasiblePunctured A →o V} {Y : FeasiblePunctured A}
    {B : BowtieAt (f Y)} (p : BowtieProfile B) (i : Bool) : p.event i ∈ enabled A Y.1 := by
  rw [p.active]
  cases i <;> simp

private theorem BowtieProfile.extra_active {f : FeasiblePunctured A →o V} {Y : FeasiblePunctured A}
    {B : BowtieAt (f Y)} (p : BowtieProfile B) : p.extra ∈ enabled A Y.1 := by
  rw [p.active]; simp

private theorem le_endpoint_of_omits {f : FeasiblePunctured A →o V} {Y H : FeasiblePunctured A}
    {e : α} {m : V} (ep : e ∈ endpointBlock f Y m) (omits : e ∉ H.1) : f H ≤ m := by
  obtain ⟨_, _, M, valM, hit⟩ := ep
  have below : H ≤ M := by
    change H.1 ⊆ M.1
    change M.1 = _ at valM
    rw [valM]
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun eq => omits (eq ▸ ha), feasible_le_carrier ⟨_, H.2.1⟩ ha⟩
  exact hit ▸ f.monotone below

private theorem same_endpoint_colour {f : FeasiblePunctured A →o V} {Y Z : FeasiblePunctured A}
    {e : α} {m n : V} (em : e ∈ endpointBlock f Y m) (en : e ∈ endpointBlock f Z n) : m = n := by
  obtain ⟨_, _, M, valM, hitM⟩ := em
  obtain ⟨_, _, N, valN, hitN⟩ := en
  have eq : M = N := Subtype.ext (valM.trans valN.symm)
  exact hitM.symm.trans ((congrArg f eq).trans hitN)

/-- The final obstruction at five, oriented toward a child which does not see
the common root unit below it. Two pairs get opposite middle labels. Their
union omits two events with opposite coatom colours. -/
private theorem impossible_matched_profile {f : FeasiblePunctured A →o V} (anti : Antimatroid A)
    {X Y Z G : FeasiblePunctured A} (last : MaximalFiber f X) (XY : X ≤ Y) (XZ : X ≤ Z)
    (cy : f X ⋖ f Y) (cz : f X ⋖ f Z) (diff : f Y ≠ f Z)
    {B : BowtieAt (f Y)} {D : BowtieAt (f Z)} (p : BowtieProfile B) (d : BowtieProfile D)
    (mid : ∀ i, B.middle i = D.middle i) (k : Bool) (shared : p.event k = d.event k)
    (inter : enabled A Y.1 ∩ enabled A Z.1 = {p.event k})
    (root : enabled A X.1 = enabled A Y.1 ∪ enabled A Z.1)
    (valG : G.1 = insert (p.event k) X.1) (notY : ¬f G ≤ f Y) : False := by
  let h := p.event k
  let u := p.event (!k)
  let a := d.event (!k)
  let b := p.extra
  let v := d.extra
  have fromY {e : α} (he : e ∈ enabled A Y.1) : e ∈ enabled A X.1 := root ▸ Finset.mem_union_left _ he
  have fromZ {e : α} (he : e ∈ enabled A Z.1) : e ∈ enabled A X.1 := root ▸ Finset.mem_union_right _ he
  have overlap {e : α} (ey : e ∈ enabled A Y.1) (ez : e ∈ enabled A Z.1) : e = h :=
    Finset.mem_singleton.mp (inter ▸ (Finset.mem_inter.mpr ⟨ey, ez⟩ : e ∈ _ ∩ _))
  have uh : u ≠ h := p.injective.ne (bool_complement_ne k)
  have ah : a ≠ h := by rw [show h = d.event k from shared]; exact d.injective.ne (bool_complement_ne k)
  have bh : b ≠ h := p.fresh k
  have vh : v ≠ h := by rw [show h = d.event k from shared]; exact d.fresh k
  have yPrivate {e : α} (he : e ∈ enabled A Y.1) (ne : e ≠ h) : e ∈ Z.1 := by
    by_contra absent
    exact ne (overlap he (mem_enabled_of_le anti XZ Z.2.1 (fromY he) absent))
  have zPrivate {e : α} (he : e ∈ enabled A Z.1) (ne : e ≠ h) : e ∈ Y.1 := by
    by_contra absent
    exact ne (overlap (mem_enabled_of_le anti XY Y.2.1 (fromZ he) absent) he)
  have aY : a ∈ Y.1 := zPrivate (d.mid_active _) ah
  have bZ : b ∈ Z.1 := yPrivate p.extra_active bh
  have aS := fromZ (d.mid_active (!k))
  have bS := fromY p.extra_active
  have subP : X.1 ∪ {h, a} ⊆ (p.unit k).1 := by
    rw [p.unit_val]
    exact Finset.union_subset ((show X.1 ⊆ Y.1 from XY).trans (Finset.subset_insert _ _))
      (Finset.insert_subset (Finset.mem_insert_self _ _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem aY)))
  let P : FeasiblePunctured A := ⟨_, union_mem_of_subset_enabled anti X.2.1
    (Finset.insert_subset (fromY (p.mid_active k)) (Finset.singleton_subset_iff.mpr aS)),
    proper_of_subset_world (Y := p.unit k) subP⟩
  have yP := cover_le_of_shared_event last XY (show X ≤ P from Finset.subset_union_left)
    cy aS aY (Finset.mem_union_right _ (by simp))
  have GP : G ≤ P := by
    change G.1 ⊆ X.1 ∪ {h, a}
    rw [valG]
    exact Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) Finset.subset_union_left
  have pHit := ((B.cover k).eq_or_eq yP (p.unit_label k ▸ f.monotone
    (show P ≤ p.unit k from subP))).resolve_left (fun eq => notY (eq ▸ f.monotone GP))
  obtain ⟨Q, qVal, qImage⟩ := cross_pair_label anti last XZ XY cz cy diff.symm aS bS aY bZ
    (d.unit_val (!k)) (d.unit_label (!k) ▸ D.cover (!k))
  have qHit := qImage.trans ((d.unit_label (!k)).trans (mid (!k)).symm)
  have ua : u ≠ a := fun eq => uh (overlap (p.mid_active _) (eq ▸ d.mid_active _))
  have vb : v ≠ b := fun eq => vh (overlap (eq ▸ p.extra_active) d.extra_active)
  have omitU : u ∉ P.1 ∪ Q.1 := by
    change u ∉ (X.1 ∪ {h, a}) ∪ Q.1
    rw [qVal]
    simp [u, a, h, (mem_enabled.mp (fromY (p.mid_active (!k)))).1, uh, ua, (p.fresh (!k)).symm]
  have omitV : v ∉ P.1 ∪ Q.1 := by
    change v ∉ (X.1 ∪ {h, a}) ∪ Q.1
    rw [qVal]
    simp [v, a, b, h, (mem_enabled.mp (fromZ d.extra_active)).1, vh, d.fresh (!k), vb]
  let H : FeasiblePunctured A := ⟨P.1 ∪ Q.1, anti.2 _ P.2.1 _ Q.2.1,
    fun eq => omitU (by rw [eq]; exact (p.middle_endpoint (!k)).1)⟩
  have hAbove (i : Bool) : B.middle i ≤ f H := by
    by_cases eq : i = k
    · exact eq ▸ pHit ▸ f.monotone (show P ≤ H from Finset.subset_union_left)
    · have eq' : i = !k := by cases i <;> cases k <;> simp_all
      exact eq' ▸ qHit ▸ f.monotone (show Q ≤ H from Finset.subset_union_right)
  obtain ⟨j, hit⟩ := B.peak_of_joint hAbove
  have maxH : IsMax (f H) := hit ▸ B.maximal j
  have uPeak := le_endpoint_of_omits (p.middle_endpoint (!k)) (show u ∉ H.1 from omitU)
  have vPeak := le_endpoint_of_omits d.extra_endpoint (show v ∉ H.1 from omitV)
  have common := same_endpoint_colour (p.middle_endpoint k) (shared ▸ d.middle_endpoint k)
  exact D.not_peak_le_other d.colour (common ▸ (maxH uPeak).trans vPeak)

/-- If the two bowtie children share their middle layer, at most four events
are enabled at a maximal representative of their parent. No restriction on
the size of the source or on the other futures of the parent is needed. -/
theorem enabled_card_le_four_of_aligned_bowties {f : FeasiblePunctured A →o V}
    (anti : Antimatroid A) (lifts : UpLift f) {X : FeasiblePunctured A} (last : MaximalFiber f X)
    {c d : V} (cy : f X ⋖ c) (cz : f X ⋖ d) (diff : c ≠ d)
    (B : BowtieAt c) (D : BowtieAt d) (middle : ∀ i, B.middle i = D.middle i) :
    (enabled A X.1).card ≤ 4 := by
  classical
  obtain ⟨y, Xy, fy⟩ := lifts cy.le
  obtain ⟨z, Xz, fz⟩ := lifts cz.le
  obtain ⟨Y, yY, fY, lastY⟩ := exists_le_maximalFiber f y
  obtain ⟨Z, zZ, fZ, lastZ⟩ := exists_le_maximalFiber f z
  have Yc := fY.trans fy
  have Zd := fZ.trans fz
  clear fy fz fY fZ
  subst c d
  have XY := Xy.trans yY
  have XZ := Xz.trans zZ
  have neq (i : Bool) : B.middle i ≠ D.middle (!i) :=
    fun h => bool_complement_ne i (D.middle_inj ((middle i).symm.trans h).symm)
  have strict := enabled_card_lt_add_of_distinct_grandchildren anti lifts last lastY lastZ
    XY XZ cy cz diff (B.cover false) (D.cover true) (neq false)
  have capY := bowtie_enabled_le_three anti lifts lastY B
  have capZ := bowtie_enabled_le_three anti lifts lastZ D
  by_contra! big
  have five : (enabled A X.1).card = 5 := by omega
  obtain ⟨p⟩ := exists_bowtieProfile anti lifts lastY B (by omega)
  obtain ⟨t⟩ := exists_bowtieProfile anti lifts lastZ D (by omega)
  have clash (i : Bool) (aS : p.event i ∈ enabled A X.1) (bS : t.event (!i) ∈ enabled A X.1)
      (outZ : p.event i ∉ enabled A Z.1) (outY : t.event (!i) ∉ enabled A Y.1) : False := by
    have az : p.event i ∈ Z.1 := by
      by_contra absent
      exact outZ (mem_enabled_of_le anti XZ Z.2.1 aS absent)
    have by' : t.event (!i) ∈ Y.1 := by
      by_contra absent
      exact outY (mem_enabled_of_le anti XY Y.2.1 bS absent)
    obtain ⟨P, valP, hitP⟩ := cross_pair_label anti last XY XZ cy cz diff aS bS az by'
      (p.unit_val i) (p.unit_label i ▸ B.cover i)
    obtain ⟨Q, valQ, hitQ⟩ := cross_pair_label anti last XZ XY cz cy diff.symm bS aS by' az
      (t.unit_val (!i)) (t.unit_label (!i) ▸ D.cover (!i))
    have same : P = Q := Subtype.ext (by rw [valP, valQ, Finset.pair_comm])
    exact neq i ((hitP.trans (p.unit_label i)).symm.trans
      ((congrArg f same).trans (hitQ.trans (t.unit_label (!i)))))
  obtain ⟨k, shared, inter, root⟩ := common_middle_of_five _ _ _ five (by omega) (by omega)
    (enabled_subset_of_two_covers anti last XY XZ cy cz diff)
    ⟨p.event, p.injective⟩ ⟨t.event, t.injective⟩ p.mid_active t.mid_active clash
  change p.event k = t.event k at shared
  change enabled A Y.1 ∩ enabled A Z.1 = {p.event k} at inter
  have hS : p.event k ∈ enabled A X.1 := root ▸ Finset.mem_union_left _ (p.mid_active k)
  have sub : insert (p.event k) X.1 ⊆ (p.unit k).1 := by
    rw [p.unit_val]
    exact Finset.insert_subset_insert _ XY
  let G : FeasiblePunctured A := ⟨_, (mem_enabled.mp hS).2, proper_of_subset_world (Y := p.unit k) sub⟩
  have strictG := last.lt_map (show X < G from Finset.ssubset_insert (mem_enabled.mp hS).1)
  by_cases seesY : f G ≤ f Y
  · have notZ : ¬ f G ≤ f Z := fun seesZ => diff
      (((cy.eq_or_eq strictG.le seesY).resolve_left strictG.ne').symm.trans
        ((cz.eq_or_eq strictG.le seesZ).resolve_left strictG.ne'))
    apply impossible_matched_profile anti last XZ XY cz cy diff.symm t p
      (fun i => (middle i).symm) k shared.symm _ _ (show G.1 = _ from congrArg (fun a => insert a X.1) shared) notZ
    · rw [Finset.inter_comm, inter, shared]
    · rwa [Finset.union_comm]
  · exact impossible_matched_profile anti last XY XZ cy cz diff p t middle k shared inter root rfl seesY

/-- More than three siblings beside a bowtie cover already exclude an image. -/
theorem not_isImage_of_bowtie_siblings (anti : Antimatroid A) {r c : V} (child : r ⋖ c)
    (B : BowtieAt c) (siblings : Finset V) (other : ∀ v ∈ siblings, r ⋖ v ∧ v ≠ c)
    (many : 3 < siblings.card) : ¬ IsImage (FeasiblePunctured A) V := by
  rintro ⟨f, lifts, onto⟩
  obtain ⟨x, root⟩ := onto r
  obtain ⟨X, -, fx, last⟩ := exists_le_maximalFiber f x
  have rootX := fx.trans root
  obtain ⟨y, Xy, fy⟩ := lifts (rootX ▸ child.le)
  obtain ⟨Y, yY, fy', lastY⟩ := exists_le_maximalFiber f y
  have childY := fy'.trans fy
  have num := sibling_card_le_enabled anti lifts last (Xy.trans yY)
    (show f X ⋖ f Y by rwa [rootX, childY]) siblings (by simpa [rootX, childY] using other)
  have upper := bowtie_enabled_le_three anti lifts lastY (childY ▸ B)
  omega

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.enabled_subset_of_two_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.enabled_subset_of_two_covers
/-- info: 'Minerva.Experiments.CutLogic.enabled_card_le_add_of_two_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.enabled_card_le_add_of_two_covers
/-- info: 'Minerva.Experiments.CutLogic.sibling_card_le_enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.sibling_card_le_enabled
/-- info: 'Minerva.Experiments.CutLogic.bowtie_triple_eq_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.bowtie_triple_eq_carrier
/-- info: 'Minerva.Experiments.CutLogic.bowtie_enabled_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.bowtie_enabled_le_three
/-- info: 'Minerva.Experiments.CutLogic.not_isImage_of_bowtie_siblings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_of_bowtie_siblings
/-- info: 'Minerva.Experiments.CutLogic.enabled_card_lt_add_of_distinct_grandchildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.enabled_card_lt_add_of_distinct_grandchildren
/-- info: 'Minerva.Experiments.CutLogic.exists_bowtieProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_bowtieProfile
/-- info: 'Minerva.Experiments.CutLogic.enabled_card_le_five_of_bowtie_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.enabled_card_le_five_of_bowtie_children
/-- info: 'Minerva.Experiments.CutLogic.enabled_card_le_four_of_aligned_bowties' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.enabled_card_le_four_of_aligned_bowties
