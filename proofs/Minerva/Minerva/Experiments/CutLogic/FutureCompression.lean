import Minerva.Experiments.CutLogic.EndpointBlocks
import Mathlib.Data.Finset.Sum

/-!
# Conditional principal-future preservation under event identification

The image of an antimatroid under an event map is again an antimatroid. Its largest
feasible lifts define a monotone map on punctured families. Saturated witnesses for
nonmaximal targets and singleton coatom omissions for maximal targets preserve back.
-/

namespace Minerva.Experiments.CutLogic.FutureCompression

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing

variable {α β V : Type*} [DecidableEq α] [DecidableEq β] {A : Family α}
variable {π : α → β}

/-- The quotient keeps all feasible images, including the image of the carrier. -/
def eventImage (π : α → β) (A : Family α) : Family β := A.image (Finset.image π)

omit [DecidableEq α] in
theorem mem_eventImage {I : Finset β} :
    I ∈ eventImage π A ↔ ∃ X ∈ A, X.image π = I :=
  Finset.mem_image

omit [DecidableEq α] in
theorem eventImage_rooted (root : Rooted A) : Rooted (eventImage π A) :=
  mem_eventImage.mpr ⟨∅, root, Finset.image_empty π⟩

theorem carrier_eventImage : carrier (eventImage π A) = (carrier A).image π := by
  ext b
  constructor
  · intro hb
    obtain ⟨I, hI, bI⟩ := mem_carrier.mp hb
    obtain ⟨X, hX, rfl⟩ := mem_eventImage.mp hI
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp bI
    exact Finset.mem_image_of_mem π (mem_carrier.mpr ⟨X, hX, ha⟩)
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨X, hX, aX⟩ := mem_carrier.mp ha
    exact mem_carrier.mpr ⟨X.image π, mem_eventImage.mpr ⟨X, hX, rfl⟩,
      Finset.mem_image_of_mem π aX⟩

theorem eventImage_antimatroid (anti : Antimatroid A) : Antimatroid (eventImage π A) := by
  constructor
  · intro I hI nonempty
    obtain ⟨X, hX, imageX⟩ := mem_eventImage.mp hI
    obtain ⟨Y, _, imageY, least⟩ :=
      Finite.exists_le_minimal (p := fun Y : Feasible A => Y.val.image π = I)
        (a := ⟨X, hX⟩) imageX
    have nonemptyY : Y.val ≠ ∅ := fun empty => nonempty (by simpa [empty] using imageY.symm)
    obtain ⟨a, aY, feasible⟩ := anti.1 _ Y.2 nonemptyY
    have added : insert (π a) ((Y.val.erase a).image π) = I := by
      rw [← Finset.image_insert, Finset.insert_erase aY, imageY]
    have absent : π a ∉ (Y.val.erase a).image π := by
      intro present
      have same : (Y.val.erase a).image π = I := (Finset.insert_eq_of_mem present).symm.trans added
      exact Finset.notMem_erase a _ ((least (y := ⟨_, feasible⟩) same
        (Finset.erase_subset a Y.val)) aY)
    refine ⟨π a, added ▸ Finset.mem_insert_self _ _, mem_eventImage.mpr ⟨_, feasible, ?_⟩⟩
    rw [← added, Finset.erase_insert absent]
  · intro I hI J hJ
    obtain ⟨X, hX, rfl⟩ := mem_eventImage.mp hI
    obtain ⟨Y, hY, rfl⟩ := mem_eventImage.mp hJ
    exact mem_eventImage.mpr ⟨X ∪ Y, anti.2 X hX Y hY, Finset.image_union _ _⟩

/-- The union of all old feasible cuts whose image is contained in the new cut. -/
def largestLift (π : α → β) (A : Family α) (I : Finset β) : Finset α :=
  carrier (A.filter fun X => X.image π ⊆ I)

theorem subset_largestLift {I : Finset β} {X : Finset α} (hX : X ∈ A)
    (below : X.image π ⊆ I) : X ⊆ largestLift π A I :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hX, below⟩)

theorem largestLift_mono : Monotone (largestLift π A) := by
  intro I J IJ a ha
  obtain ⟨X, hX, member⟩ := mem_carrier.mp ha
  obtain ⟨feasible, below⟩ := Finset.mem_filter.mp hX
  exact subset_largestLift feasible (below.trans IJ) member

theorem largestLift_le_carrier {I : Finset β} : largestLift π A I ⊆ carrier A := by
  intro a ha
  obtain ⟨X, hX, member⟩ := mem_carrier.mp ha
  exact mem_carrier.mpr ⟨X, (Finset.mem_filter.mp hX).1, member⟩

theorem image_largestLift_subset {I : Finset β} : (largestLift π A I).image π ⊆ I := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨X, hX, member⟩ := mem_carrier.mp ha
  exact (Finset.mem_filter.mp hX).2 (Finset.mem_image_of_mem π member)

theorem image_largestLift_eq {I : Finset β} (hI : I ∈ eventImage π A) :
    (largestLift π A I).image π = I := by
  obtain ⟨X, hX, same⟩ := mem_eventImage.mp hI
  have above := Finset.image_subset_image (f := π) (subset_largestLift hX same.le)
  exact Finset.Subset.antisymm image_largestLift_subset (same ▸ above)

theorem largestLift_mem (closed : UnionClosed A) {I : Finset β} (hI : I ∈ eventImage π A) :
    largestLift π A I ∈ A := by
  obtain ⟨X, hX, same⟩ := mem_eventImage.mp hI
  have filtered : UnionClosed (A.filter fun F => F.image π ⊆ I) := by
    intro Y hY Z hZ
    obtain ⟨hY, subY⟩ := Finset.mem_filter.mp hY
    obtain ⟨hZ, subZ⟩ := Finset.mem_filter.mp hZ
    exact Finset.mem_filter.mpr ⟨closed _ hY _ hZ, by
      rw [Finset.image_union]
      exact Finset.union_subset subY subZ⟩
  exact (Finset.mem_filter.mp
    (carrier_mem filtered ⟨X, Finset.mem_filter.mpr ⟨hX, same.le⟩⟩)).1

/-- A proper image cut lifts to a proper old cut. -/
def largestLiftHom (π : α → β) (closed : UnionClosed A) :
    FeasiblePunctured (eventImage π A) →o FeasiblePunctured A where
  toFun I := ⟨largestLift π A I.val, largestLift_mem closed I.2.1, fun full =>
    I.2.2 ((image_largestLift_eq I.2.1).symm.trans
      ((congrArg (Finset.image π) full).trans carrier_eventImage.symm))⟩
  monotone' := fun _ _ h => largestLift_mono h

variable [PartialOrder V]

/-- The induced label of a proper image cut is the label of its largest lift. -/
def compressedMap (π : α → β) (closed : UnionClosed A) (f : FeasiblePunctured A →o V) :
    FeasiblePunctured (eventImage π A) →o V :=
  f.comp (largestLiftHom π closed)

/-- A cut contains every active event in any class it meets. -/
def ClassSaturated (π : α → β) (A : Family α) (X : Finset α) : Prop :=
  ∀ ⦃a⦄, a ∈ carrier A → π a ∈ X.image π → a ∈ X

/-- Any active event in the class of `a` equals `a`. -/
def SingletonClass (π : α → β) (A : Family α) (a : α) : Prop :=
  ∀ ⦃b⦄, b ∈ carrier A → π b = π a → b = a

theorem largestLift_image_eq_of_saturated {X : Finset α} (hX : X ∈ A)
    (saturated : ClassSaturated π A X) : largestLift π A (X.image π) = X :=
  Finset.Subset.antisymm
    (fun _ ha => saturated (largestLift_le_carrier ha)
      (image_largestLift_subset (Finset.mem_image_of_mem π ha)))
    (subset_largestLift hX (Finset.Subset.refl _))

theorem proper_image_of_saturated (X : FeasiblePunctured A)
    (saturated : ClassSaturated π A X.val) : X.val.image π ≠ carrier (eventImage π A) := by
  intro same
  exact X.2.2 (Finset.Subset.antisymm (feasible_le_carrier ⟨X.val, X.2.1⟩)
    (fun a ha => saturated ha (by rw [same, carrier_eventImage]; exact Finset.mem_image_of_mem π ha)))

theorem saturated_erase_of_singleton {a : α} (singleton : SingletonClass π A a) :
    ClassSaturated π A ((carrier A).erase a) := by
  intro b bCarrier imageB
  obtain ⟨d, hd, same⟩ := Finset.mem_image.mp imageB
  refine Finset.mem_erase.mpr ⟨?_, bCarrier⟩
  rintro rfl
  exact (Finset.mem_erase.mp hd).1 (singleton (Finset.mem_of_mem_erase hd) same)

/-- An old cut projects only when its image omits a class. -/
def projectCut (X : FeasiblePunctured A)
    (proper : X.val.image π ≠ carrier (eventImage π A)) :
    FeasiblePunctured (eventImage π A) :=
  ⟨X.val.image π, mem_eventImage.mpr ⟨X.val, X.2.1, rfl⟩, proper⟩

private theorem self_le_lift_projected (closed : UnionClosed A) (X : FeasiblePunctured A)
    (proper : X.val.image π ≠ carrier (eventImage π A)) :
    X ≤ largestLiftHom π closed (projectCut X proper) :=
  subset_largestLift X.2.1 (Finset.Subset.refl _)

private theorem lift_projected_eq (closed : UnionClosed A) (X : FeasiblePunctured A)
    (saturated : ClassSaturated π A X.val) :
    largestLiftHom π closed (projectCut X (proper_image_of_saturated X saturated)) = X :=
  Subtype.ext (largestLift_image_eq_of_saturated X.2.1 saturated)

/-- A saturated extension gives a proper image witness above the specified image cut. -/
theorem lift_of_saturated_extension (closed : UnionClosed A) (f : FeasiblePunctured A →o V)
    (I : FeasiblePunctured (eventImage π A)) {X : FeasiblePunctured A} {q : V}
    (above : largestLiftHom π closed I ≤ X) (hit : f X = q)
    (saturated : ClassSaturated π A X.val) :
    ∃ J : FeasiblePunctured (eventImage π A), I ≤ J ∧ compressedMap π closed f J = q := by
  refine ⟨projectCut X (proper_image_of_saturated X saturated), ?_, ?_⟩
  · change I.val ⊆ X.val.image π
    rw [← image_largestLift_eq I.2.1]
    exact Finset.image_subset_image above
  · change f (largestLiftHom π closed (projectCut X _)) = q
    rw [lift_projected_eq closed X saturated, hit]

/-- A singleton event in the endpoint block supplies a proper image coatom. -/
theorem lift_of_peak_sentinel (closed : UnionClosed A) (f : FeasiblePunctured A →o V)
    (I : FeasiblePunctured (eventImage π A)) {q : V} {a : α}
    (sentinel : a ∈ endpointBlock f (largestLiftHom π closed I) q)
    (singleton : SingletonClass π A a) :
    ∃ J : FeasiblePunctured (eventImage π A), I ≤ J ∧ compressedMap π closed f J = q := by
  obtain ⟨_, absent, X, erase, hit⟩ := sentinel
  change a ∉ (largestLiftHom π closed I).val at absent
  change X.val = (carrier A).erase a at erase
  refine lift_of_saturated_extension closed f I (X := X) (q := q) ?_ hit ?_
  · change (largestLiftHom π closed I).val ⊆ X.val
    rw [erase]
    exact fun _ he => Finset.mem_erase.mpr ⟨fun eq => absent (eq ▸ he),
      feasible_le_carrier ⟨_, (largestLiftHom π closed I).2.1⟩ he⟩
  · rw [erase]
    exact saturated_erase_of_singleton singleton

/-- A finite target has full back as soon as each target cover has a lift. -/
theorem upLift_of_cover_lifts {W : Type*} [Preorder W] [Finite V] {g : W →o V}
    (covers : ∀ ⦃I : W⦄ ⦃q : V⦄, g I ⋖ q → ∃ J, I ≤ J ∧ g J = q) :
    UpLift g := by
  have all : ∀ p : V, ∀ ⦃I : W⦄ ⦃q : V⦄, g I = p → p ≤ q → ∃ J, I ≤ J ∧ g J = q := by
    intro p
    induction p using (wellFounded_gt (α := V)).induction with
    | h p ih =>
      intro I q eq below
      rcases below.eq_or_lt with rfl | strict
      · exact ⟨I, le_rfl, eq⟩
      · obtain ⟨r, cover, rq⟩ := exists_covBy_le_of_lt strict
        obtain ⟨J, hIJ, hit⟩ := covers (eq ▸ cover)
        obtain ⟨K, hJK, goal⟩ := ih r cover.lt hit rq
        exact ⟨K, hIJ.trans hJK, goal⟩
  exact fun {I q} below => all (g I) rfl below

/-- Selected witnesses suffice if they meet every cover obligation at the largest lifts. -/
theorem upLift_of_selected_witnesses [Finite V] (closed : UnionClosed A)
    (f : FeasiblePunctured A →o V)
    (nonpeak : ∀ (I : FeasiblePunctured (eventImage π A)) {q : V},
      compressedMap π closed f I ⋖ q → ¬ IsMax q →
        ∃ X : FeasiblePunctured A, largestLiftHom π closed I ≤ X ∧
          f X = q ∧ ClassSaturated π A X.val)
    (peak : ∀ (I : FeasiblePunctured (eventImage π A)) {q : V},
      compressedMap π closed f I ⋖ q → IsMax q →
        ∃ a ∈ endpointBlock f (largestLiftHom π closed I) q, SingletonClass π A a) :
    UpLift (compressedMap π closed f) := by
  classical
  apply upLift_of_cover_lifts
  intro I q cover
  by_cases maxQ : IsMax q
  · obtain ⟨a, member, singleton⟩ := peak I cover maxQ
    exact lift_of_peak_sentinel closed f I member singleton
  · obtain ⟨X, above, hit, saturated⟩ := nonpeak I cover maxQ
    exact lift_of_saturated_extension closed f I above hit saturated

/-- A sufficient condition on old fibres provides all new cover lifts.
Every maximal representative of a nonmaximal label is saturated. For each peak
cover at an old maximal representative, its endpoint block has a singleton event. -/
theorem cover_lift_of_saturated_fibers_and_peak_sentinels (closed : UnionClosed A)
    {f : FeasiblePunctured A →o V} (lifts : UpLift f)
    (saturated : ∀ X, MaximalFiber f X → ¬ IsMax (f X) → ClassSaturated π A X.val)
    (sentinels : ∀ X q, MaximalFiber f X → f X ⋖ q → IsMax q →
      ∃ a ∈ endpointBlock f X q, SingletonClass π A a)
    {I : FeasiblePunctured (eventImage π A)} {q : V} (cover : compressedMap π closed f I ⋖ q) :
    ∃ J, I ≤ J ∧ compressedMap π closed f J = q := by
  classical
  let C := largestLiftHom π closed I
  change f C ⋖ q at cover
  by_cases maxQ : IsMax q
  · obtain ⟨X, above, same, last⟩ := exists_le_maximalFiber f C
    obtain ⟨a, ⟨member, absent, Y, erase, hit⟩, singleton⟩ :=
      sentinels X q last (same.symm ▸ cover) maxQ
    exact lift_of_peak_sentinel closed f I
      ⟨member, fun ha => absent (above ha), Y, erase, hit⟩ singleton
  · obtain ⟨X, above, hit⟩ := lifts cover.le
    obtain ⟨Y, XY, same, last⟩ := exists_le_maximalFiber f X
    exact lift_of_saturated_extension closed f I (above.trans XY) (same.trans hit)
      (saturated Y last (fun h => maxQ ((same.trans hit) ▸ h)))

theorem upLift_of_saturated_fibers_and_peak_sentinels [Finite V] (closed : UnionClosed A)
    {f : FeasiblePunctured A →o V} (lifts : UpLift f)
    (saturated : ∀ X, MaximalFiber f X → ¬ IsMax (f X) → ClassSaturated π A X.val)
    (sentinels : ∀ X q, MaximalFiber f X → f X ⋖ q → IsMax q →
      ∃ a ∈ endpointBlock f X q, SingletonClass π A a) :
    UpLift (compressedMap π closed f) :=
  upLift_of_cover_lifts fun {_ _} cover =>
    cover_lift_of_saturated_fibers_and_peak_sentinels closed lifts saturated sentinels cover

/-- New-to-old monotonicity and back give exact equality of principal futures. -/
theorem principalFuture_of_upLift {W : Type*} [Preorder W] {g : W →o V} (lifts : UpLift g)
    (I : W) (q : V) : (∃ J, I ≤ J ∧ g J = q) ↔ g I ≤ q :=
  ⟨fun ⟨_, below, hit⟩ => hit ▸ g.monotone below, fun h => lifts h⟩


theorem largestLift_empty : largestLift π A ∅ = ∅ :=
  Finset.image_eq_empty.mp (Finset.Subset.antisymm
    image_largestLift_subset (Finset.empty_subset _))

theorem root_fiber_preserved (closed : UnionClosed A) (f : FeasiblePunctured A →o V) {r : V}
    (oldRoot : ∀ X : FeasiblePunctured A, f X = r ↔ X.val = ∅)
    (I : FeasiblePunctured (eventImage π A)) :
    compressedMap π closed f I = r ↔ I.val = ∅ := by
  change f (largestLiftHom π closed I) = r ↔ I.val = ∅
  rw [oldRoot]
  change largestLift π A I.val = ∅ ↔ I.val = ∅
  constructor
  · intro empty
    simpa [empty] using (image_largestLift_eq I.2.1).symm
  · intro empty
    rw [empty, largestLift_empty]

/-- Only a proper image gives an observed new cut. A nonmaximal old label always survives
when the maximal representatives of its fibre are saturated. -/
theorem nonpeak_image_proper (f : FeasiblePunctured A →o V)
    (saturated : ∀ X, MaximalFiber f X → ¬ IsMax (f X) → ClassSaturated π A X.val)
    (X : FeasiblePunctured A) (nonpeak : ¬ IsMax (f X)) :
    X.val.image π ≠ carrier (eventImage π A) := by
  obtain ⟨M, above, same, last⟩ := exists_le_maximalFiber f X
  have properM := proper_image_of_saturated M (saturated M last (fun h => nonpeak (same ▸ h)))
  intro full
  apply properM
  apply Finset.Subset.antisymm (feasible_le_carrier (A := eventImage π A)
    ⟨M.val.image π, mem_eventImage.mpr ⟨M.val, M.2.1, rfl⟩⟩)
  rw [← full]
  exact Finset.image_subset_image above

/-- Old-to-new labels agree whenever the old cut has a proper image.
Maximal old labels use monotonicity alone. -/
theorem surviving_old_label (closed : UnionClosed A) (f : FeasiblePunctured A →o V)
    (saturated : ∀ X, MaximalFiber f X → ¬ IsMax (f X) → ClassSaturated π A X.val)
    (X : FeasiblePunctured A) (proper : X.val.image π ≠ carrier (eventImage π A)) :
    compressedMap π closed f (projectCut X proper) = f X := by
  classical
  change f (largestLiftHom π closed (projectCut X proper)) = f X
  have below := f.monotone (self_le_lift_projected closed X proper)
  refine le_antisymm ?_ below
  by_cases maxX : IsMax (f X)
  · exact maxX below
  · obtain ⟨M, above, same, last⟩ := exists_le_maximalFiber f X
    have saturatedM := saturated M last (fun h => maxX (same ▸ h))
    have included : projectCut X proper ≤ projectCut M (proper_image_of_saturated M saturatedM) :=
      Finset.image_subset_image above
    have bc := (largestLiftHom π closed).monotone included
    rw [lift_projected_eq closed M saturatedM] at bc
    exact same ▸ f.monotone bc

/-- At a saturated feasible cut, the new enabled classes are the images of the old enabled
events, including a possible step to completion. -/
theorem enabled_eventImage_eq (anti : Antimatroid A) {X : Finset α} (hX : X ∈ A)
    (saturated : ClassSaturated π A X) :
    enabled (eventImage π A) (X.image π) = (enabled A X).image π := by
  ext b
  constructor
  · intro hb
    obtain ⟨absent, feasible⟩ := mem_enabled.mp hb
    obtain ⟨Y, hY, imageY⟩ := mem_eventImage.mp feasible
    have progress : ¬ Y ⊆ X := fun sub => absent (Finset.image_subset_image sub
      (imageY ▸ Finset.mem_insert_self b (X.image π)))
    obtain ⟨a, aY, aX, grows⟩ := exists_insert_mem anti _ le_rfl hX hY progress
    have old : a ∈ enabled A X := mem_enabled.mpr ⟨aX, grows⟩
    have present : π a ∈ insert b (X.image π) := imageY ▸ Finset.mem_image_of_mem π aY
    have same : π a = b := (Finset.mem_insert.mp present).resolve_right
      (fun presentX => aX (saturated (feasible_le_carrier ⟨Y, hY⟩ aY) presentX))
    exact Finset.mem_image.mpr ⟨a, old, same⟩
  · intro hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨absent, feasible⟩ := mem_enabled.mp ha
    have aCarrier := feasible_le_carrier ⟨insert a X, feasible⟩ (Finset.mem_insert_self a X)
    exact mem_enabled.mpr ⟨fun present => absent (saturated aCarrier present),
      mem_eventImage.mpr ⟨insert a X, feasible, Finset.image_insert π a X⟩⟩

/-- Keeping the initially enabled events in singleton classes preserves their number. -/
theorem enabled_eventImage_empty_card (anti : Antimatroid A) (root : Rooted A)
    (singletons : ∀ a ∈ enabled A ∅, SingletonClass π A a) :
    (enabled (eventImage π A) ∅).card = (enabled A ∅).card := by
  have saturated : ClassSaturated π A ∅ := by simp [ClassSaturated]
  have enabled_eq := enabled_eventImage_eq anti root saturated
  rw [Finset.image_empty] at enabled_eq
  rw [enabled_eq]
  apply Finset.card_image_of_injOn
  intro a ha b hb same
  exact singletons b hb (Finset.mem_of_mem_filter a ha) same


/-- A source coatom has a proper image exactly when its omitted event has a singleton class. -/
theorem coatom_image_proper_iff_singleton {a : α} (aCarrier : a ∈ carrier A) :
    ((carrier A).erase a).image π ≠ carrier (eventImage π A) ↔ SingletonClass π A a := by
  constructor
  · intro proper b bCarrier same
    by_contra different
    apply proper
    rw [carrier_eventImage]
    refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
    intro c hc
    obtain ⟨d, dCarrier, rfl⟩ := Finset.mem_image.mp hc
    by_cases eq : d = a
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨different, bCarrier⟩,
        same.trans (congrArg π eq).symm⟩
    · exact Finset.mem_image_of_mem π (Finset.mem_erase.mpr ⟨eq, dCarrier⟩)
  · intro singleton full
    have absent : a ∉ (carrier A).erase a := Finset.notMem_erase _ _
    apply absent
    apply saturated_erase_of_singleton singleton aCarrier
    rw [full, carrier_eventImage]
    exact Finset.mem_image_of_mem π aCarrier

/-- For a nonmaximal label, an image cut is fibre-maximal exactly when its largest lift is.
The saturation hypothesis makes that correspondence onto the old maximal representatives. -/
theorem maximalFiber_compressed_iff (closed : UnionClosed A) (f : FeasiblePunctured A →o V)
    (saturated : ∀ X, MaximalFiber f X → ¬ IsMax (f X) → ClassSaturated π A X.val)
    (I : FeasiblePunctured (eventImage π A)) (nonpeak : ¬ IsMax (compressedMap π closed f I)) :
    MaximalFiber (compressedMap π closed f) I ↔ MaximalFiber f (largestLiftHom π closed I) := by
  constructor
  · intro last X CX hit
    obtain ⟨M, XM, same, maximalM⟩ := exists_le_maximalFiber f X
    have sameM := same.trans hit
    have satM := saturated M maximalM (fun h => nonpeak (sameM ▸ h))
    let J := projectCut M (proper_image_of_saturated M satM)
    have IJ : I ≤ J := by
      change I.val ⊆ M.val.image π
      rw [← image_largestLift_eq I.2.1]
      exact Finset.image_subset_image (CX.trans XM)
    have liftJ : largestLiftHom π closed J = M := lift_projected_eq closed M satM
    have hitJ : compressedMap π closed f J = compressedMap π closed f I := by
      change f (largestLiftHom π closed J) = f (largestLiftHom π closed I)
      rwa [liftJ]
    exact XM.trans (liftJ ▸ (largestLiftHom π closed).monotone (last IJ hitJ))
  · intro last J IJ hit
    have oldBelow := last ((largestLiftHom π closed).monotone IJ) hit
    change J.val ⊆ I.val
    rw [← image_largestLift_eq J.2.1, ← image_largestLift_eq I.2.1]
    exact Finset.image_subset_image oldBelow

/-- Protected events name their own classes. Every other class is named by the
retained representatives that contain its members. -/
def membershipQuotient (M : Family α) (singletons : Finset α) (a : α) : α ⊕ Family α :=
  if a ∈ singletons then .inl a else .inr (M.filter (a ∈ ·))

theorem membershipQuotient_singleton {M : Family α} {singletons : Finset α} {a : α}
    (retained : a ∈ singletons) : SingletonClass (membershipQuotient M singletons) A a := by
  intro b _ same
  by_cases hb : b ∈ singletons
  · simpa [membershipQuotient, hb, retained] using same
  · simp [membershipQuotient, hb, retained] at same

theorem membershipQuotient_saturated {M : Family α} {singletons X : Finset α}
    (selected : X ∈ M) : ClassSaturated (membershipQuotient M singletons) A X := by
  intro a _ member
  obtain ⟨b, bX, same⟩ := Finset.mem_image.mp member
  by_cases hb : b ∈ singletons <;> by_cases ha : a ∈ singletons <;>
    simp [membershipQuotient, hb, ha] at same
  · exact same ▸ bX
  · have h : X ∈ M.filter (b ∈ ·) := Finset.mem_filter.mpr ⟨selected, bX⟩
    have member : X ∈ M.filter (a ∈ ·) := same ▸ h
    exact (Finset.mem_filter.mp member).2

/-- The number of active classes is at most the number of singleton events plus
the number of membership signatures of the retained representatives. -/
theorem membershipQuotient_card_le (M : Family α) (singletons : Finset α) :
    (carrier (eventImage (membershipQuotient M singletons) A)).card ≤ singletons.card + 2 ^ M.card := by
  rw [carrier_eventImage, ← Finset.card_powerset, ← Finset.card_disjSum]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
  by_cases isProtected : a ∈ singletons
  · simp [membershipQuotient, isProtected]
  · simp [membershipQuotient, isProtected, Finset.filter_subset]

/-- A membership-signature partition gives back when the chosen representatives cover
all maximal nonpeak fibres and the singleton events meet all required peak blocks. -/
theorem upLift_membershipQuotient [Finite V] (closed : UnionClosed A)
    {f : FeasiblePunctured A →o V} (lifts : UpLift f) (M : Family α) (singletons : Finset α)
    (retained : ∀ X, MaximalFiber f X → ¬ IsMax (f X) → X.val ∈ M)
    (sentinels : ∀ X q, MaximalFiber f X → f X ⋖ q → IsMax q →
      ∃ a ∈ endpointBlock f X q, a ∈ singletons) :
    UpLift (compressedMap (membershipQuotient M singletons) closed f) := by
  apply upLift_of_saturated_fibers_and_peak_sentinels closed lifts
  · exact fun X last nonpeak => membershipQuotient_saturated (retained X last nonpeak)
  · intro X q last cover peak
    obtain ⟨a, member, chosen⟩ := sentinels X q last cover peak
    exact ⟨a, member, membershipQuotient_singleton chosen⟩

end Minerva.Experiments.CutLogic.FutureCompression

/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.eventImage_rooted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.eventImage_rooted
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.carrier_eventImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.carrier_eventImage
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.eventImage_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.eventImage_antimatroid
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.image_largestLift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.image_largestLift_eq
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.largestLift_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.largestLift_mem
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.largestLift_image_eq_of_saturated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.largestLift_image_eq_of_saturated
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.lift_of_saturated_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.lift_of_saturated_extension
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.lift_of_peak_sentinel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.lift_of_peak_sentinel
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.upLift_of_cover_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.upLift_of_cover_lifts
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.upLift_of_selected_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.upLift_of_selected_witnesses
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.cover_lift_of_saturated_fibers_and_peak_sentinels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.cover_lift_of_saturated_fibers_and_peak_sentinels
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.upLift_of_saturated_fibers_and_peak_sentinels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.upLift_of_saturated_fibers_and_peak_sentinels
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.principalFuture_of_upLift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.principalFuture_of_upLift
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.root_fiber_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.root_fiber_preserved
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.nonpeak_image_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.nonpeak_image_proper
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.surviving_old_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.surviving_old_label
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.enabled_eventImage_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.enabled_eventImage_eq
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.enabled_eventImage_empty_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.enabled_eventImage_empty_card
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.coatom_image_proper_iff_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.coatom_image_proper_iff_singleton
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.maximalFiber_compressed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.maximalFiber_compressed_iff
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.membershipQuotient_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.membershipQuotient_card_le
/-- info: 'Minerva.Experiments.CutLogic.FutureCompression.upLift_membershipQuotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.FutureCompression.upLift_membershipQuotient
