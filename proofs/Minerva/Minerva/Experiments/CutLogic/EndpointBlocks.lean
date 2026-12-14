import Minerva.Experiments.CutLogic.CoatomLoss

/-!
# Cover lifts and endpoint blocks of punctured antimatroid images

At a maximal representative of a fibre, each target cover lifts by adding a distinct
enabled event. Proper subfamilies of these events have proper feasible unions. Each
maximal target future has a nonempty block of source coatom omissions, disjoint from the
other blocks. The block survives a feasible extension exactly when some event in it
is still absent.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing

universe u v w

section Fibres

variable {W : Type w} {V : Type v} [PartialOrder W] [PartialOrder V]

/-- No strict extension of `x` has the same image. -/
def MaximalFiber (f : W →o V) (x : W) : Prop :=
  ∀ ⦃y : W⦄, x ≤ y → f y = f x → y ≤ x

theorem exists_le_maximalFiber [Finite W] (f : W →o V) (x : W) :
    ∃ y, x ≤ y ∧ f y = f x ∧ MaximalFiber f y := by
  obtain ⟨y, xy, ⟨fy, last⟩⟩ := Finite.exists_le_maximal
    (p := fun y : W => f y = f x) (a := x) rfl
  exact ⟨y, xy, fy, fun {_} yz same => last (same.trans fy) yz⟩

theorem MaximalFiber.lt_map {f : W →o V} {x y : W}
    (last : MaximalFiber f x) (xy : x < y) : f x < f y :=
  lt_of_le_of_ne (f.monotone xy.le) fun same => xy.not_ge (last xy.le same.symm)

theorem MaximalFiber.isMax {f : W →o V} {x : W}
    (last : MaximalFiber f x) (maxX : IsMax (f x)) : IsMax x := fun _ xy =>
  last xy (le_antisymm (maxX (f.monotone xy)) (f.monotone xy))

/-- Cover lifts for finite p-morphisms. -/
theorem MaximalFiber.exists_covBy_lift [Finite W] {f : W →o V} {x : W} {c : V}
    (last : MaximalFiber f x) (lifts : UpLift f) (cover : f x ⋖ c) :
    ∃ y, x ⋖ y ∧ f y = c := by
  obtain ⟨z, xz, hit⟩ := lifts cover.le
  have xz' : x < z := lt_of_le_of_ne xz fun same => cover.ne (by rw [same, hit])
  obtain ⟨y, xy, yz⟩ := exists_covBy_le_of_lt xz'
  have below : f y ≤ c := hit ▸ f.monotone yz
  exact ⟨y, xy, (cover.eq_or_eq (f.monotone xy.le) below).resolve_left
    (ne_of_gt (last.lt_map xy.lt))⟩

/-- The maximal worlds above `x`. -/
def maximalFutures (x : V) : Set V := {m | IsMax m ∧ x ≤ m}

theorem isMax_map_of_upLift {f : W →o V} (lifts : UpLift f) {x : W}
    (maxX : IsMax x) : IsMax (f x) := by
  intro m above
  obtain ⟨y, xy, rfl⟩ := lifts above
  exact f.monotone (maxX xy)

theorem exists_maximal_lift [Finite W] {f : W →o V} (lifts : UpLift f) {x : W} {m : V}
    (maxM : IsMax m) (xm : f x ≤ m) : ∃ y, IsMax y ∧ x ≤ y ∧ f y = m := by
  obtain ⟨z, xz, rfl⟩ := lifts xm
  obtain ⟨y, zy, ⟨_, maxY⟩⟩ :=
    Finite.exists_le_maximal (p := fun _ : W => True) (a := z) trivial
  exact ⟨y, fun _ above => maxY trivial above, xz.trans zy,
    le_antisymm (maxM (f.monotone zy)) (f.monotone zy)⟩

end Fibres

section Antimatroid

variable {α : Type u} [DecidableEq α] {A : Family α}

/-- The enabled events at a feasible set, including any addition that reaches the carrier. -/
def enabled (A : Family α) (X : Finset α) : Finset α :=
  (carrier A).filter fun e => e ∉ X ∧ insert e X ∈ A

theorem mem_enabled {X : Finset α} {e : α} :
    e ∈ enabled A X ↔ e ∉ X ∧ insert e X ∈ A := by
  constructor
  · exact fun mem => (Finset.mem_filter.mp mem).2
  · intro h
    exact Finset.mem_filter.mpr
      ⟨feasible_le_carrier ⟨insert e X, h.2⟩ (Finset.mem_insert_self e X), h⟩

/-- An enabled event remains enabled at each feasible extension not containing it. -/
theorem mem_enabled_of_le (anti : Antimatroid A) {X Y : Finset α} {e : α}
    (XY : X ⊆ Y) (hY : Y ∈ A) (he : e ∈ enabled A X) (absent : e ∉ Y) :
    e ∈ enabled A Y := by
  refine mem_enabled.mpr ⟨absent, ?_⟩
  have joint := anti.2 _ (mem_enabled.mp he).2 _ hY
  simpa [Finset.insert_union, Finset.union_eq_right.mpr XY] using joint

/-- Adding any collection of enabled events gives a feasible set. -/
theorem union_mem_of_subset_enabled (anti : Antimatroid A) {X S : Finset α}
    (hX : X ∈ A) (hS : S ⊆ enabled A X) : X ∪ S ∈ A := by
  induction S using Finset.induction_on with
  | empty => simpa using hX
  | @insert e S absent ih =>
    have later := ih ((Finset.subset_insert e S).trans hS)
    have first := (mem_enabled.mp (hS (Finset.mem_insert_self e S))).2
    have joint := anti.2 _ first _ later
    simpa [Finset.union_insert, Finset.insert_union, Finset.union_assoc] using joint

/-- Every maximal proper feasible set omits exactly one carrier event. -/
theorem exists_eq_erase_carrier_of_isMax (anti : Antimatroid A) {X : FeasiblePunctured A}
    (maxX : IsMax X) : ∃ e ∈ carrier A, X.1 = (carrier A).erase e := by
  have topMem := carrier_mem anti.2 ⟨X.1, X.2.1⟩
  have notSub : ¬carrier A ⊆ X.1 :=
    fun sub => X.2.2 (Finset.Subset.antisymm (feasible_le_carrier ⟨X.1, X.2.1⟩) sub)
  obtain ⟨e, mem, absent, feasible⟩ := exists_insert_mem anti _ le_rfl X.2.1 topMem notSub
  have full : insert e X.1 = carrier A := by
    by_contra proper
    let Y : FeasiblePunctured A := ⟨insert e X.1, feasible, proper⟩
    have XY : X < Y := Finset.ssubset_insert absent
    exact XY.not_ge (maxX XY.le)
  exact ⟨e, mem, (Finset.erase_insert absent).symm.trans (congrArg (fun S => S.erase e) full)⟩

theorem enabled_eq_singleton_of_isMax (anti : Antimatroid A) {X : FeasiblePunctured A}
    (maxX : IsMax X) : ∃ e, enabled A X.1 = {e} := by
  obtain ⟨e, mem, eq⟩ := exists_eq_erase_carrier_of_isMax anti maxX
  refine ⟨e, Finset.ext fun a => ?_⟩
  rw [mem_enabled, Finset.mem_singleton, eq]
  constructor
  · intro ⟨absent, feasible⟩
    have memA := feasible_le_carrier ⟨insert a ((carrier A).erase e), feasible⟩
      (Finset.mem_insert_self a ((carrier A).erase e))
    by_contra ne
    exact absent (Finset.mem_erase.mpr ⟨ne, memA⟩)
  · rintro rfl
    exact ⟨Finset.notMem_erase _ _, by
      rw [Finset.insert_erase mem]
      exact carrier_mem anti.2 ⟨X.1, X.2.1⟩⟩

end Antimatroid

section UpperSource

variable {α : Type u} [DecidableEq α] {A : Family α}
variable {W : Type w} {V : Type v} [PartialOrder W] [PartialOrder V]

/-- Cover lifting along an order embedding whose range is an up-set of a punctured frame. -/
theorem MaximalFiber.exists_coverLift_along (source : W ↪o FeasiblePunctured A)
    (upper : IsUpperSet (Set.range source)) (anti : Antimatroid A) {f : W →o V}
    (lifts : UpLift f) {x : W} (last : MaximalFiber f x) {c : V} (cover : f x ⋖ c) :
    ∃ e ∈ enabled A (source x).1, ∃ y : W, (source y).1 = insert e (source x).1 ∧ f y = c := by
  obtain ⟨z, xz, fz⟩ := lifts cover.le
  have strict : x < z := lt_of_le_of_ne xz fun same => cover.ne (by rw [same, fz])
  have strictSource : (source x).1 ⊂ (source z).1 := source.strictMono strict
  obtain ⟨e, mem, absent, grows⟩ := exists_insert_mem anti _ le_rfl
    (source x).2.1 (source z).2.1 strictSource.not_subset
  have insertSub : insert e (source x).1 ⊆ (source z).1 :=
    Finset.insert_subset mem strictSource.subset
  have proper : insert e (source x).1 ≠ carrier A := fun eq =>
    (source z).2.2 (Finset.Subset.antisymm (feasible_le_carrier ⟨_, (source z).2.1⟩)
      (fun a mem => insertSub (by rwa [eq])))
  let Y : FeasiblePunctured A := ⟨insert e (source x).1, grows, proper⟩
  have xY : source x < Y := Finset.ssubset_insert absent
  obtain ⟨y, hy⟩ := upper xY.le (Set.mem_range_self x)
  have xy : x < y := source.lt_iff_lt.mp (hy ▸ xY)
  have yz : y ≤ z := source.le_iff_le.mp (hy ▸ (show Y ≤ source z from insertSub))
  have yc : f y ≤ c := fz ▸ f.monotone yz
  exact ⟨e, mem_enabled.mpr ⟨absent, grows⟩, y, congrArg Subtype.val hy,
    (cover.eq_or_eq (f.monotone xy.le) yc).resolve_left (ne_of_gt (last.lt_map xy))⟩

theorem MaximalFiber.exists_coverLift {f : FeasiblePunctured A →o V} {X : FeasiblePunctured A}
    (last : MaximalFiber f X) (anti : Antimatroid A) (lifts : UpLift f) {c : V}
    (cover : f X ⋖ c) :
    ∃ (e : α) (feasible : insert e X.1 ∈ A) (proper : insert e X.1 ≠ carrier A),
      e ∈ enabled A X.1 ∧ f ⟨insert e X.1, feasible, proper⟩ = c := by
  obtain ⟨e, enabledE, Y, eq, hit⟩ := MaximalFiber.exists_coverLift_along
    (OrderIso.refl _).toOrderEmbedding (fun _ _ _ _ => ⟨_, rfl⟩) anti lifts last cover
  change Y.1 = insert e X.1 at eq
  refine ⟨e, (mem_enabled.mp enabledE).2, eq ▸ Y.2.2, enabledE, ?_⟩
  rwa [← (Subtype.ext eq : Y = ⟨insert e X.1, (mem_enabled.mp enabledE).2, eq ▸ Y.2.2⟩)]

/-- An endpoint block contains the events omitted by coatoms in the source future with
a fixed image. The embedding places an upper source subframe in the feasible family. -/
def endpointBlockAlong (source : W ↪o FeasiblePunctured A) (f : W →o V) (x : W)
    (m : V) : Set α :=
  {e | e ∈ carrier A ∧ e ∉ (source x).1 ∧
    ∃ y : W, (source y).1 = (carrier A).erase e ∧ f y = m}

/-- The endpoint block for a map on the whole punctured frame. -/
abbrev endpointBlock (f : FeasiblePunctured A →o V) (X : FeasiblePunctured A)
    (m : V) : Set α :=
  endpointBlockAlong (OrderIso.refl _).toOrderEmbedding f X m

theorem endpointBlockAlong_disjoint (source : W ↪o FeasiblePunctured A) (f : W →o V)
    (x : W) {m n : V} (ne : m ≠ n) :
    Disjoint (endpointBlockAlong source f x m) (endpointBlockAlong source f x n) := by
  rw [Set.disjoint_left]
  rintro e ⟨_, _, y, hy, fy⟩ ⟨_, _, z, hz, fz⟩
  have same : y = z := source.injective (Subtype.ext (hy.trans hz.symm))
  exact ne (fy.symm.trans ((congrArg f same).trans fz))

theorem endpointBlock_disjoint (f : FeasiblePunctured A →o V) (X : FeasiblePunctured A)
    {m n : V} (ne : m ≠ n) : Disjoint (endpointBlock f X m) (endpointBlock f X n) :=
  endpointBlockAlong_disjoint _ f X ne

/-- A target maximum above a feasible extension is represented by an endpoint whose
omitted event is still outside the extension. -/
theorem endpointBlockAlong_survives_iff (source : W ↪o FeasiblePunctured A)
    (upper : IsUpperSet (Set.range source)) (anti : Antimatroid A) {f : W →o V}
    (lifts : UpLift f) {x z : W} (xz : x ≤ z) {m : V} (maxM : IsMax m) :
    f z ≤ m ↔ ∃ e ∈ endpointBlockAlong source f x m, e ∉ (source z).1 := by
  constructor
  · intro zm
    letI : Finite W := Finite.of_injective source source.injective
    obtain ⟨y, maxY, zy, fy⟩ := exists_maximal_lift lifts maxM zm
    have maxSource : IsMax (source y) := by
      intro M below
      obtain ⟨y', rfl⟩ := upper below (Set.mem_range_self y)
      exact source.monotone (maxY (source.le_iff_le.mp below))
    obtain ⟨e, mem, eq⟩ := exists_eq_erase_carrier_of_isMax anti maxSource
    have absentY : e ∉ (source y).1 := by rw [eq]; exact Finset.notMem_erase _ _
    exact ⟨e, ⟨mem, fun member => absentY (source.monotone (xz.trans zy) member), y, eq, fy⟩,
      fun member => absentY (source.monotone zy member)⟩
  · rintro ⟨e, ⟨_, _, y, eq, fy⟩, absent⟩
    have zy : z ≤ y := source.le_iff_le.mp (show (source z).1 ⊆ (source y).1 from by
      rw [eq]
      intro a mem
      exact Finset.mem_erase.mpr
        ⟨fun equal => absent (equal ▸ mem), feasible_le_carrier ⟨_, (source z).2.1⟩ mem⟩)
    exact fy ▸ f.monotone zy

theorem endpointBlock_survives_iff (anti : Antimatroid A) {f : FeasiblePunctured A →o V}
    (lifts : UpLift f) {X Z : FeasiblePunctured A} (XZ : X ≤ Z) {m : V} (maxM : IsMax m) :
    f Z ≤ m ↔ ∃ e ∈ endpointBlock f X m, e ∉ Z.1 :=
  endpointBlockAlong_survives_iff (OrderIso.refl _).toOrderEmbedding
    (fun _ _ _ _ => ⟨_, rfl⟩) anti lifts XZ maxM

theorem endpointBlockAlong_nonempty (source : W ↪o FeasiblePunctured A)
    (upper : IsUpperSet (Set.range source)) (anti : Antimatroid A) {f : W →o V}
    (lifts : UpLift f) {x : W} {m : V} (maxM : IsMax m) (xm : f x ≤ m) :
    (endpointBlockAlong source f x m).Nonempty :=
  (endpointBlockAlong_survives_iff source upper anti lifts le_rfl maxM).mp xm |>.imp
    (fun _ h => h.1)

theorem endpointBlock_nonempty (anti : Antimatroid A) {f : FeasiblePunctured A →o V}
    (lifts : UpLift f) {X : FeasiblePunctured A} {m : V} (maxM : IsMax m) (Xm : f X ≤ m) :
    (endpointBlock f X m).Nonempty :=
  endpointBlockAlong_nonempty (OrderIso.refl _).toOrderEmbedding
    (fun _ _ _ _ => ⟨_, rfl⟩) anti lifts maxM Xm

/-- Exact endpoint equation for every proper feasible extension of the base. -/
theorem maximalFutures_eq_endpointBlockAlong (source : W ↪o FeasiblePunctured A)
    (upper : IsUpperSet (Set.range source)) (anti : Antimatroid A) {f : W →o V}
    (lifts : UpLift f) {x z : W} (xz : x ≤ z) :
    maximalFutures (f z) =
      {m ∈ maximalFutures (f x) |
        ¬endpointBlockAlong source f x m ⊆ (↑((source z).1 \ (source x).1) : Set α)} := by
  classical
  ext m
  constructor
  · rintro ⟨maxM, zm⟩
    obtain ⟨e, member, absent⟩ := (endpointBlockAlong_survives_iff
      source upper anti lifts xz maxM).mp zm
    exact ⟨⟨maxM, (f.monotone xz).trans zm⟩, fun sub =>
      absent (Finset.mem_sdiff.mp (sub member)).1⟩
  · rintro ⟨⟨maxM, _⟩, notSub⟩
    have witness : ∃ e ∈ endpointBlockAlong source f x m, e ∉ (source z).1 := by
      by_contra! all
      exact notSub fun e member => Finset.mem_sdiff.mpr ⟨all e member, member.2.1⟩
    exact ⟨maxM, (endpointBlockAlong_survives_iff source upper anti lifts xz maxM).mpr witness⟩

theorem maximalFutures_eq_endpointBlock (anti : Antimatroid A) {f : FeasiblePunctured A →o V}
    (lifts : UpLift f) {X Z : FeasiblePunctured A} (XZ : X ≤ Z) :
    maximalFutures (f Z) =
      {m ∈ maximalFutures (f X) | ¬endpointBlock f X m ⊆ (↑(Z.1 \ X.1) : Set α)} :=
  maximalFutures_eq_endpointBlockAlong (OrderIso.refl _).toOrderEmbedding
    (fun _ _ _ _ => ⟨_, rfl⟩) anti lifts XZ

end UpperSource

/-- Covers of a world, indexed by their target points. -/
abbrev CoverAbove {V : Type v} [Preorder V] (q : V) := {c : V // q ⋖ c}

/-- The proper subfamilies of the covers of a point. -/
abbrev ProperCoverSubset {V : Type v} [Preorder V] (q : V) :=
  {I : Set (CoverAbove q) // I ≠ Set.univ}

section ChosenLifts

variable {α : Type u} [DecidableEq α] {A : Family α}
variable {W : Type w} {V : Type v} [PartialOrder W] [PartialOrder V]

/-- Simultaneous lifts of the target covers, with their distinct events. -/
structure CoverLifts (source : W ↪o FeasiblePunctured A) (f : W →o V) (x : W) where
  event : CoverAbove (f x) ↪ α
  step : CoverAbove (f x) → W
  enabled_event (c) : event c ∈ enabled A (source x).1
  step_eq (c) : (source (step c)).1 = insert (event c) (source x).1
  map_step (c) : f (step c) = c.1

theorem MaximalFiber.nonempty_coverLifts_along (source : W ↪o FeasiblePunctured A)
    (upper : IsUpperSet (Set.range source)) (anti : Antimatroid A) {f : W →o V}
    (lifts : UpLift f) {x : W} (last : MaximalFiber f x) : Nonempty (CoverLifts source f x) := by
  classical
  have perCover (c : CoverAbove (f x)) : ∃ e ∈ enabled A (source x).1, ∃ y : W,
      (source y).1 = insert e (source x).1 ∧ f y = c.1 :=
    last.exists_coverLift_along source upper anti lifts c.2
  choose event enabledEvent step stepEq mapStep using perCover
  have injective : Function.Injective event := by
    intro c d eq
    have same : step c = step d :=
      source.injective (Subtype.ext ((stepEq c).trans (eq ▸ (stepEq d).symm)))
    exact Subtype.ext ((mapStep c).symm.trans ((congrArg f same).trans (mapStep d)))
  exact ⟨⟨⟨event, injective⟩, step, enabledEvent, stepEq, mapStep⟩⟩

/-- Along a lift of a different cover, a chosen event remains absent and enabled. -/
theorem CoverLifts.event_enabled_at {source : W ↪o FeasiblePunctured A} {f : W →o V}
    {x y : W} (D : CoverLifts source f x) (anti : Antimatroid A)
    (xy : x ≤ y) {c d : CoverAbove (f x)} (hit : f y = d.1) (ne : c ≠ d) :
    D.event c ∈ enabled A (source y).1 := by
  refine mem_enabled_of_le anti (source.monotone xy) (source y).2.1 (D.enabled_event c) ?_
  intro present
  have stepBelow : D.step c ≤ y := source.le_iff_le.mp
    (show (source (D.step c)).1 ⊆ (source y).1 from
      D.step_eq c ▸ Finset.insert_subset present (source.monotone xy))
  have cd : c.1 ≤ d.1 := (D.map_step c) ▸ hit ▸ f.monotone stepBelow
  exact ne (Subtype.ext ((d.2.eq_or_eq c.2.le cd).resolve_left (ne_of_gt c.2.lt)))

/-- The union with the events of a proper subfamily of covers is a proper feasible extension. -/
theorem CoverLifts.exists_properUnion {source : W ↪o FeasiblePunctured A}
    (upper : IsUpperSet (Set.range source)) (anti : Antimatroid A) {f : W →o V} {x : W}
    (D : CoverLifts source f x) (I : ProperCoverSubset (f x)) :
    ∃ z : W, (↑(source z).1 : Set α) = (↑(source x).1 : Set α) ∪ D.event '' I.1 := by
  classical
  let events := (enabled A (source x).1).filter (· ∈ D.event '' I.1)
  have eventEq : (↑events : Set α) = D.event '' I.1 := by
    ext e
    change e ∈ events ↔ e ∈ D.event '' I.1
    rw [Finset.mem_filter]
    refine ⟨And.right, ?_⟩
    rintro ⟨c, inI, rfl⟩
    exact ⟨D.enabled_event c, ⟨c, inI, rfl⟩⟩
  obtain ⟨c, outside⟩ : ∃ c, c ∉ I.1 := by
    by_contra! all
    exact I.2 (Set.eq_univ_of_forall all)
  have eEnabled := D.enabled_event c
  have eCarrier := (Finset.mem_filter.mp eEnabled).1
  have proper : (source x).1 ∪ events ≠ carrier A := by
    intro full
    have member : D.event c ∈ (source x).1 ∪ events := by rwa [full]
    have eEvents := (Finset.mem_union.mp member).resolve_left (mem_enabled.mp eEnabled).1
    have eImage : D.event c ∈ D.event '' I.1 := eventEq ▸ eEvents
    obtain ⟨d, inI, equal⟩ := eImage
    exact outside (D.event.injective equal ▸ inI)
  let Z : FeasiblePunctured A := ⟨_, union_mem_of_subset_enabled anti (source x).2.1
    (Finset.filter_subset _ _), proper⟩
  obtain ⟨z, hz⟩ := upper (show source x ≤ Z from Finset.subset_union_left) (Set.mem_range_self x)
  refine ⟨z, ?_⟩
  rw [hz]
  change (↑((source x).1 ∪ events) : Set α) = _
  rw [Finset.coe_union, eventEq]

end ChosenLifts

section Cube

variable {V : Type v} [PartialOrder V]

/-- A coherent assignment of futures to proper subfamilies of covers. A nonempty
block is precisely the set of covers that must all be selected to lose its maximum.
An empty block marks a persistent maximum. -/
structure CoverCube (q : V) where
  point : ProperCoverSubset q →o V
  root {I} : I.1 = ∅ → point I = q
  singleton {I} (c : CoverAbove q) : I.1 = {c} → point I = c.1
  block : V → Set (CoverAbove q)
  disjoint {m n} : m ≠ n → Disjoint (block m) (block n)
  endpoint (I) (m) : m ∈ maximalFutures (point I) ↔
    m ∈ maximalFutures q ∧ ¬((block m).Nonempty ∧ block m ⊆ I.1)

/-- The coherent cover-cube condition at every world. -/
def CoherentCoverCube (V : Type v) [PartialOrder V] : Prop :=
  ∀ q : V, Nonempty (CoverCube q)

theorem CoverCube.le_point {q : V} (cube : CoverCube q) (I : ProperCoverSubset q) :
    q ≤ cube.point I := by
  have proper : (∅ : Set (CoverAbove q)) ≠ Set.univ :=
    fun full => I.2 (Set.eq_univ_of_forall fun c =>
      (show c ∈ (∅ : Set (CoverAbove q)) from full.symm ▸ Set.mem_univ c).elim)
  let E : ProperCoverSubset q := ⟨∅, proper⟩
  calc
    q = cube.point E := (cube.root rfl).symm
    _ ≤ cube.point I := cube.point.monotone (show E ≤ I from Set.empty_subset _)

theorem CoverCube.cover_le_point {q : V} (cube : CoverCube q) {I : ProperCoverSubset q}
    {c : CoverAbove q} (hc : c ∈ I.1) : c.1 ≤ cube.point I := by
  have sub : {c} ⊆ I.1 := Set.singleton_subset_iff.mpr hc
  have proper : ({c} : Set (CoverAbove q)) ≠ Set.univ := fun eq =>
    I.2 (Set.eq_univ_iff_forall.mpr fun d => sub (eq.symm ▸ Set.mem_univ d))
  let S : ProperCoverSubset q := ⟨{c}, proper⟩
  exact (cube.singleton (I := S) c rfl) ▸ cube.point.monotone (show S ≤ I from sub)

variable {α : Type u} [DecidableEq α] {A : Family α}
variable {W : Type w} [PartialOrder W]

/-- The cover cube at a maximal fibre is realized by the feasible unions of its chosen events. -/
theorem MaximalFiber.nonempty_coverCube_along (source : W ↪o FeasiblePunctured A)
    (upper : IsUpperSet (Set.range source)) (anti : Antimatroid A) {f : W →o V}
    (lifts : UpLift f) {x : W} (last : MaximalFiber f x) : Nonempty (CoverCube (f x)) := by
  classical
  obtain ⟨D⟩ := last.nonempty_coverLifts_along source upper anti lifts
  choose world worldEq using D.exists_properUnion upper anti
  let B := endpointBlockAlong source f x
  let block (m : V) : Set (CoverAbove (f x)) :=
    if B m ⊆ Set.range D.event then D.event ⁻¹' B m else ∅
  have blockMem {m : V} {c : CoverAbove (f x)} (member : c ∈ block m) : D.event c ∈ B m := by
    by_cases sub : B m ⊆ Set.range D.event
    · simpa [block, sub] using member
    · simp [block, sub] at member
  have hitBlock (I : ProperCoverSubset (f x)) {m : V}
      (hm : m ∈ maximalFutures (f x)) :
      ((block m).Nonempty ∧ block m ⊆ I.1) ↔ B m ⊆ D.event '' I.1 := by
    constructor
    · rintro ⟨⟨c, mem⟩, sub⟩ e he
      have range : B m ⊆ Set.range D.event := by
        by_contra outside
        simp [block, outside] at mem
      obtain ⟨d, rfl⟩ := range he
      exact ⟨d, sub (by simpa [block, range] using he), rfl⟩
    · intro sub
      have range : B m ⊆ Set.range D.event := sub.trans (Set.image_subset_range _ _)
      obtain ⟨e, he⟩ := endpointBlockAlong_nonempty source upper anti lifts hm.1 hm.2
      obtain ⟨c, rfl⟩ := range he
      refine ⟨⟨c, by simpa [block, range] using he⟩, ?_⟩
      intro d hd
      obtain ⟨d', hd', equal⟩ := sub (blockMem hd)
      exact D.event.injective equal ▸ hd'
  have xWorld (I) : x ≤ world I := source.le_iff_le.mp
    (show (source x).1 ⊆ (source (world I)).1 from by
      intro a ha
      have member : a ∈ (↑(source (world I)).1 : Set α) :=
        (worldEq I).symm ▸ Or.inl ha
      exact member)
  refine ⟨{
    point := ⟨f ∘ world, ?_⟩
    root := ?_
    singleton := ?_
    block := block
    disjoint := ?_
    endpoint := ?_ }⟩
  · intro I J IJ
    apply f.monotone
    apply source.le_iff_le.mp
    change (↑(source (world I)).1 : Set α) ⊆ ↑(source (world J)).1
    rw [worldEq, worldEq]
    exact Set.union_subset_union_right _ (Set.image_mono (show I.1 ⊆ J.1 from IJ))
  · intro I empty
    have eq : world I = x := source.injective (Subtype.ext (Finset.coe_injective
      (by rw [worldEq, empty, Set.image_empty, Set.union_empty])))
    exact congrArg f eq
  · intro I c single
    have eq : world I = D.step c := source.injective (Subtype.ext (Finset.coe_injective
      (by rw [worldEq, single, Set.image_singleton, D.step_eq, Finset.coe_insert, Set.union_comm]
          rfl)))
    exact (congrArg f eq).trans (D.map_step c)
  · intro m n ne
    rw [Set.disjoint_left]
    intro c hm hn
    exact Set.disjoint_left.mp (endpointBlockAlong_disjoint source f x ne) (blockMem hm) (blockMem hn)
  · intro I m
    change m ∈ maximalFutures (f (world I)) ↔ _
    rw [maximalFutures_eq_endpointBlockAlong source upper anti lifts (xWorld I)]
    have diff : (↑((source (world I)).1 \ (source x).1) : Set α) = D.event '' I.1 := by
      rw [Finset.coe_sdiff, worldEq]
      ext e
      constructor
      · rintro ⟨(inX | inImage), absent⟩
        · exact (absent inX).elim
        · exact inImage
      · rintro ⟨c, inI, rfl⟩
        exact ⟨Or.inr ⟨c, inI, rfl⟩, (mem_enabled.mp (D.enabled_event c)).1⟩
    rw [diff]
    exact and_congr_right fun hm => not_congr (hitBlock I hm).symm

theorem coherentCoverCube_of_isImage_upper {U : Set (FeasiblePunctured A)}
    (upper : IsUpperSet U) (anti : Antimatroid A) (image : IsImage U V) : CoherentCoverCube V := by
  obtain ⟨f, lifts, onto⟩ := image
  intro q
  obtain ⟨x, rfl⟩ := onto q
  obtain ⟨y, _, hit, last⟩ := exists_le_maximalFiber f x
  have upper' : IsUpperSet (Set.range (OrderEmbedding.subtype (· ∈ U))) := by
    intro z z' below
    rintro ⟨⟨z, mem⟩, rfl⟩
    exact ⟨⟨z', upper below mem⟩, rfl⟩
  exact hit ▸ last.nonempty_coverCube_along (OrderEmbedding.subtype (· ∈ U)) upper' anti lifts

theorem coherentCoverCube_of_isImage (anti : Antimatroid A)
    (image : IsImage (FeasiblePunctured A) V) : CoherentCoverCube V := by
  obtain ⟨f, lifts, onto⟩ := image
  intro q
  obtain ⟨x, rfl⟩ := onto q
  obtain ⟨y, _, hit, last⟩ := exists_le_maximalFiber f x
  exact hit ▸ last.nonempty_coverCube_along (OrderIso.refl _).toOrderEmbedding
    (fun _ _ _ _ => ⟨_, rfl⟩) anti lifts

end Cube

section LossChecks

variable {V : Type v} [PartialOrder V]

/-- Every proper subfamily of the covers of a world has a common upper bound above it. -/
def ProperCoverAmalgamation (V : Type v) [PartialOrder V] : Prop :=
  ∀ (q : V) (I : ProperCoverSubset q), ∃ z, q ≤ z ∧ ∀ c ∈ I.1, c.1 ≤ z

theorem properCoverAmalgamation_iff_omit_one :
    ProperCoverAmalgamation V ↔ ∀ q d : V, q ⋖ d →
      ∃ z, q ≤ z ∧ ∀ c : V, q ⋖ c → c ≠ d → c ≤ z := by
  classical
  constructor
  · intro amalgamation q d qd
    let omitted : CoverAbove q := ⟨d, qd⟩
    let I : ProperCoverSubset q := ⟨{c | c ≠ omitted}, fun full => by
      have member : omitted ∈ {c : CoverAbove q | c ≠ omitted} := full.symm ▸ Set.mem_univ omitted
      exact member rfl⟩
    obtain ⟨z, qz, upper⟩ := amalgamation q I
    exact ⟨z, qz, fun c qc ne => upper ⟨c, qc⟩ (fun same => ne (congrArg Subtype.val same))⟩
  · intro amalgamation q I
    obtain ⟨d, absent⟩ : ∃ d, d ∉ I.1 := by
      by_contra! all
      exact I.2 (Set.eq_univ_of_forall all)
    obtain ⟨z, qz, upper⟩ := amalgamation q d.1 d.2
    exact ⟨z, qz, fun c hc => upper c.1 c.2 (fun same => absent (Subtype.ext same ▸ hc))⟩

theorem CoherentCoverCube.properCoverAmalgamation (cubes : CoherentCoverCube V) :
    ProperCoverAmalgamation V := by
  intro q I
  obtain ⟨cube⟩ := cubes q
  exact ⟨cube.point I, cube.le_point I, fun _ hc => cube.cover_le_point hc⟩

/-- The relation between the covers at a point and their lost maximal futures is a matching. -/
def CoverLossMatching (V : Type v) [PartialOrder V] : Prop :=
  LosesAtMostOneMaximal V ∧
    ∀ ⦃q c d m : V⦄, q ⋖ c → q ⋖ d → IsMax m → q ≤ m → ¬c ≤ m → ¬d ≤ m → c = d

private theorem singleton_proper {q : V} (c d : CoverAbove q) (ne : d ≠ c) :
    ({c} : Set (CoverAbove q)) ≠ Set.univ := fun full =>
  ne (Set.mem_singleton_iff.mp (full.symm ▸ Set.mem_univ d))

theorem CoverCube.block_eq_singleton_of_loss [Finite V] {q m : V} (cube : CoverCube q)
    (c : CoverAbove q) (hm : m ∈ maximalFutures q) (lost : ¬c.1 ≤ m) :
    cube.block m = {c} := by
  classical
  have qm : q < m := lt_of_le_of_ne hm.2 fun eq => by
    have mc : m ≤ c.1 := (le_of_eq eq.symm).trans c.2.le
    exact c.2.lt.not_ge ((hm.1 mc).trans (le_of_eq eq.symm))
  obtain ⟨d, qd, dm⟩ := exists_covBy_le_of_lt qm
  have dc : (⟨d, qd⟩ : CoverAbove q) ≠ c := fun eq => lost (eq ▸ dm)
  let S : ProperCoverSubset q := ⟨{c}, singleton_proper c ⟨d, qd⟩ dc⟩
  have lostS : m ∉ maximalFutures (cube.point S) := by
    rw [cube.singleton c (I := S) rfl]
    exact fun member => lost member.2
  have contained : (cube.block m).Nonempty ∧ cube.block m ⊆ {c} := by
    by_contra absent
    exact lostS ((cube.endpoint S m).mpr ⟨hm, absent⟩)
  obtain ⟨e, he⟩ := contained.1
  have same := Set.mem_singleton_iff.mp (contained.2 he)
  exact le_antisymm contained.2 (Set.singleton_subset_iff.mpr (same ▸ he))

theorem CoherentCoverCube.coverLossMatching [Finite V] (cubes : CoherentCoverCube V) :
    CoverLossMatching V := by
  constructor
  · intro q c qc m ⟨maxM, qm, cm⟩ n ⟨maxN, qn, cn⟩
    obtain ⟨cube⟩ := cubes q
    have first := cube.block_eq_singleton_of_loss ⟨c, qc⟩ ⟨maxM, qm⟩ cm
    have second := cube.block_eq_singleton_of_loss ⟨c, qc⟩ ⟨maxN, qn⟩ cn
    by_contra ne
    exact Set.disjoint_left.mp (cube.disjoint ne) (first.symm ▸ Set.mem_singleton _)
      (second.symm ▸ Set.mem_singleton _)
  · intro q c d m qc qd maxM qm cm dm
    obtain ⟨cube⟩ := cubes q
    have first := cube.block_eq_singleton_of_loss ⟨c, qc⟩ ⟨maxM, qm⟩ cm
    have second := cube.block_eq_singleton_of_loss ⟨d, qd⟩ ⟨maxM, qm⟩ dm
    exact congrArg Subtype.val (Set.singleton_injective (first.symm.trans second))

/-- Two distinct covers retain all maximal futures individually, but no common upper
bound of the covers retains them all. -/
def PairLoses (q c d : V) : Prop :=
  c ≠ d ∧ maximalFutures c = maximalFutures q ∧ maximalFutures d = maximalFutures q ∧
    ∀ z : V, c ≤ z → d ≤ z → maximalFutures z ≠ maximalFutures q

/-- The graph of pairs with an unavoidable joint loss has maximum degree one. -/
def PairLossMatching (V : Type v) [PartialOrder V] : Prop :=
  ∀ ⦃q c d e : V⦄, q ⋖ c → q ⋖ d → q ⋖ e →
    PairLoses q c d → PairLoses q c e → d = e

private theorem CoverCube.exists_block_eq_pair {q : V} (cube : CoverCube q)
    (c d e : CoverAbove q) (lost : PairLoses q c.1 d.1) (ec : e ≠ c) (ed : e ≠ d) :
    ∃ m, cube.block m = {c, d} := by
  classical
  let P : ProperCoverSubset q := ⟨{c, d}, fun full => by
    have mem : e ∈ ({c, d} : Set (CoverAbove q)) := full.symm ▸ Set.mem_univ e
    exact (Set.mem_insert_iff.mp mem).elim ec (ed ∘ Set.mem_singleton_iff.mp)⟩
  have qP := cube.le_point P
  have cP : c.1 ≤ cube.point P := cube.cover_le_point (I := P) (Set.mem_insert _ _)
  have dP : d.1 ≤ cube.point P := cube.cover_le_point (I := P)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨m, hm, gone⟩ : ∃ m ∈ maximalFutures q, m ∉ maximalFutures (cube.point P) := by
    by_contra! all
    exact lost.2.2.2 (cube.point P) cP dP (le_antisymm
      (fun _ ⟨maxM, above⟩ => ⟨maxM, qP.trans above⟩) all)
  have contained : (cube.block m).Nonempty ∧ cube.block m ⊆ {c, d} := by
    by_contra absent
    exact gone ((cube.endpoint P m).mpr ⟨hm, absent⟩)
  have properSubset (a : CoverAbove q) (ea : e ≠ a) (retained : maximalFutures a.1 = maximalFutures q) :
      ¬cube.block m ⊆ {a} := by
    intro sub
    let S : ProperCoverSubset q := ⟨{a}, singleton_proper a e ea⟩
    have mS : m ∈ maximalFutures (cube.point S) := by
      rw [cube.singleton a (I := S) rfl, retained]
      exact hm
    exact ((cube.endpoint S m).mp mS).2 ⟨contained.1, sub⟩
  have inC : c ∈ cube.block m := by
    by_contra missing
    exact properSubset d ed lost.2.2.1 fun b hb =>
      (Set.mem_insert_iff.mp (contained.2 hb)).resolve_left fun same => missing (same ▸ hb)
  have inD : d ∈ cube.block m := by
    by_contra missing
    exact properSubset c ec lost.2.1 fun b hb =>
      Set.mem_singleton_iff.mpr ((Set.mem_insert_iff.mp (contained.2 hb)).resolve_right
        fun member => missing (Set.mem_singleton_iff.mp member ▸ hb))
  exact ⟨m, le_antisymm contained.2 (Set.insert_subset inC (Set.singleton_subset_iff.mpr inD))⟩

theorem CoherentCoverCube.pairLossMatching (cubes : CoherentCoverCube V) : PairLossMatching V := by
  intro q c d e qc qd qe cd ce
  by_contra ne
  obtain ⟨cube⟩ := cubes q
  let c' : CoverAbove q := ⟨c, qc⟩
  let d' : CoverAbove q := ⟨d, qd⟩
  let e' : CoverAbove q := ⟨e, qe⟩
  have cd' : c' ≠ d' := fun eq => cd.1 (congrArg Subtype.val eq)
  have ce' : c' ≠ e' := fun eq => ce.1 (congrArg Subtype.val eq)
  have de' : d' ≠ e' := fun eq => ne (congrArg Subtype.val eq)
  obtain ⟨m, hm⟩ := cube.exists_block_eq_pair c' d' e' cd (Ne.symm ce') (Ne.symm de')
  obtain ⟨n, hn⟩ := cube.exists_block_eq_pair c' e' d' ce (Ne.symm cd') de'
  have cm : c' ∈ cube.block m := hm.symm ▸ Set.mem_insert _ _
  have cn : c' ∈ cube.block n := hn.symm ▸ Set.mem_insert _ _
  have same : m = n := by
    by_contra diff
    exact Set.disjoint_left.mp (cube.disjoint diff) cm cn
  have dIn : d' ∈ ({c', e'} : Set (CoverAbove q)) := by
    rw [← hn, ← same, hm]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact (Set.mem_insert_iff.mp dIn).elim (Ne.symm cd') (de' ∘ Set.mem_singleton_iff.mp)

end LossChecks

section TransferCube

variable {W : Type w} {V : Type v} [PartialOrder W] [Finite W] [PartialOrder V]

/-- Under a finite-source p-morphism, the maximal futures of an image are exactly
the images of the source maximal futures. -/
theorem maximalFutures_eq_image (f : W →o V) (lifts : UpLift f) (x : W) :
    maximalFutures (f x) = f '' maximalFutures x := by
  ext m
  constructor
  · rintro ⟨maxM, xm⟩
    obtain ⟨y, maxY, xy, fy⟩ := exists_maximal_lift lifts maxM xm
    exact ⟨y, ⟨maxY, xy⟩, fy⟩
  · rintro ⟨y, ⟨maxY, xy⟩, rfl⟩
    exact ⟨isMax_map_of_upLift lifts maxY, f.monotone xy⟩

/-- Transfer a cover cube along a p-morphism on the cone of its base.
Constituent maximal futures are grouped by their target image. A group stays
persistent if any constituent is persistent or uses an unselected cover.
Otherwise its block is the union of the constituent blocks on the selected covers. -/
theorem CoverCube.map_of_cone {x : W} (cube : CoverCube x) {f : Set.Ici x →o V}
    (lifts : UpLift f) (last : MaximalFiber f ⟨x, le_rfl⟩) :
    Nonempty (CoverCube (f ⟨x, le_rfl⟩)) := by
  classical
  let base : Set.Ici x := ⟨x, le_rfl⟩
  let q := f base
  have step (c : CoverAbove q) : ∃ d : CoverAbove x, f ⟨d.1, d.2.le⟩ = c.1 := by
    obtain ⟨y, cover, hit⟩ := last.exists_covBy_lift lifts c.2
    have cover' : x ⋖ y.1 :=
      ⟨cover.lt, fun z xz zy => cover.2 (c := ⟨z, xz.le⟩) xz zy⟩
    exact ⟨⟨y.1, cover'⟩, hit⟩
  choose chosen chosenHit using step
  let select : CoverAbove q ↪ CoverAbove x := ⟨chosen, by
    intro c d eq
    apply Subtype.ext
    exact (chosenHit c).symm.trans ((congrArg (fun z : CoverAbove x =>
      f ⟨z.1, z.2.le⟩) eq).trans (chosenHit d))⟩
  let selected (I : ProperCoverSubset q) : ProperCoverSubset x :=
    ⟨select '' I.1, fun full => I.2 (Set.eq_univ_of_forall fun c => by
      have mem : select c ∈ select '' I.1 := full.symm ▸ Set.mem_univ _
      obtain ⟨d, inI, eq⟩ := mem
      exact select.injective eq ▸ inI)⟩
  let world (I : ProperCoverSubset q) : Set.Ici x := ⟨cube.point (selected I), cube.le_point _⟩
  let color (n : maximalFutures x) : V := f ⟨n.1, n.2.2⟩
  have signature (z : Set.Ici x) (m : V) :
      m ∈ maximalFutures (f z) ↔
        ∃ n : maximalFutures x, color n = m ∧ z.1 ≤ n.1 := by
    rw [maximalFutures_eq_image f lifts]
    constructor
    · rintro ⟨y, ⟨maxY, zy⟩, hit⟩
      have maxY' : IsMax y.1 := fun a ya => maxY (b := ⟨a, y.2.trans ya⟩) ya
      exact ⟨⟨y.1, maxY', y.2⟩, hit, zy⟩
    · rintro ⟨n, hit, zn⟩
      exact ⟨⟨n.1, n.2.2⟩, ⟨fun _ above => n.2.1 above, zn⟩, hit⟩
  let supported (m : V) : Prop := ∀ n : maximalFutures x, color n = m →
    (cube.block n.1).Nonempty ∧ cube.block n.1 ⊆ Set.range select
  let block (m : V) : Set (CoverAbove q) :=
    if supported m then {c | ∃ n : maximalFutures x, color n = m ∧ select c ∈ cube.block n.1} else ∅
  have blockMem {m : V} {c : CoverAbove q} :
      c ∈ block m ↔ supported m ∧ ∃ n : maximalFutures x, color n = m ∧ select c ∈ cube.block n.1 := by
    by_cases h : supported m <;> simp [block, h]
  have blockLost (I : ProperCoverSubset q) {m : V} (hm : m ∈ maximalFutures q) :
      ((block m).Nonempty ∧ block m ⊆ I.1) ↔
        ∀ n : maximalFutures x, color n = m →
          (cube.block n.1).Nonempty ∧ cube.block n.1 ⊆ (selected I).1 := by
    constructor
    · rintro ⟨⟨c, hc⟩, sub⟩ n hit
      obtain ⟨nonempty, inRange⟩ := (blockMem.mp hc).1 n hit
      refine ⟨nonempty, ?_⟩
      intro e he
      obtain ⟨d, rfl⟩ := inRange he
      exact ⟨d, sub (blockMem.mpr ⟨(blockMem.mp hc).1, n, hit, he⟩), rfl⟩
    · intro each
      have sup : supported m := fun n hit =>
        ⟨(each n hit).1, (each n hit).2.trans (Set.image_subset_range _ _)⟩
      obtain ⟨n, hit, _⟩ := (signature base m).mp hm
      obtain ⟨e, he⟩ := (each n hit).1
      obtain ⟨c, _, rfl⟩ := (each n hit).2 he
      refine ⟨⟨c, blockMem.mpr ⟨sup, n, hit, he⟩⟩, ?_⟩
      intro d hd
      obtain ⟨n', hit', he'⟩ := (blockMem.mp hd).2
      obtain ⟨d', inI, eq⟩ := (each n' hit').2 he'
      exact select.injective eq ▸ inI
  refine ⟨{
    point := ⟨f ∘ world, ?_⟩
    root := ?_
    singleton := ?_
    block := block
    disjoint := ?_
    endpoint := ?_ }⟩
  · intro I J IJ
    exact f.monotone (cube.point.monotone (Set.image_mono IJ))
  · intro I empty
    have eq : world I = base := Subtype.ext (cube.root (I := selected I)
      (by change select '' I.1 = ∅; rw [empty, Set.image_empty]))
    exact congrArg f eq
  · intro I c single
    have eq : world I = ⟨(select c).1, (select c).2.le⟩ :=
      Subtype.ext (cube.singleton (I := selected I) (select c)
        (by change select '' I.1 = {select c}; rw [single, Set.image_singleton]))
    exact (congrArg f eq).trans (chosenHit c)
  · intro m n ne
    rw [Set.disjoint_left]
    intro c cm cn
    obtain ⟨a, ha, ca⟩ := (blockMem.mp cm).2
    obtain ⟨b, hb, cb⟩ := (blockMem.mp cn).2
    have different : a.1 ≠ b.1 := fun same =>
      ne (ha.symm.trans ((congrArg color (Subtype.ext same)).trans hb))
    exact Set.disjoint_left.mp (cube.disjoint different) ca cb
  · intro I m
    change m ∈ maximalFutures (f (world I)) ↔ _
    constructor
    · intro hm
      have rootM : m ∈ maximalFutures q :=
        ⟨hm.1, (f.monotone (show base ≤ world I from (world I).2)).trans hm.2⟩
      refine ⟨rootM, ?_⟩
      intro gone
      obtain ⟨n, hit, above⟩ := (signature (world I) m).mp hm
      exact ((cube.endpoint (selected I) n.1).mp ⟨n.2.1, above⟩).2
        ((blockLost I rootM).mp gone n hit)
    · rintro ⟨hm, notGone⟩
      by_contra gone
      apply notGone ((blockLost I hm).mpr ?_)
      intro n hit
      by_contra lack
      have above := ((cube.endpoint (selected I) n.1).mpr ⟨n.2, lack⟩).2
      exact gone ((signature (world I) m).mpr ⟨n, hit, above⟩)

theorem CoherentCoverCube.of_isImage (cubes : CoherentCoverCube W) (image : IsImage W V) :
    CoherentCoverCube V := by
  obtain ⟨f, lifts, onto⟩ := image
  intro q
  obtain ⟨u, rfl⟩ := onto q
  obtain ⟨x, _, hit, last⟩ := exists_le_maximalFiber f u
  obtain ⟨cube⟩ := cubes x
  let onCone : Set.Ici x →o V := f.comp (OrderHom.Subtype.val (· ∈ Set.Ici x))
  have onConeLifts : UpLift onCone := fun y _ above => by
    obtain ⟨z, zy, fz⟩ := lifts above
    exact ⟨⟨z, y.2.trans zy⟩, zy, fz⟩
  have onConeLast : MaximalFiber onCone ⟨x, le_rfl⟩ := fun _ xy same => last xy same
  exact hit ▸ cube.map_of_cone onConeLifts onConeLast

theorem CoherentCoverCube.restrict (cubes : CoherentCoverCube W) {U : Set W}
    (upper : IsUpperSet U) : CoherentCoverCube U := by
  intro u
  obtain ⟨cube⟩ := cubes u.1
  let onCone : Set.Ici u.1 →o U := ⟨fun z => ⟨z.1, upper z.2 u.2⟩, fun _ _ h => h⟩
  have onConeLifts : UpLift onCone := fun y z above =>
    ⟨⟨z.1, y.2.trans above⟩, above, Subtype.ext rfl⟩
  have onConeLast : MaximalFiber onCone ⟨u.1, le_rfl⟩ := fun y _ same =>
    show y.1 ≤ u.1 from le_of_eq (congrArg Subtype.val same)
  exact cube.map_of_cone onConeLifts onConeLast

end TransferCube

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.exists_le_maximalFiber' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.exists_le_maximalFiber

/-- info: 'Minerva.Experiments.CutLogic.MaximalFiber.lt_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.MaximalFiber.lt_map

/-- info: 'Minerva.Experiments.CutLogic.MaximalFiber.isMax' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.MaximalFiber.isMax

/-- info: 'Minerva.Experiments.CutLogic.MaximalFiber.exists_covBy_lift' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.MaximalFiber.exists_covBy_lift

/-- info: 'Minerva.Experiments.CutLogic.isMax_map_of_upLift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.isMax_map_of_upLift

/-- info: 'Minerva.Experiments.CutLogic.exists_maximal_lift' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.exists_maximal_lift

/-- info: 'Minerva.Experiments.CutLogic.mem_enabled' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.mem_enabled

/-- info: 'Minerva.Experiments.CutLogic.mem_enabled_of_le' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.mem_enabled_of_le

/-- info: 'Minerva.Experiments.CutLogic.union_mem_of_subset_enabled' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.union_mem_of_subset_enabled

/-- info: 'Minerva.Experiments.CutLogic.exists_eq_erase_carrier_of_isMax' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.exists_eq_erase_carrier_of_isMax

/-- info: 'Minerva.Experiments.CutLogic.enabled_eq_singleton_of_isMax' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.enabled_eq_singleton_of_isMax

/-- info: 'Minerva.Experiments.CutLogic.MaximalFiber.exists_coverLift_along' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.MaximalFiber.exists_coverLift_along

/-- info: 'Minerva.Experiments.CutLogic.MaximalFiber.exists_coverLift' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.MaximalFiber.exists_coverLift

/-- info: 'Minerva.Experiments.CutLogic.endpointBlockAlong_disjoint' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.endpointBlockAlong_disjoint

/-- info: 'Minerva.Experiments.CutLogic.endpointBlock_disjoint' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.endpointBlock_disjoint

/-- info: 'Minerva.Experiments.CutLogic.endpointBlockAlong_survives_iff' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.endpointBlockAlong_survives_iff

/-- info: 'Minerva.Experiments.CutLogic.endpointBlock_survives_iff' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.endpointBlock_survives_iff

/-- info: 'Minerva.Experiments.CutLogic.endpointBlockAlong_nonempty' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.endpointBlockAlong_nonempty

/-- info: 'Minerva.Experiments.CutLogic.endpointBlock_nonempty' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.endpointBlock_nonempty

/-- info: 'Minerva.Experiments.CutLogic.maximalFutures_eq_endpointBlockAlong' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.maximalFutures_eq_endpointBlockAlong

/-- info: 'Minerva.Experiments.CutLogic.maximalFutures_eq_endpointBlock' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.maximalFutures_eq_endpointBlock

/-- info: 'Minerva.Experiments.CutLogic.MaximalFiber.nonempty_coverLifts_along' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.MaximalFiber.nonempty_coverLifts_along

/-- info: 'Minerva.Experiments.CutLogic.CoverLifts.event_enabled_at' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoverLifts.event_enabled_at

/-- info: 'Minerva.Experiments.CutLogic.CoverLifts.exists_properUnion' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoverLifts.exists_properUnion

/-- info: 'Minerva.Experiments.CutLogic.CoverCube.le_point' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoverCube.le_point

/-- info: 'Minerva.Experiments.CutLogic.CoverCube.cover_le_point' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoverCube.cover_le_point

/-- info: 'Minerva.Experiments.CutLogic.MaximalFiber.nonempty_coverCube_along' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.MaximalFiber.nonempty_coverCube_along

/-- info: 'Minerva.Experiments.CutLogic.coherentCoverCube_of_isImage_upper' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.coherentCoverCube_of_isImage_upper

/-- info: 'Minerva.Experiments.CutLogic.coherentCoverCube_of_isImage' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.coherentCoverCube_of_isImage

/-- info: 'Minerva.Experiments.CutLogic.properCoverAmalgamation_iff_omit_one' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.properCoverAmalgamation_iff_omit_one

/-- info: 'Minerva.Experiments.CutLogic.CoherentCoverCube.properCoverAmalgamation' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoherentCoverCube.properCoverAmalgamation

/-- info: 'Minerva.Experiments.CutLogic.CoverCube.block_eq_singleton_of_loss' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoverCube.block_eq_singleton_of_loss

/-- info: 'Minerva.Experiments.CutLogic.CoherentCoverCube.coverLossMatching' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoherentCoverCube.coverLossMatching

/-- info: 'Minerva.Experiments.CutLogic.CoherentCoverCube.pairLossMatching' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoherentCoverCube.pairLossMatching

/-- info: 'Minerva.Experiments.CutLogic.maximalFutures_eq_image' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.maximalFutures_eq_image

/-- info: 'Minerva.Experiments.CutLogic.CoverCube.map_of_cone' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoverCube.map_of_cone

/-- info: 'Minerva.Experiments.CutLogic.CoherentCoverCube.of_isImage' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoherentCoverCube.of_isImage

/-- info: 'Minerva.Experiments.CutLogic.CoherentCoverCube.restrict' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.CutLogic.CoherentCoverCube.restrict
