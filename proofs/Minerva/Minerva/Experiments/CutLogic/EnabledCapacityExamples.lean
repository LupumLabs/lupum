import Minerva.Experiments.CutLogic.EnabledCapacity
import Mathlib.Data.Fin.VecNotation

/-!
# Sharp enabled capacities and the layered frames J₄ and J₅

The ordinal sum has a root, a first layer of `d` worlds, a pair of middle worlds,
and a pair of maxima. A Boolean four-event certificate realizes J₄. The
five-world bowtie above each first-layer world obstructs J₅ for every source,
even though all of its coherent cover cubes and elementary count tests pass.
For H₃, the root of J₂, four is both attained and a universal upper bound.
-/

namespace Minerva.Experiments.CutLogic.EnabledCapacityExamples

open MinervaOrder.FloorFamily

/-- Worlds of the complete layered order `1 ⊕ d ⊕ 2 ⊕ 2`, numbered by layer. -/
structure JWorld (d : ℕ) where
  index : Fin (d + 5)
deriving DecidableEq

namespace JWorld

instance (d : ℕ) : Fintype (JWorld d) :=
  Fintype.ofEquiv (Fin (d + 5)) ⟨JWorld.mk, JWorld.index, fun _ => rfl, fun _ => rfl⟩

def rank {d : ℕ} (x : JWorld d) : ℕ :=
  if x.index = 0 then 0 else if x.index.val ≤ d then 1 else if x.index.val ≤ d + 2 then 2 else 3

instance (d : ℕ) : PartialOrder (JWorld d) where
  le x y := x = y ∨ rank x < rank y
  le_refl _ := Or.inl rfl
  le_trans _ _ _ first second := by
    rcases first with rfl | a
    · exact second
    rcases second with rfl | b
    · exact Or.inr a
    exact Or.inr (a.trans b)
  le_antisymm _ _ first second := by
    rcases first with eq | a
    · exact eq
    rcases second with eq | b
    · exact eq.symm
    exact False.elim (Nat.lt_irrefl _ (a.trans b))

instance (d : ℕ) : DecidableRel (α := JWorld d) (· ≤ ·) :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ rank x < rank y))

instance (d : ℕ) : DecidableRel (α := JWorld d) (· < ·) := decidableLTOfDecidableLE

end JWorld

private abbrev w5 (n : Fin 10) : JWorld 5 := ⟨n⟩

private def middle5 : Bool → JWorld 5 | false => w5 6 | true => w5 7
private def peak5 : Bool → JWorld 5 | false => w5 8 | true => w5 9

private def bowtie5 : BowtieAt (w5 1) where
  middle := middle5
  peak := peak5
  middle_inj := by intro a b; revert a b; decide
  peak_inj := by intro a b; revert a b; decide
  cover := by
    intro i
    exact ⟨by revert i; decide, fun y low high => by revert i y low high; decide⟩
  below := by decide
  maximal := by intro i x; revert i x; decide
  exhaustive := by decide

/-- The ten-world J₅ is excluded for every punctured antimatroid. -/
theorem not_isImage_J5 {α : Type*} [DecidableEq α] {A : Family α} (anti : Antimatroid A) :
    ¬ IsImage (FeasiblePunctured A) (JWorld 5) := by
  let siblings : Finset (JWorld 5) := {w5 2, w5 3, w5 4, w5 5}
  have cover (v : JWorld 5) (hv : v = w5 1 ∨ v ∈ siblings) : w5 0 ⋖ v :=
    ⟨by revert v hv; decide, fun y low high => by revert v y hv low high; decide⟩
  exact not_isImage_of_bowtie_siblings anti (cover _ (Or.inl rfl)) bowtie5 siblings
    (fun v hv => ⟨cover _ (Or.inr hv), by revert v hv; decide⟩) (by decide)

/-- The immediate successors of a world of J₅. -/
def covers5 (q : JWorld 5) : Finset (JWorld 5) :=
  Finset.univ.filter fun c => c.rank = q.rank + 1

theorem covers5_spec (q c : JWorld 5) : c ∈ covers5 q ↔ q ⋖ c := by
  have all : ∀ q c : JWorld 5, c ∈ covers5 q ↔
      q < c ∧ ∀ v : JWorld 5, q < v → ¬v < c := by decide
  exact (all q c).trans ⟨fun h => ⟨h.1, fun v => h.2 v⟩,
    fun h => ⟨h.lt, fun _ a b => h.2 a b⟩⟩

private def pt5 (q : JWorld 5) (s : Finset (JWorld 5)) : JWorld 5 :=
  if h : s.Nonempty then
    if s.card = 1 then ⟨(s.image JWorld.index).min' (h.image _)⟩ else w5 6
  else q

private def block5 (q m : JWorld 5) : Finset (JWorld 5) :=
  if q.rank = 2 ∧ m = w5 8 then {w5 9}
  else if q.rank = 2 ∧ m = w5 9 then {w5 8}
  else ∅

private def maximal5 (q : JWorld 5) : Prop := ∀ v : JWorld 5, q ≤ v → v ≤ q

private instance (q : JWorld 5) : Decidable (maximal5 q) :=
  inferInstanceAs (Decidable (∀ v : JWorld 5, q ≤ v → v ≤ q))

set_option maxRecDepth 10000 in
/-- Every world of J₅ admits a coherent cover cube, including the exact
maximal-future equations for all proper cover subsets at its five-way root. -/
theorem coherentCoverCube_J5 : CoherentCoverCube (JWorld 5) := by
  have orderOK : ∀ q, ∀ s t : (covers5 q).powerset,
      s.val ⊆ t.val → t.val ≠ covers5 q → pt5 q s.val ≤ pt5 q t.val := by decide
  have rootOK : ∀ q, pt5 q ∅ = q := by decide
  have singleOK : ∀ q c, pt5 q {c} = c := by decide
  have disjointOK : ∀ q m n c, m ≠ n → c ∈ block5 q m → c ∉ block5 q n := by decide
  have validBlock : ∀ q m, block5 q m ⊆ covers5 q := by decide
  have endpointOK : ∀ q, ∀ s : (covers5 q).powerset, s.val ≠ covers5 q → ∀ m,
      (maximal5 m ∧ pt5 q s.val ≤ m) ↔
      (maximal5 m ∧ q ≤ m) ∧ ¬((block5 q m).Nonempty ∧ block5 q m ⊆ s.val) := by decide
  intro q
  classical
  let rep (I : ProperCoverSubset q) := I.1.toFinset.image Subtype.val
  have selected (I : ProperCoverSubset q) (c : CoverAbove q) : c.val ∈ rep I ↔ c ∈ I.val := by
    simp [rep, c.property]
  have allowed (I : ProperCoverSubset q) : rep I ∈ (covers5 q).powerset := by
    apply Finset.mem_powerset.mpr
    intro v hv
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hv
    exact (covers5_spec _ _).mpr c.property
  have proper (I : ProperCoverSubset q) : rep I ≠ covers5 q := by
    intro all
    exact I.2 (Set.eq_univ_of_forall fun c => (selected I c).mp
      (all ▸ (covers5_spec _ _).mpr c.property))
  let blocks (m : JWorld 5) : Set (CoverAbove q) := {c | c.val ∈ block5 q m}
  refine ⟨⟨⟨fun I => pt5 q (rep I), ?_⟩, ?_, ?_, blocks, ?_, ?_⟩⟩
  · intro I J sub
    exact orderOK q ⟨_, allowed I⟩ ⟨_, allowed J⟩
      (Finset.image_subset_image (fun c hc => Set.mem_toFinset.mpr (sub (Set.mem_toFinset.mp hc))))
      (proper J)
  · intro I empty
    change pt5 q (rep I) = q
    simpa [rep, empty] using rootOK q
  · intro I c single
    change pt5 q (rep I) = c.val
    simpa [rep, single] using singleOK q c.val
  · intro m n diff
    exact Set.disjoint_left.mpr fun c h => disjointOK q m n c.val diff h
  · intro I m
    have active : (blocks m).Nonempty ↔ (block5 q m).Nonempty :=
      ⟨fun ⟨c, h⟩ => ⟨c.val, h⟩, fun ⟨v, h⟩ => ⟨⟨v, (covers5_spec _ _).mp (validBlock q m h)⟩, h⟩⟩
    have sub : blocks m ⊆ I.val ↔ block5 q m ⊆ rep I := by
      constructor
      · intro h v hv
        let c : CoverAbove q := ⟨v, (covers5_spec _ _).mp (validBlock q m hv)⟩
        exact (selected I c).mpr (h (show c ∈ blocks m from hv))
      · intro h c hc
        exact (selected I c).mp (h hc)
    change (IsMax m ∧ pt5 q (rep I) ≤ m) ↔ (IsMax m ∧ q ≤ m) ∧ _
    rw [active, sub]
    exact endpointOK q ⟨_, allowed I⟩ (proper I) m

/-- Values of the elementary two-child recursion on J₅. -/
def elementaryBound (q : JWorld 5) : ℕ := 2 ^ (3 - q.rank)

/-- The elementary bound has the required terminal and recursive values, and
both the degree and every sibling-neighbor test accept J₅. -/
theorem elementaryCounts_J5 : ∀ q : JWorld 5,
    ((covers5 q = ∅ → elementaryBound q = 1) ∧
      (∀ a ∈ covers5 q, ∀ b ∈ covers5 q, a ≠ b →
        elementaryBound q = elementaryBound a + elementaryBound b)) ∧
    (covers5 q).card ≤ elementaryBound q ∧
    ∀ c ∈ covers5 q, (covers5 q).card - 1 ≤ elementaryBound c := by decide

/-- The coherent cube assignments and elementary numerical bounds coexist in
a frame excluded from the images of all punctured antimatroids. -/
theorem J5_separation {α : Type*} [DecidableEq α] {A : Family α} (anti : Antimatroid A) :
    CoherentCoverCube (JWorld 5) ∧
    (∀ q : JWorld 5, (covers5 q).card ≤ elementaryBound q ∧
      ∀ c ∈ covers5 q, (covers5 q).card - 1 ≤ elementaryBound c) ∧
    ¬ IsImage (FeasiblePunctured A) (JWorld 5) :=
  ⟨coherentCoverCube_J5, fun q => (elementaryCounts_J5 q).2, not_isImage_J5 anti⟩

/-- The full four-event feasible family. -/
abbrev fourCube : Family (Fin 4) := (Finset.univ : Finset (Fin 4)).powerset

/-- The positive control uses the full Boolean antimatroid on four events. -/
theorem fourCube_antimatroid : Antimatroid fourCube ∧ Rooted fourCube := by decide

/-- The certificate label in numeric event-mask order. -/
def label4 (x : FeasiblePunctured fourCube) : JWorld 4 :=
  let mask := (if 0 ∈ x.1 then 1 else 0) + (if 1 ∈ x.1 then 2 else 0) +
    (if 2 ∈ x.1 then 4 else 0) + (if 3 ∈ x.1 then 8 else 0)
  ⟨(![0, 1, 2, 8, 3, 5, 6, 8, 4, 6, 5, 8, 7, 7, 7] : Fin 15 → Fin 9)
    (Fin.ofNat 15 mask)⟩

/-- The source futures of this explicit labelling realize exactly the target
futures, including above units and the pairs sent directly to maxima. -/
theorem J4_principalFuture : ∀ x : FeasiblePunctured fourCube, ∀ q : JWorld 4,
    (∃ y : FeasiblePunctured fourCube, x ≤ y ∧ label4 y = q) ↔ label4 x ≤ q := by decide

theorem isImage_J4 : IsImage (FeasiblePunctured fourCube) (JWorld 4) := by
  have onto : ∀ q : JWorld 4, ∃ x : FeasiblePunctured fourCube, label4 x = q := by decide
  refine ⟨⟨label4, ?_⟩, ?_, onto⟩
  · intro x y below
    exact (J4_principalFuture x _).mp ⟨y, below, rfl⟩
  · intro x q below
    exact (J4_principalFuture x q).mpr below

section Gated

set_option maxRecDepth 10000

/-- Event four opens the full Boolean J₄ witness. Before it, only event zero can occur. -/
def gatedJ4 : Family (Fin 5) :=
  (Finset.univ : Finset (Fin 5)).powerset.filter fun s => 4 ∈ s ∨ s ⊆ {0}

private def forgetGate (x : FeasiblePunctured gatedJ4) : Finset (Fin 4) :=
  Finset.univ.filter fun i => i.castSucc ∈ x.1

/-- Remove the gate and use the original J₄ certificate. -/
def gatedJ4Label (x : FeasiblePunctured gatedJ4) : JWorld 4 :=
  label4 ⟨forgetGate x, by revert x; decide⟩

theorem gatedJ4_principalFuture : ∀ x : FeasiblePunctured gatedJ4, ∀ q : JWorld 4,
    (∃ y : FeasiblePunctured gatedJ4, x ≤ y ∧ gatedJ4Label y = q) ↔ gatedJ4Label x ≤ q := by
  decide

def gatedJ4Map : FeasiblePunctured gatedJ4 →o JWorld 4 :=
  ⟨gatedJ4Label, fun _ y below => (gatedJ4_principalFuture _ _).mp ⟨y, below, rfl⟩⟩

/-- At the nonmaximal representative ∅ of the target root, the direct lift
{0} has all three siblings but only the gate enabled. -/
theorem gatedJ4_sibling_counterexample :
    let X : FeasiblePunctured gatedJ4 := ⟨∅, by decide⟩
    let Y : FeasiblePunctured gatedJ4 := ⟨{0}, by decide⟩
    let siblings : Finset (JWorld 4) := {⟨2⟩, ⟨3⟩, ⟨4⟩}
    Antimatroid gatedJ4 ∧ Rooted gatedJ4 ∧
    MinervaOrder.ResidualReindexing.UpLift gatedJ4Map ∧ Function.Surjective gatedJ4Map ∧
    ¬ MaximalFiber gatedJ4Map X ∧ X ⋖ Y ∧ gatedJ4Map X ⋖ gatedJ4Map Y ∧
    (∀ c, c ∈ siblings ↔ gatedJ4Map X ⋖ c ∧ c ≠ gatedJ4Map Y) ∧
    siblings.card = 3 ∧ enabled gatedJ4 Y.1 = {4} ∧ (enabled gatedJ4 Y.1).card < siblings.card := by
  dsimp only
  refine ⟨by decide, by decide, fun {x q} h => (gatedJ4_principalFuture x q).mpr h, ?_, ?_,
    ⟨by decide, fun z => by revert z; decide⟩, ⟨by decide, fun z => by revert z; decide⟩,
    ?_, by decide, by decide, by decide⟩
  · change ∀ q : JWorld 4, ∃ x : FeasiblePunctured gatedJ4, gatedJ4Label x = q
    decide
  · intro last
    let afterGate : FeasiblePunctured gatedJ4 := ⟨{4}, by decide⟩
    exact (by decide : ¬({4} : Finset (Fin 5)) ⊆ ∅)
      (last (y := afterGate) (by decide) (by decide))
  · have all : ∀ c : JWorld 4, c ∈ ({⟨2⟩, ⟨3⟩, ⟨4⟩} : Finset (JWorld 4)) ↔
        ((⟨0⟩ : JWorld 4) < c ∧ ∀ z : JWorld 4, (⟨0⟩ : JWorld 4) < z → ¬z < c) ∧
        c ≠ ⟨1⟩ := by decide
    intro c
    exact (all c).trans ⟨fun h => ⟨⟨h.1.1, fun z => h.1.2 z⟩, h.2⟩,
      fun h => ⟨⟨h.1.lt, fun _ a b => h.1.2 a b⟩, h.2⟩⟩

end Gated

/-- The upper bound three is attained in the J₄ certificate above a singleton. -/
theorem bowtie_capacity_attained :
    ∃ (f : FeasiblePunctured fourCube →o JWorld 4) (X : FeasiblePunctured fourCube),
      MinervaOrder.ResidualReindexing.UpLift f ∧ Function.Surjective f ∧
      MaximalFiber f X ∧ Nonempty (BowtieAt (f X)) ∧ (enabled fourCube X.1).card = 3 := by
  let f : FeasiblePunctured fourCube →o JWorld 4 :=
    ⟨label4, fun _ y h => (J4_principalFuture _ _).mp ⟨y, h, rfl⟩⟩
  let X : FeasiblePunctured fourCube := ⟨{0}, by decide⟩
  let middle : Bool → JWorld 4 := fun b => if b then ⟨6⟩ else ⟨5⟩
  let peak : Bool → JWorld 4 := fun b => if b then ⟨8⟩ else ⟨7⟩
  refine ⟨f, X, fun {x q} h => (J4_principalFuture x q).mpr h, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change ∀ q : JWorld 4, ∃ x : FeasiblePunctured fourCube, label4 x = q
    decide
  · intro Y; revert Y; decide
  · exact middle
  · exact peak
  · intro i j; revert i j; decide
  · intro i j; revert i j; decide
  · intro i
    exact ⟨by revert i; decide, fun y low high => by revert i y low high; decide⟩
  · decide
  · intro i y; revert i y; decide
  · decide
  · decide

/-- A world of H₃ indexed in layer order, from root zero to maxima five and six. -/
abbrev w2 (n : Fin 7) : JWorld 2 := ⟨n⟩

private def first2 : Bool → JWorld 2 | false => w2 1 | true => w2 2
private def middle2 : Bool → JWorld 2 | false => w2 3 | true => w2 4
private def peak2 : Bool → JWorld 2 | false => w2 5 | true => w2 6

private def childBowtie2 (b : Bool) : BowtieAt (first2 b) where
  middle := middle2
  peak := peak2
  middle_inj := by intro i j; revert i j; decide
  peak_inj := by intro i j; revert i j; decide
  cover := by
    intro i
    exact ⟨by revert b i; decide, fun y low high => by revert b i y low high; decide⟩
  below := by decide
  maximal := by intro i x; revert i x; decide
  exhaustive := by revert b; decide

/-- The root of H₃ has enabled capacity at most four for every source size. -/
theorem H3_enabled_le_four {α : Type*} [DecidableEq α] {A : Family α}
    {f : FeasiblePunctured A →o JWorld 2} (anti : Antimatroid A)
    (lifts : MinervaOrder.ResidualReindexing.UpLift f) {X : FeasiblePunctured A}
    (last : MaximalFiber f X) (root : f X = w2 0) : (enabled A X.1).card ≤ 4 := by
  have first (i : Bool) : w2 0 ⋖ first2 i :=
    ⟨by revert i; decide, fun y low high => by revert i y low high; decide⟩
  exact enabled_card_le_four_of_aligned_bowties anti lifts last
    (root ▸ first false) (root ▸ first true) (by decide)
    (childBowtie2 false) (childBowtie2 true) (fun _ => rfl)

/-- Collapse the four first-layer labels of J₄ to the two labels of H₃. -/
def labelH3 (x : FeasiblePunctured fourCube) : JWorld 2 :=
  ⟨(![0, 1, 1, 2, 2, 3, 4, 5, 6] : Fin 9 → Fin 7) (label4 x).index⟩

theorem H3_principalFuture : ∀ x : FeasiblePunctured fourCube, ∀ q : JWorld 2,
    (∃ y : FeasiblePunctured fourCube, x ≤ y ∧ labelH3 y = q) ↔ labelH3 x ≤ q := by decide

/-- The Boolean four-event source attains the upper bound at its empty set. -/
theorem H3_capacity_attained :
    ∃ (f : FeasiblePunctured fourCube →o JWorld 2) (X : FeasiblePunctured fourCube),
      MinervaOrder.ResidualReindexing.UpLift f ∧ Function.Surjective f ∧
      MaximalFiber f X ∧ f X = w2 0 ∧ (enabled fourCube X.1).card = 4 := by
  let f : FeasiblePunctured fourCube →o JWorld 2 :=
    ⟨labelH3, fun _ y h => (H3_principalFuture _ _).mp ⟨y, h, rfl⟩⟩
  let X : FeasiblePunctured fourCube := ⟨∅, by decide⟩
  refine ⟨f, X, fun {x q} h => (H3_principalFuture x q).mpr h, ?_, ?_, by decide, by decide⟩
  · change ∀ q : JWorld 2, ∃ x : FeasiblePunctured fourCube, labelH3 x = q
    decide
  · intro Y; revert Y; decide

end Minerva.Experiments.CutLogic.EnabledCapacityExamples

/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.not_isImage_J5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.not_isImage_J5
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.covers5_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.covers5_spec
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.coherentCoverCube_J5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.coherentCoverCube_J5
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.elementaryCounts_J5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.elementaryCounts_J5
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.J5_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.J5_separation
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.fourCube_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.fourCube_antimatroid
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.J4_principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.J4_principalFuture
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.isImage_J4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.isImage_J4
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.bowtie_capacity_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.bowtie_capacity_attained
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.H3_enabled_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.H3_enabled_le_four
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.H3_principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.H3_principalFuture
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.H3_capacity_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.H3_capacity_attained

/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.gatedJ4_principalFuture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.gatedJ4_principalFuture
/-- info: 'Minerva.Experiments.CutLogic.EnabledCapacityExamples.gatedJ4_sibling_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.EnabledCapacityExamples.gatedJ4_sibling_counterexample
