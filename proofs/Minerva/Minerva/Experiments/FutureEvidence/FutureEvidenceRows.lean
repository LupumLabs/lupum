import MinervaOrder.FutureEvidenceLoci
import Mathlib.Data.Finset.Preimage

/-!
# Dependent row selection from argument equality loci

The total display is the existing `FunctorToTypesSlice.totalFunctor` of an
actual functor on the category of elements. A selected row lives over the
selected argument's future cone. Matching aligns the dependent fibre at each
emitted birth; a profile of the total display is not a premise or a substitute.
-/

namespace MinervaOrder.FutureEvidence.Seeds

open CategoryTheory FunctorToTypesSlice

universe u

section Cells

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- Make the actual total-display fibre explicit when forming a dependent cell. -/
def dependentCell (D : A.Elements ⥤ Type u) {w : C} (a : A.obj w)
    (d : D.obj ⟨w, a⟩) : (totalFunctor D).obj w := ⟨a, d⟩

theorem dependentCell_injective (D : A.Elements ⥤ Type u) {w : C} (a : A.obj w) :
    Function.Injective (dependentCell D a) := by
  intro d e h
  exact (Sigma.mk.inj h).2.eq

theorem map_dependentCell (D : A.Elements ⥤ Type u) {v w : C}
    (f : v ⟶ w) {a : A.obj v} {b : A.obj w} (same : A.map f a = b)
    (d : D.obj ⟨v, a⟩) :
    (totalFunctor D).map f (dependentCell D a d) =
      dependentCell D b (D.map (CategoryOfElements.homMk _ _ f same) d) := by
  subst b
  rfl

end Cells

variable {W : Type u} [Preorder W] {A : W ⥤ Type u}

/-- The worlds reachable from a selected root, with their existing preorder. -/
abbrev Cone (root : W) := { w : W // root ≤ w }

def coneRoot (root : W) : Cone root := ⟨root, le_refl root⟩

/-- Follow the actual transported argument, retaining its dependent index. -/
def argumentCone {root : W} (a : A.obj root) : Cone root ⥤ A.Elements where
  obj w := ⟨w.val, move A w.property a⟩
  map {v _} f := CategoryOfElements.homMk _ _ (homOfLE (leOfHom f))
    (move_move A v.property (leOfHom f) a)
  map_id _ := CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)

abbrev rowDisplay (D : A.Elements ⥤ Type u) {root : W} (a : A.obj root) :=
  argumentCone a ⋙ D

/-- A supplied argument equality determines the actual target fibre of transport. -/
theorem move_dependentCell (D : A.Elements ⥤ Type u) {v w : W}
    (h : v ≤ w) {a : A.obj v} {b : A.obj w} (same : move A h a = b)
    (d : D.obj ⟨v, a⟩) :
    move (totalFunctor D) h (dependentCell D a d) =
      dependentCell D b (D.map (CategoryOfElements.homMk _ _ (homOfLE h) same) d) := by
  subst b
  rfl

def Seed.argument {root : W} {D : A.Elements ⥤ Type u}
    (s : Seed (totalFunctor D) root) : Seed A root :=
  ⟨s.birth, s.after, s.value.1⟩

variable {D : A.Elements ⥤ Type u} {root : W}

theorem row_move_cell {v : W} (a : A.obj v) {w z : Cone v} (h : w ≤ z)
    (d : (rowDisplay D a).obj w) :
    move (totalFunctor D) h (dependentCell D (move A w.property a) d) =
      dependentCell D (move A z.property a) (move (rowDisplay D a) h d) :=
  move_dependentCell D h (move_move A w.property h a) d

/-- Semantic row selection needs no finite-basis premise. -/
noncomputable def nativeRow (R : Behavior (totalFunctor D) root) (q : Seed A root) :
    Behavior (rowDisplay D q.value) (coneRoot q.birth) := by
  classical
  refine ⟨fun {w} _ => (R.app (homOfLE (q.after.trans w.property))).preimage
    (dependentCell D (move A w.property q.value)) (dependentCell_injective D _).injOn, ?_⟩
  intro w z f g d hd
  apply Finset.mem_preimage.mpr
  have transported := R.transport (homOfLE (q.after.trans w.property))
    (homOfLE (leOfHom g)) (Finset.mem_preimage.mp hd)
  exact (row_move_cell q.value (leOfHom g) d) ▸ transported

@[simp]
theorem mem_nativeRow (R : Behavior (totalFunctor D) root) (q : Seed A root)
    {w : Cone q.birth} (f : coneRoot q.birth ⟶ w) (d : (rowDisplay D q.value).obj w) :
    d ∈ (nativeRow R q).app f ↔
      dependentCell D (move A w.property q.value) d ∈
        R.app (homOfLE (q.after.trans w.property)) := by
  dsimp only [nativeRow]
  exact Finset.mem_preimage

/-- Each matching birth supplies a witness already in the selected dependent fibre. -/
def rowMatch (s : Seed (totalFunctor D) root) (q : Seed A root)
    (m : Match s.argument q) : Seed (rowDisplay D q.value) (coneRoot q.birth) where
  birth := ⟨m.birth, m.right⟩
  after := m.right
  value := D.map (CategoryOfElements.homMk _ _ (homOfLE m.left) m.same) s.value.2

theorem rowMatch_cell (s : Seed (totalFunctor D) root) (q : Seed A root)
    (m : Match s.argument q) :
    dependentCell D (move A m.right q.value) (rowMatch s q m).value =
      move (totalFunctor D) m.left s.value :=
  (move_dependentCell D m.left m.same s.value.2).symm

def selectPair (s : Seed (totalFunctor D) root) (q : Seed A root)
    (locus : Locus s.argument q) : List (Seed (rowDisplay D q.value) (coneRoot q.birth)) :=
  locus.basis.map (rowMatch s q)

theorem selectPair_realizes (s : Seed (totalFunctor D) root) (q : Seed A root)
    (locus : Locus s.argument q) :
    denote (selectPair s q locus) = nativeRow s.trajectory q := by
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro d
  rw [mem_denote, mem_nativeRow, Seed.mem_trajectory]
  constructor
  · rintro ⟨out, member, h, hd⟩
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp member
    refine ⟨m.left.trans h, ?_⟩
    calc
      move (totalFunctor D) (m.left.trans h) s.value =
          move (totalFunctor D) h (move (totalFunctor D) m.left s.value) :=
        (move_move _ _ _ _).symm
      _ = move (totalFunctor D) h
          (dependentCell D (move A m.right q.value) (rowMatch s q m).value) := by
        exact congrArg (move (totalFunctor D) (show m.birth ≤ w.val from h))
          (rowMatch_cell s q m).symm
      _ = dependentCell D (move A w.property q.value) d := by
        rw [row_move_cell q.value h, hd]
  · rintro ⟨hs, same⟩
    have indices : move A hs s.value.1 = move A w.property q.value :=
      congrArg Sigma.fst same
    obtain ⟨m, hm, h⟩ := (locus.cover w.val hs w.property).mp indices
    refine ⟨rowMatch s q m, List.mem_map.mpr ⟨m, hm, rfl⟩, h, ?_⟩
    apply dependentCell_injective D (move A w.property q.value)
    calc
      dependentCell D (move A w.property q.value)
          (move (rowDisplay D q.value) h (rowMatch s q m).value) =
          move (totalFunctor D) h
            (dependentCell D (move A m.right q.value) (rowMatch s q m).value) :=
        (row_move_cell q.value h _).symm
      _ = move (totalFunctor D) h (move (totalFunctor D) m.left s.value) := by
        rw [rowMatch_cell]
      _ = dependentCell D (move A w.property q.value) d := by
        rw [move_move]
        exact same

def selectRow (loci : LocusProvider A root) (p : List (Seed (totalFunctor D) root))
    (q : Seed A root) : List (Seed (rowDisplay D q.value) (coneRoot q.birth)) :=
  p.flatMap fun s => selectPair s q (loci s.argument q)

/-- Complete finite-seed elimination, with the actual dependent endpoint retained. -/
theorem selectRow_realizes (loci : LocusProvider A root)
    (p : List (Seed (totalFunctor D) root)) (q : Seed A root) :
    denote (selectRow loci p q) = nativeRow (denote p) q := by
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro d
  have member : d ∈ (denote (selectRow loci p q)).app f ↔
      ∃ s ∈ p, d ∈ (denote (selectPair s q (loci s.argument q))).app f := by
    simp only [mem_denote, selectRow, List.mem_flatMap]
    aesop
  rw [member]
  simp_rw [selectPair_realizes, mem_nativeRow, Seed.mem_trajectory]
  exact (mem_denote p _ _).symm

/-- An exact occurrence count, before deduplication or any representation costs. -/
theorem selectRow_length (loci : LocusProvider A root)
    (p : List (Seed (totalFunctor D) root)) (q : Seed A root) :
    (selectRow loci p q).length = (p.map fun s => (loci s.argument q).basis.length).sum := by
  simp [selectRow, selectPair, List.length_flatMap]

theorem selectRow_respects_denotation (loci loci' : LocusProvider A root)
    (p p' : List (Seed (totalFunctor D) root)) (q : Seed A root)
    (same : denote p = denote p') :
    denote (selectRow loci p q) = denote (selectRow loci' p' q) := by
  rw [selectRow_realizes, selectRow_realizes, same]

/-- The same semantic row in the original category of elements. -/
noncomputable def graphRow (R : Behavior (totalFunctor D) root) (q : Seed A root) :
    Behavior D (A.elementsMk q.birth q.value) := by
  classical
  refine ⟨fun {w} f => (R.app (homOfLE (q.after.trans (leOfHom f.val)))).preimage
    (dependentCell D w.2) (dependentCell_injective D _).injOn, ?_⟩
  intro w z f g d hd
  apply Finset.mem_preimage.mpr
  have transported := R.transport (homOfLE (q.after.trans (leOfHom f.val)))
    g.val (Finset.mem_preimage.mp hd)
  have aligned := move_dependentCell D (leOfHom g.val) g.property d
  exact aligned ▸ transported

@[simp]
theorem mem_graphRow (R : Behavior (totalFunctor D) root) (q : Seed A root)
    {w : A.Elements} (f : A.elementsMk q.birth q.value ⟶ w) (d : D.obj w) :
    d ∈ (graphRow R q).app f ↔
      dependentCell D w.2 d ∈ R.app (homOfLE (q.after.trans (leOfHom f.val))) := by
  dsimp only [graphRow]
  exact Finset.mem_preimage

def argumentRoot (q : Seed A root) :
    A.elementsMk q.birth q.value ⟶ (argumentCone q.value).obj (coneRoot q.birth) :=
  CategoryOfElements.homMk _ _ (homOfLE (le_refl q.birth)) rfl

/-- The cone representation selects precisely the original native dependent row. -/
theorem nativeRow_eq_graphRow (R : Behavior (totalFunctor D) root) (q : Seed A root) :
    nativeRow R q = ((graphRow R q).restrict (argumentRoot q)).precompose
      (argumentCone q.value) := by
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro d
  change (d ∈ (nativeRow R q).app f) ↔
    (d ∈ (graphRow R q).app (argumentRoot q ≫ (argumentCone q.value).map f))
  exact (mem_nativeRow R q f d).trans
    (mem_graphRow R q (argumentRoot q ≫ (argumentCone q.value).map f) d).symm

theorem selectRow_realizes_graphRow (loci : LocusProvider A root)
    (p : List (Seed (totalFunctor D) root)) (q : Seed A root) :
    denote (selectRow loci p q) = ((graphRow (denote p) q).restrict
      (argumentRoot q)).precompose (argumentCone q.value) := by
  rw [selectRow_realizes, nativeRow_eq_graphRow]

end MinervaOrder.FutureEvidence.Seeds

/-- info: 'MinervaOrder.FutureEvidence.Seeds.argumentCone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.argumentCone
/-- info: 'MinervaOrder.FutureEvidence.Seeds.dependentCell_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.dependentCell_injective

/-- info: 'MinervaOrder.FutureEvidence.Seeds.map_dependentCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.map_dependentCell
/-- info: 'MinervaOrder.FutureEvidence.Seeds.move_dependentCell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.move_dependentCell
/-- info: 'MinervaOrder.FutureEvidence.Seeds.row_move_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.row_move_cell
/-- info: 'MinervaOrder.FutureEvidence.Seeds.mem_nativeRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.mem_nativeRow
/-- info: 'MinervaOrder.FutureEvidence.Seeds.rowMatch_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.rowMatch_cell
/-- info: 'MinervaOrder.FutureEvidence.Seeds.selectPair_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.selectPair_realizes
/-- info: 'MinervaOrder.FutureEvidence.Seeds.selectRow_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.selectRow_realizes
/-- info: 'MinervaOrder.FutureEvidence.Seeds.selectRow_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.selectRow_length
/-- info: 'MinervaOrder.FutureEvidence.Seeds.selectRow_respects_denotation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.selectRow_respects_denotation
/-- info: 'MinervaOrder.FutureEvidence.Seeds.mem_graphRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.mem_graphRow
/-- info: 'MinervaOrder.FutureEvidence.Seeds.nativeRow_eq_graphRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.nativeRow_eq_graphRow
/-- info: 'MinervaOrder.FutureEvidence.Seeds.selectRow_realizes_graphRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.selectRow_realizes_graphRow
