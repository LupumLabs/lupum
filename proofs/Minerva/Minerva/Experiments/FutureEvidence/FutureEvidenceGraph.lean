import Minerva.Experiments.FutureEvidence.FutureEvidenceRows
import MinervaOrder.FutureEvidenceDependentFamily

/-!
# Compatible native dependent rows and their graph

This uses the existing `FutureFamily` carrier. Pointwise finiteness is needed
only to construct a graph from all rows. Neither this semantic construction
nor its inverse assumes finite seed realizers or a finite profile.
The semantic theorem works over arbitrary base categories; only its bridge
to the existing finite-seed constructor uses preorder worlds.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice Seeds

universe u

variable {W : Type u} [Category.{u} W] {A : W ⥤ Type u}
  {D : A.Elements ⥤ Type u} {root : W}

/-- Semantic graph elimination gives a compatible family of whole native rows. -/
noncomputable def graphRows (R : Behavior (totalFunctor D) root) :
    FutureFamily (CategoryOfElements.π A) (diagram D) root := by
  classical
  refine ⟨fun {w} f => ⟨fun {z} g => (R.app (f ≫ g.val)).preimage
    (dependentCell D z.2) (dependentCell_injective D _).injOn, ?_⟩, ?_⟩
  · intro z t g h d hd
    have transported := R.transport (f ≫ g.val) h.val (Finset.mem_preimage.mp hd)
    apply Finset.mem_preimage.mpr
    have aligned := map_dependentCell D h.val h.property d
    have alignedMember : dependentCell D t.2 (D.map h d) ∈ R.app ((f ≫ g.val) ≫ h.val) :=
      aligned ▸ transported
    have associated := congrArg (fun k => R.app k) (Category.assoc f g.val h.val)
    exact associated ▸ alignedMember
  · intro w z f g
    apply Behavior.ext
    intro t h
    change (R.app (f ≫ (g ≫ h).val)).preimage (dependentCell D t.2)
      (dependentCell_injective D _).injOn =
      (R.app ((f ≫ g.val) ≫ h.val)).preimage (dependentCell D t.2)
        (dependentCell_injective D _).injOn
    simp only [CategoryOfElements.comp_val, Category.assoc]
    rfl

@[simp]
theorem mem_graphRows (R : Behavior (totalFunctor D) root)
    {v w : A.Elements} (f : root ⟶ v.1) (g : v ⟶ w) (d : D.obj w) :
    d ∈ (graphRows R |>.app (d := v) f).app g ↔
      dependentCell D w.2 d ∈ R.app (f ≫ g.val) := by
  dsimp only [graphRows]
  exact Finset.mem_preimage

theorem graphRows_restrict (R : Behavior (totalFunctor D) root) {later : W}
    (h : root ⟶ later) : graphRows (R.restrict h) = (graphRows R).restrict h := by
  apply FutureFamily.ext
  intro w f
  apply Behavior.ext
  intro z g
  simp only [graphRows, Behavior.restrict, FutureFamily.restrict, Category.assoc]

/-- The executable row theorem targets a row of the existing compatible-family carrier. -/
theorem selectRow_realizes_family {V : Type u} [Preorder V] {B : V ⥤ Type u}
    {E : B.Elements ⥤ Type u} {r : V} (loci : LocusProvider B r)
    (p : List (Seed (totalFunctor E) r)) (q : Seed B r) :
    denote (selectRow loci p q) = (((graphRows (denote p)).app
      (d := B.elementsMk q.birth q.value) (homOfLE q.after)).restrict
        (argumentRoot q)).precompose (argumentCone q.value) := by
  rw [selectRow_realizes_graphRow]
  rfl

variable [∀ w, Finite (A.obj w)]

/-- Pointwise finiteness of arguments makes each current graph component finite. -/
noncomputable def nativeGraph
    (rows : FutureFamily (CategoryOfElements.π A) (diagram D) root) :
    Behavior (totalFunctor D) root := by
  classical
  letI : ∀ w, Fintype (A.obj w) := fun w => Fintype.ofFinite (A.obj w)
  refine ⟨fun {w} f => Finset.univ.sigma
    (fun a => (rows.app (d := A.elementsMk w a) f).app (𝟙 _)), ?_⟩
  intro w z f g pair member
  obtain ⟨a, d⟩ := pair
  have hd := (Finset.mem_sigma.mp member).2
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  let k : A.elementsMk w a ⟶ A.elementsMk z (A.map g a) :=
    CategoryOfElements.homMk _ _ g rfl
  have propagated := (rows.app (d := A.elementsMk w a) f).transport (𝟙 _) k hd
  have compatible := congrArg (fun r : Behavior D (A.elementsMk z (A.map g a)) =>
    r.app (𝟙 _)) (rows.naturality (d := A.elementsMk w a) f k)
  change (rows.app (d := A.elementsMk w a) f).app (k ≫ 𝟙 _) =
    (rows.app (d := A.elementsMk z (A.map g a)) (f ≫ g)).app (𝟙 _) at compatible
  change D.map k d ∈ (rows.app (d := A.elementsMk z (A.map g a)) (f ≫ g)).app (𝟙 _)
  exact compatible ▸ (by simpa only [Category.id_comp, Category.comp_id] using propagated)

@[simp]
theorem mem_nativeGraph
    (rows : FutureFamily (CategoryOfElements.π A) (diagram D) root)
    {w : W} (f : root ⟶ w) (a : A.obj w) (d : D.obj (A.elementsMk w a)) :
    dependentCell D a d ∈ (nativeGraph rows).app f ↔
      d ∈ (rows.app (d := A.elementsMk w a) f).app (𝟙 _) := by
  classical
  letI : ∀ w, Fintype (A.obj w) := fun w => Fintype.ofFinite (A.obj w)
  change (⟨a, d⟩ ∈ Finset.univ.sigma
    (fun a => (rows.app (d := A.elementsMk w a) f).app (𝟙 _))) ↔ _
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and]

theorem nativeGraph_graphRows (R : Behavior (totalFunctor D) root) :
    nativeGraph (graphRows R) = R := by
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro pair
  obtain ⟨a, d⟩ := pair
  change (dependentCell D a d ∈ _) ↔ (dependentCell D a d ∈ _)
  exact (mem_nativeGraph (graphRows R) f a d).trans (by
    simpa only [CategoryOfElements.id_val, Category.comp_id] using
      mem_graphRows R f (𝟙 (A.elementsMk w a)) d)

theorem graphRows_nativeGraph
    (rows : FutureFamily (CategoryOfElements.π A) (diagram D) root) :
    graphRows (nativeGraph rows) = rows := by
  apply FutureFamily.ext
  intro w f
  apply Behavior.ext
  intro z g
  apply Finset.ext
  intro d
  have compatible := congrArg (fun r : Behavior D z => r.app (𝟙 z))
    (rows.naturality f g)
  change (rows.app f).app (g ≫ 𝟙 z) = (rows.app (f ≫ g.val)).app (𝟙 z) at compatible
  have endpoint := (mem_graphRows (nativeGraph rows) f g d).trans
    (mem_nativeGraph rows (f ≫ g.val) z.2 d)
  have compatible' : (rows.app f).app g = (rows.app (f ≫ g.val)).app (𝟙 z) := by
    simpa only [Category.comp_id] using compatible
  exact endpoint.trans (Iff.of_eq (congrArg (fun s => d ∈ s) compatible'.symm))

/-- The carrier equivalence, separate from executable row realization. -/
noncomputable def graphEquiv :
    FutureFamily (CategoryOfElements.π A) (diagram D) root ≃
      Behavior (totalFunctor D) root where
  toFun := nativeGraph
  invFun := graphRows
  left_inv := graphRows_nativeGraph
  right_inv := nativeGraph_graphRows

theorem nativeGraph_restrict
    (rows : FutureFamily (CategoryOfElements.π A) (diagram D) root) {later : W}
    (h : root ⟶ later) : nativeGraph (rows.restrict h) = (nativeGraph rows).restrict h := by
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro pair
  obtain ⟨a, d⟩ := pair
  exact (mem_nativeGraph (rows.restrict h) f a d).trans
    (mem_nativeGraph rows (h ≫ f) a d).symm

noncomputable def nativeGraphMap :
    futureFamilyDiagram (CategoryOfElements.π A) (diagram D) ⟶ diagram (totalFunctor D) where
  app _ := ↾nativeGraph
  naturality _ _ f := by
    ext rows
    exact nativeGraph_restrict rows f

/-- Restriction-compatible carrier isomorphism; the algebra action is a separate obligation. -/
noncomputable def graphIso :
    futureFamilyDiagram (CategoryOfElements.π A) (diagram D) ≅ diagram (totalFunctor D) :=
  NatIso.ofComponents (fun _ => graphEquiv.toIso) (by
    intro r s f
    ext rows
    exact nativeGraph_restrict rows f)

/-- Native multiplication after graphing takes the current diagonal union. -/
theorem mem_graph_join
    (Z : Behavior (futureFamilyDiagram (CategoryOfElements.π A) (diagram D)) root)
    {w : W} (f : root ⟶ w) (a : A.obj w) (d : D.obj (A.elementsMk w a)) :
    dependentCell D a d ∈ ((Z.map nativeGraphMap).join).app f ↔
      ∃ rows ∈ Z.app f, d ∈ (rows.app (d := A.elementsMk w a) (𝟙 w)).app (𝟙 _) := by
  classical
  change (dependentCell D a d ∈ ((Z.app f).image nativeGraph).biUnion
    (fun R => R.app (𝟙 w))) ↔ _
  constructor
  · intro member
    obtain ⟨R, hR, hd⟩ := Finset.mem_biUnion.mp member
    obtain ⟨rows, hr, rfl⟩ := Finset.mem_image.mp hR
    exact ⟨rows, hr, (mem_nativeGraph rows (𝟙 w) a d).mp hd⟩
  · rintro ⟨rows, hr, hd⟩
    exact Finset.mem_biUnion.mpr ⟨nativeGraph rows,
      Finset.mem_image.mpr ⟨rows, hr, rfl⟩, (mem_nativeGraph rows (𝟙 w) a d).mpr hd⟩

/-- The product's diagonal action formula is exactly the graph algebra-morphism equation.
The equation quantifies over full native evidence of families, not represented inputs. -/
theorem nativeGraph_action_iff
    (Z : Behavior (futureFamilyDiagram (CategoryOfElements.π A) (diagram D)) root)
    (result : FutureFamily (CategoryOfElements.π A) (diagram D) root) :
    nativeGraph result = (Z.map nativeGraphMap).join ↔
      ∀ (w : W) (f : root ⟶ w) (a : A.obj w) (d : D.obj (A.elementsMk w a)),
        d ∈ (result.app (d := A.elementsMk w a) f).app (𝟙 _) ↔
          ∃ rows ∈ Z.app f, d ∈ (rows.app (d := A.elementsMk w a) (𝟙 w)).app (𝟙 _) := by
  constructor
  · intro equation w f a d
    exact (mem_nativeGraph result f a d).symm.trans
      ((Iff.of_eq (congrArg (fun R : Behavior (totalFunctor D) root =>
        dependentCell D a d ∈ R.app f) equation)).trans (mem_graph_join Z f a d))
  · intro diagonal
    apply Behavior.ext
    intro w f
    apply Finset.ext
    intro pair
    obtain ⟨a, d⟩ := pair
    exact (mem_nativeGraph result f a d).trans
      ((diagonal w f a d).trans (mem_graph_join Z f a d).symm)

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.graphRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.graphRows
/-- info: 'MinervaOrder.FutureEvidence.mem_graphRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_graphRows
/-- info: 'MinervaOrder.FutureEvidence.graphRows_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.graphRows_restrict

/-- info: 'MinervaOrder.FutureEvidence.selectRow_realizes_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selectRow_realizes_family
/-- info: 'MinervaOrder.FutureEvidence.nativeGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.nativeGraph
/-- info: 'MinervaOrder.FutureEvidence.mem_nativeGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_nativeGraph
/-- info: 'MinervaOrder.FutureEvidence.nativeGraph_graphRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.nativeGraph_graphRows
/-- info: 'MinervaOrder.FutureEvidence.graphRows_nativeGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.graphRows_nativeGraph
/-- info: 'MinervaOrder.FutureEvidence.graphEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.graphEquiv
/-- info: 'MinervaOrder.FutureEvidence.nativeGraph_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.nativeGraph_restrict
/-- info: 'MinervaOrder.FutureEvidence.nativeGraphMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.nativeGraphMap
/-- info: 'MinervaOrder.FutureEvidence.graphIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.graphIso
/-- info: 'MinervaOrder.FutureEvidence.mem_graph_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_graph_join
/-- info: 'MinervaOrder.FutureEvidence.nativeGraph_action_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.nativeGraph_action_iff
