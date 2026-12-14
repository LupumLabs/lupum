import Minerva.Experiments.FutureEvidence.FutureEvidenceGraph

/-!
# The native graph at the canonical comprehension/product boundary

The existing elements associator identifies nested argument elements with the
extended context. This module connects graph coordinates to the existing
right-Kan dependent product and its actual native algebra action.
-/

namespace MinervaOrder.FutureEvidence.ComprehensionGraph

open CategoryTheory FunctorToTypesSlice Seeds

universe u

variable {C : Type u} [Category.{u} C] {Γ : C ⥤ Type u}
  (A : Γ.Elements ⥤ Type u) (D : (totalFunctor A).Elements ⥤ Type u)

theorem flatten_unflatten_map {x y : (totalFunctor A).Elements} (f : x ⟶ y) :
    (flattenElements A).map ((unflattenElements A).map f) = f := by
  apply CategoryOfElements.ext
  rfl

theorem unflatten_flatten_map {x y : A.Elements} (f : x ⟶ y) :
    (unflattenElements A).map ((flattenElements A).map f) = f := by
  apply CategoryOfElements.ext
  apply CategoryOfElements.ext
  rfl

/-- Reassociate every endpoint of a native behaviour using the existing telescope maps. -/
def flattenBehavior {x : A.Elements} (R : Behavior (flattenElements A ⋙ D) x) :
    Behavior D ((flattenElements A).obj x) where
  app f := R.app ((unflattenElements A).map f)
  transport := by
    intro y z f g b hb
    have moved := R.transport ((unflattenElements A).map f) ((unflattenElements A).map g) hb
    change D.map ((flattenElements A).map ((unflattenElements A).map g)) b ∈ _ at moved
    rw [flatten_unflatten_map] at moved
    have composed := congrArg (fun k => R.app k) ((unflattenElements A).map_comp f g)
    exact composed.symm ▸ moved

theorem flatten_precompose {x : A.Elements} (R : Behavior D ((flattenElements A).obj x)) :
    flattenBehavior A D (R.precompose (flattenElements A)) = R := by
  apply Behavior.ext
  intro y f
  change R.app ((flattenElements A).map ((unflattenElements A).map f)) = R.app f
  exact congrArg (fun h : (flattenElements A).obj x ⟶ y => R.app h)
    (flatten_unflatten_map A f)

theorem precompose_flatten {x : A.Elements} (R : Behavior (flattenElements A ⋙ D) x) :
    (flattenBehavior A D R).precompose (flattenElements A) = R := by
  apply Behavior.ext
  intro y f
  change R.app ((unflattenElements A).map ((flattenElements A).map f)) = R.app f
  exact congrArg (fun h : x ⟶ y => R.app h) (unflatten_flatten_map A f)

def nestedFamily {c : Γ.Elements}
    (rows : FutureFamily (CategoryOfElements.map (totalProjection A)) (diagram D) c) :
    FutureFamily (CategoryOfElements.π A) (diagram (flattenElements A ⋙ D)) c where
  app {x} f := (rows.app (d := (flattenElements A).obj x) f).precompose (flattenElements A)
  naturality {x _} f g := by
    apply Behavior.ext
    intro y h
    exact congrArg (fun R => R.app ((flattenElements A).map h))
      (rows.naturality (d := (flattenElements A).obj x) f ((flattenElements A).map g))

def flatFamily {c : Γ.Elements}
    (rows : FutureFamily (CategoryOfElements.π A) (diagram (flattenElements A ⋙ D)) c) :
    FutureFamily (CategoryOfElements.map (totalProjection A)) (diagram D) c where
  app {x} f := flattenBehavior A D (rows.app (d := (unflattenElements A).obj x) f)
  naturality {x _} f g := by
    apply Behavior.ext
    intro y h
    exact congrArg (fun R => R.app ((unflattenElements A).map h))
      (rows.naturality (d := (unflattenElements A).obj x) f ((unflattenElements A).map g))

theorem flat_nested {c : Γ.Elements}
    (rows : FutureFamily (CategoryOfElements.map (totalProjection A)) (diagram D) c) :
    flatFamily A D (nestedFamily A D rows) = rows := by
  apply FutureFamily.ext
  intro x f
  exact flatten_precompose A D (x := (unflattenElements A).obj x) (rows.app f)

theorem nested_flat {c : Γ.Elements}
    (rows : FutureFamily (CategoryOfElements.π A) (diagram (flattenElements A ⋙ D)) c) :
    nestedFamily A D (flatFamily A D rows) = rows := by
  apply FutureFamily.ext
  intro x f
  exact precompose_flatten A D (rows.app f)

def familyEquiv (c : Γ.Elements) :
    FutureFamily (CategoryOfElements.map (totalProjection A)) (diagram D) c ≃
      FutureFamily (CategoryOfElements.π A) (diagram (flattenElements A ⋙ D)) c where
  toFun := nestedFamily A D
  invFun := flatFamily A D
  left_inv := flat_nested A D
  right_inv := nested_flat A D

theorem nestedFamily_restrict {c c' : Γ.Elements} (h : c ⟶ c')
    (rows : FutureFamily (CategoryOfElements.map (totalProjection A)) (diagram D) c) :
    nestedFamily A D (rows.restrict h) = (nestedFamily A D rows).restrict h := rfl

/-- The canonical product action on a free algebra is the current diagonal union.
This is derived from `dependentFamily_action`, before imposing finite arguments. -/
theorem mem_product_action {c : Γ.Elements}
    (Z : Behavior ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)) c)
    {x : (totalFunctor A).Elements}
    (f : c ⟶ (CategoryOfElements.map (totalProjection A)).obj x) (d : D.obj x) :
    d ∈ ((Algebra.dependentFamilyEquiv (totalProjection A) (diagram D) c
      ((Algebra.dependentProductObj (totalProjection A) (monad.free.obj D)).a.app c Z)).app f).app
        (𝟙 x) ↔
      ∃ b ∈ Z.app f, d ∈ ((Algebra.dependentFamilyEquiv (totalProjection A) (diagram D)
        ((CategoryOfElements.map (totalProjection A)).obj x) b).app (𝟙 _)).app (𝟙 x) := by
  classical
  have action := Algebra.dependentFamily_action (totalProjection A) (monad.free.obj D) c Z f
  refine (Iff.of_eq (congrArg (fun R : Behavior D x => d ∈ R.app (𝟙 x)) action)).trans ?_
  let evaluate : ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).obj
      ((CategoryOfElements.map (totalProjection A)).obj x) → Behavior D x :=
    (Algebra.dependentProductEvaluation (totalProjection A) (diagram D)).app x
  change (d ∈ Finset.biUnion
    (Finset.image evaluate (Z.app (f ≫ (CategoryOfElements.map (totalProjection A)).map (𝟙 x))))
    (fun R => R.app (𝟙 x))) ↔ _
  rw [(CategoryOfElements.map (totalProjection A)).map_id, Category.comp_id]
  have evaluated (b : ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).obj
      ((CategoryOfElements.map (totalProjection A)).obj x)) :
      (Algebra.dependentFamilyEquiv (totalProjection A) (diagram D)
        ((CategoryOfElements.map (totalProjection A)).obj x) b).app (𝟙 _) =
        (Algebra.dependentProductEvaluation (totalProjection A) (diagram D)).app x b := by
    rw [Algebra.dependentFamilyEquiv_apply, Functor.map_id_apply]
  simp_rw [evaluated]
  constructor
  · intro member
    obtain ⟨R, hR, hd⟩ := Finset.mem_biUnion.mp member
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hR
    exact ⟨b, hb, hd⟩
  · rintro ⟨b, hb, hd⟩
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hd⟩

variable [∀ c, Finite (A.obj c)]

/-- The canonical value product, existing family equivalence, and graph equivalence compose. -/
noncomputable def carrierEquiv (c : Γ.Elements) :
    ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).obj c ≃
      Behavior (totalFunctor (flattenElements A ⋙ D)) c :=
  (Algebra.dependentFamilyEquiv (totalProjection A) (diagram D) c).trans
    ((familyEquiv A D c).trans graphEquiv)

theorem carrierEquiv_restrict {c c' : Γ.Elements} (h : c ⟶ c')
    (b : ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).obj c) :
    carrierEquiv A D c'
        (((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).map h b) =
      (carrierEquiv A D c b).restrict h := by
  change nativeGraph (nestedFamily A D
    (Algebra.dependentFamilyEquiv (totalProjection A) (diagram D) c' _)) = _
  rw [Algebra.dependentFamilyEquiv_restrict, nestedFamily_restrict, nativeGraph_restrict]
  rfl

noncomputable def carrierIso :
    (Algebra.valueDependentProduct (totalProjection A)).obj (diagram D) ≅
      diagram (totalFunctor (flattenElements A ⋙ D)) :=
  NatIso.ofComponents (fun c => (carrierEquiv A D c).toIso) (by
    intro c c' h
    ext b
    exact carrierEquiv_restrict A D h b)

/-- The graph's current pair uses the actual canonical product row at the future argument. -/
theorem mem_carrierEquiv {c w : Γ.Elements}
    (b : ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).obj c)
    (f : c ⟶ w) (a : A.obj w) (d : (flattenElements A ⋙ D).obj (A.elementsMk w a)) :
    dependentCell (flattenElements A ⋙ D) a d ∈ (carrierEquiv A D c b).app f ↔
      d ∈ ((Algebra.dependentFamilyEquiv (totalProjection A) (diagram D) c b).app
        (d := (flattenElements A).obj (A.elementsMk w a)) f).app (𝟙 _) := by
  have member := mem_nativeGraph
    (nestedFamily A D (Algebra.dependentFamilyEquiv (totalProjection A) (diagram D) c b)) f a d
  change (dependentCell (flattenElements A ⋙ D) a d ∈ (carrierEquiv A D c b).app f) ↔
    d ∈ ((Algebra.dependentFamilyEquiv (totalProjection A) (diagram D) c b).app
      (d := (flattenElements A).obj (A.elementsMk w a)) f).app
        ((flattenElements A).map (𝟙 (A.elementsMk w a))) at member
  have identity := congrArg (fun h : (flattenElements A).obj (A.elementsMk w a) ⟶
      (flattenElements A).obj (A.elementsMk w a) =>
    d ∈ ((Algebra.dependentFamilyEquiv (totalProjection A) (diagram D) c b).app
      (d := (flattenElements A).obj (A.elementsMk w a)) f).app h)
    ((flattenElements A).map_id (A.elementsMk w a))
  exact member.trans (Iff.of_eq identity)

theorem mem_graph_action {c w : Γ.Elements}
    (Z : Behavior ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)) c)
    (f : c ⟶ w) (a : A.obj w) (d : (flattenElements A ⋙ D).obj (A.elementsMk w a)) :
    dependentCell (flattenElements A ⋙ D) a d ∈ (carrierEquiv A D c
      ((Algebra.dependentProductObj (totalProjection A) (monad.free.obj D)).a.app c Z)).app f ↔
      ∃ b ∈ Z.app f, dependentCell (flattenElements A ⋙ D) a d ∈
        (carrierEquiv A D w b).app (𝟙 w) := by
  refine (mem_carrierEquiv A D _ f a d).trans
    ((mem_product_action A D Z (x := (flattenElements A).obj (A.elementsMk w a)) f d).trans ?_)
  constructor
  · rintro ⟨b, hb, hd⟩
    exact ⟨b, hb, (mem_carrierEquiv A D b (𝟙 w) a d).mpr hd⟩
  · rintro ⟨b, hb, hd⟩
    exact ⟨b, hb, (mem_carrierEquiv A D b (𝟙 w) a d).mp hd⟩

/-- The actual canonical product action commutes with graphing on all native evidence. -/
theorem action {c : Γ.Elements}
    (Z : Behavior ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)) c) :
    carrierEquiv A D c
        ((Algebra.dependentProductObj (totalProjection A) (monad.free.obj D)).a.app c Z) =
      (Z.map (carrierIso A D).hom).join := by
  classical
  apply Behavior.ext
  intro w f
  apply Finset.ext
  intro pair
  obtain ⟨a, d⟩ := pair
  change (dependentCell (flattenElements A ⋙ D) a d ∈ _) ↔
    (dependentCell (flattenElements A ⋙ D) a d ∈
      ((Z.app f).image (carrierEquiv A D w)).biUnion (fun R => R.app (𝟙 w)))
  refine (mem_graph_action A D Z f a d).trans ?_
  constructor
  · rintro ⟨b, hb, hd⟩
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hd⟩
  · intro member
    obtain ⟨R, hR, hd⟩ := Finset.mem_biUnion.mp member
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hR
    exact ⟨b, hb, hd⟩

/-- the graph isomorphism for the repository's canonical dependent-product algebra. -/
noncomputable def algebraIso :
    Algebra.dependentProductObj (totalProjection A) (monad.free.obj D) ≅
      monad.free.obj (totalFunctor (flattenElements A ⋙ D)) :=
  Monad.Algebra.isoMk (carrierIso A D) (by
    ext c Z
    exact (action A D Z).symm)

end MinervaOrder.FutureEvidence.ComprehensionGraph

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.flatten_unflatten_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.flatten_unflatten_map

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.unflatten_flatten_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.unflatten_flatten_map

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.flattenBehavior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.flattenBehavior

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.flatten_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.flatten_precompose

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.precompose_flatten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.precompose_flatten

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.nestedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.nestedFamily

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.flatFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.flatFamily

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.flat_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.flat_nested

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.nested_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.nested_flat

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.familyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.familyEquiv

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.nestedFamily_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.nestedFamily_restrict

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.mem_product_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.mem_product_action

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.carrierEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.carrierEquiv

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.carrierEquiv_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.carrierEquiv_restrict

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.carrierIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.carrierIso

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.mem_carrierEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.mem_carrierEquiv

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.mem_graph_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.mem_graph_action

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.action

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.algebraIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.algebraIso
