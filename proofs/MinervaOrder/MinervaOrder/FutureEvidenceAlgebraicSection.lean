import MinervaOrder.FutureEvidenceNestedExtension
import MinervaOrder.FutureEvidenceDependentExtensionMaps

/-!
# Native-algebraic sections

A section of an admitted motive is algebraic when its value at every joined
second-order behavior is the motive action over its transported values at the
members. The dependent extension is algebraic. Every algebraic section is the
extension of its own singleton restriction. Singleton restriction is therefore
a bijection from algebraic sections onto arbitrary bodies.
-/

namespace MinervaOrder.FutureEvidence.AlgebraicSection

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u)

/-- Behaviors below the current behavior of a tail context, restricted along the future. -/
def members : (totalFunctor Θ).Elements ⥤ Type u where
  obj x := { Q : Behavior A x.1 // Q.Included x.2.1 }
  map {x y} f := ↾fun Q => ⟨Q.1.restrict f.1, by
    have same : x.2.1.restrict f.1 = y.2.1 := congrArg Sigma.fst f.property
    have moved := Q.2.restrict f.1
    rwa [same] at moved⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro Q
    apply Subtype.ext
    apply Behavior.ext
    intro d g
    simp [Behavior.restrict]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro Q
    apply Subtype.ext
    apply Behavior.ext
    intro d h
    simp [Behavior.restrict]

variable {Θ} {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

/-- The tail context of a member: its behavior below the current one, with the current tail. -/
def pair (x : (totalFunctor Θ).Elements) (Q : (members Θ).obj x) : (tailContext Θ).Elements :=
  ⟨x.1, ⟨⟨Q.1, x.2.1, Q.2⟩, x.2.2⟩⟩

theorem pair_larger (x : (totalFunctor Θ).Elements) (Q : (members Θ).obj x) :
    (CategoryOfElements.map (largerTail Θ)).obj (pair x Q) = x := rfl

/-- A future arrow between the tail contexts of a member and of its restriction. -/
def pairArrow {x y : (totalFunctor Θ).Elements} (f : x ⟶ y) (Q : (members Θ).obj x) :
    pair x Q ⟶ pair y ((members Θ).map f Q) :=
  CategoryOfElements.homMk _ _ f.1 (by
    have same := Sigma.mk.inj_iff.mp f.property
    exact Sigma.ext (Refinement.ext rfl same.1) same.2)

/-- Transport a section's value at each member's tail context up to the current tail context. -/
noncomputable def along {X : (totalFunctor Θ).Elements ⥤ Type u}
    (τ : reindex (smallerTail Θ N) X ⟶ reindex (largerTail Θ) X) (s : Section X) :
    members Θ ⟶ X where
  app x := ↾fun Q => τ.app (pair x Q)
    (s.app ((CategoryOfElements.map (smallerTail Θ N)).obj (pair x Q)) PUnit.unit)
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro Q
    have moved := τ.naturality_apply (pairArrow f Q)
      (s.app ((CategoryOfElements.map (smallerTail Θ N)).obj (pair x Q)) PUnit.unit)
    have body := s.naturality_apply
      ((CategoryOfElements.map (smallerTail Θ N)).map (pairArrow f Q)) PUnit.unit
    exact (congrArg (τ.app (pair y ((members Θ).map f Q))) body).trans moved

/-- The members of a second-order behavior that lie below the current behavior. -/
noncomputable def pairs (x : (totalFunctor Θ).Elements)
    (Z : Behavior (FutureEvidence.diagram A) x.1) : Behavior (members Θ) x := by
  classical
  refine ⟨fun {y} f => (Z.app f.1).subtype (fun Q : Behavior A y.1 => Q.Included y.2.1), ?_⟩
  intro y z f g Q member
  have inner := (Finset.mem_subtype (p := fun Q : Behavior A y.1 => Q.Included y.2.1)).mp member
  exact (Finset.mem_subtype (p := fun Q : Behavior A z.1 => Q.Included z.2.1)).mpr
    (Z.transport f.1 g.1 inner)

theorem mem_pairs {x y : (totalFunctor Θ).Elements} (Z : Behavior (FutureEvidence.diagram A) x.1)
    (f : x ⟶ y) (Q : (members Θ).obj y) : Q ∈ (pairs x Z).app f ↔ Q.1 ∈ Z.app f.1 := by
  classical
  exact Finset.mem_subtype (p := fun Q : Behavior A y.1 => Q.Included y.2.1)

/-- Every member of a joined behavior is included in the joined behavior's future. -/
theorem member_included {x y : (totalFunctor Θ).Elements} (f : x ⟶ y)
    {Z : Behavior (FutureEvidence.diagram A) x.1} (joined : Z.join = x.2.1)
    {Q : Behavior A y.1} (member : Q ∈ Z.app f.1) : Q.Included y.2.1 := by
  classical
  intro d g
  have same : x.2.1.restrict f.1 = y.2.1 := congrArg Sigma.fst f.property
  rw [← same, ← joined]
  change Q.app g ⊆ (Z.app (f.1 ≫ g)).biUnion (fun r => r.app (𝟙 d))
  intro b hb
  refine Finset.mem_biUnion.mpr ⟨Q.restrict g, Z.transport f.1 g member, ?_⟩
  change b ∈ Q.app (g ≫ 𝟙 d)
  rwa [Category.comp_id]

/-- A section is algebraic when its value at every joined second-order behavior is the
motive action over its transported values at the members. -/
def Algebraic (F : PositiveFamily N P) (t : Section P.A) : Prop :=
  ∀ (x : (totalFunctor Θ).Elements) (Z : Behavior (FutureEvidence.diagram A) x.1),
    Z.join = x.2.1 → t.app x PUnit.unit = P.a.app x ((pairs x Z).map (along F.transport.f t))

theorem map_map {X Y W : (totalFunctor Θ).Elements ⥤ Type u} {x : (totalFunctor Θ).Elements}
    (R : Behavior X x) (θ : X ⟶ Y) (ρ : Y ⟶ W) : (R.map θ).map ρ = R.map (θ ≫ ρ) := by
  classical
  apply Behavior.ext
  intro y f
  change ((R.app f).image (θ.app y)).image (ρ.app y) =
    (R.app f).image (fun b => ρ.app y (θ.app y b))
  rw [Finset.image_image]
  rfl

theorem along_extend (F : PositiveFamily N P) (b : Body P) :
    along F.transport.f (extend F b) =
      along (NestedExtension.transportEvidence F) (classify (evidence F b)) ≫ P.a := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro Q
  exact (congrArg (fun k => k.app (pair x Q) ((classify (evidence F b)).app
    ((CategoryOfElements.map (smallerTail Θ N)).obj (pair x Q)) PUnit.unit))
    (NestedExtension.transportEvidence_action F)).symm

/-- Flattening the transported inner evidence of the members recovers the current evidence. -/
theorem join_along (F : PositiveFamily N P) (b : Body P) {x : (totalFunctor Θ).Elements}
    {Z : Behavior (FutureEvidence.diagram A) x.1} (joined : Z.join = x.2.1) :
    ((pairs x Z).map (along (NestedExtension.transportEvidence F)
      (classify (evidence F b)))).join = (classify (evidence F b)).app x PUnit.unit := by
  classical
  apply Behavior.ext
  intro y f
  change (((pairs x Z).app f).image ((along (NestedExtension.transportEvidence F)
    (classify (evidence F b))).app y)).biUnion (fun r => r.app (𝟙 y)) = (evidence F b).app y
  rw [evidence_app]
  ext v
  constructor
  · intro member
    obtain ⟨r, hr, hv⟩ := Finset.mem_biUnion.mp member
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hr
    change v ∈ ((NestedExtension.transportEvidence F).app (pair y Q)
      ((classify (evidence F b)).app
        ((CategoryOfElements.map (smallerTail Θ N)).obj (pair y Q)) PUnit.unit)).app
          (𝟙 ((CategoryOfElements.map (largerTail Θ)).obj (pair y Q))) at hv
    rw [NestedExtension.transported_evidence_current] at hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr
      ⟨(MembershipTransport.inclusion Θ N).app (pair y Q) a, Finset.mem_attach _ _, rfl⟩
  · intro member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp member
    have same : y.2.1 = Z.join.restrict f.1 := by
      rw [joined]
      exact (congrArg Sigma.fst f.property).symm
    have ha := a.property
    change a.val ∈ y.2.1.app (𝟙 y.1) at ha
    rw [same] at ha
    change a.val ∈ (Z.app (f.1 ≫ 𝟙 y.1)).biUnion (fun r => r.app (𝟙 y.1)) at ha
    rw [Category.comp_id] at ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    let below : (members Θ).obj y := ⟨Q, member_included f joined hQ⟩
    let inner : (MembershipTransport.generators Θ).obj
      ((CategoryOfElements.map (smallerTail Θ N)).obj (pair y below)) := ⟨a.val, haQ⟩
    refine Finset.mem_biUnion.mpr ⟨(along (NestedExtension.transportEvidence F)
      (classify (evidence F b))).app y below,
      Finset.mem_image.mpr ⟨below, (mem_pairs Z f below).mpr hQ, rfl⟩, ?_⟩
    change _ ∈ ((NestedExtension.transportEvidence F).app (pair y below)
      ((classify (evidence F b)).app
        ((CategoryOfElements.map (smallerTail Θ N)).obj (pair y below)) PUnit.unit)).app
          (𝟙 ((CategoryOfElements.map (largerTail Θ)).obj (pair y below)))
    rw [NestedExtension.transported_evidence_current]
    exact Finset.mem_image.mpr ⟨inner, Finset.mem_attach _ _, rfl⟩

/-- The dependent extension is algebraic: the K4 flattening argument at every second-order input. -/
theorem extend_algebraic (F : PositiveFamily N P) (b : Body P) : Algebraic F (extend F b) := by
  intro x Z joined
  have flattened := Algebra.action_join P x ((pairs x Z).map
    (along (NestedExtension.transportEvidence F) (classify (evidence F b))))
  have composed := map_map (pairs x Z)
    (along (NestedExtension.transportEvidence F) (classify (evidence F b))) P.a
  exact (congrArg (fun R => P.a.app x R) (join_along F b joined)).symm.trans
    (flattened.trans ((congrArg (fun R => P.a.app x R) composed).trans
      (congrArg (fun k => P.a.app x ((pairs x Z).map k)) (along_extend F b).symm)))

/-- Singleton restriction of a section. -/
def restrict (t : Section P.A) : Body P := t.precompose (CategoryOfElements.map (unitLift Θ))

private theorem section_cast {D E : C ⥤ Type u} {θ ρ : D ⟶ E} (same : θ = ρ)
    {X : E.Elements ⥤ Type u} (s : Section X) (x : D.Elements) :
    (eqToHom (congrArg (fun f => reindex f X) same)).app x
        (s.app ((CategoryOfElements.map θ).obj x) PUnit.unit) =
      s.app ((CategoryOfElements.map ρ).obj x) PUnit.unit := by
  subst same
  rfl

theorem chosenMap_restrict (F : PositiveFamily N P) (t : Section P.A)
    (x : (totalFunctor Θ).Elements) (a : (MembershipTransport.generators Θ).obj x) :
    (chosenMap F (restrict t)).app x a =
      F.transport.f.app ((CategoryOfElements.map (choose Θ)).obj ⟨x.1, ⟨x.2, a⟩⟩)
        (t.app ((CategoryOfElements.map (choose Θ ≫ smallerTail Θ N)).obj ⟨x.1, ⟨x.2, a⟩⟩)
          PUnit.unit) :=
  congrArg (F.transport.f.app _) (section_cast (bodyIndex_lift Θ N) t ⟨x.1, ⟨x.2, a⟩⟩)

/-- At the unit second-order input, the transported members are the selected body values. -/
theorem pairs_unit (F : PositiveFamily N P) (t : Section P.A) (x : (totalFunctor Θ).Elements) :
    (pairs x (x.2.1.map (unit A))).map (along F.transport.f t) =
      (classify (evidence F (restrict t))).app x PUnit.unit := by
  classical
  apply Behavior.ext
  intro y f
  change ((pairs x (x.2.1.map (unit A))).app f).image ((along F.transport.f t).app y) =
    (evidence F (restrict t)).app y
  rw [evidence_app]
  have current : y.2.1.app (𝟙 y.1) = x.2.1.app f.1 := by
    rw [← congrArg Sigma.fst f.property]
    change x.2.1.app (f.1 ≫ 𝟙 y.1) = x.2.1.app f.1
    rw [Category.comp_id]
  ext v
  constructor
  · intro member
    obtain ⟨⟨Q, below⟩, hQ, rfl⟩ := Finset.mem_image.mp member
    rw [mem_pairs] at hQ
    change Q ∈ (x.2.1.app f.1).image ((unit A).app y.1) at hQ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hQ
    have ha' : a ∈ y.2.1.app (𝟙 y.1) := by
      rw [current]
      exact ha
    refine Finset.mem_image.mpr ⟨⟨a, ha'⟩, Finset.mem_attach _ _, ?_⟩
    rw [chosenMap_restrict]
    rfl
  · intro member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp member
    have ha : a.val ∈ x.2.1.app f.1 := by
      rw [← current]
      exact a.property
    let below : (members Θ).obj y :=
      ⟨Behavior.pure a.val, singleton_included y.2.1 a.val a.property⟩
    refine Finset.mem_image.mpr ⟨below, (mem_pairs _ f below).mpr ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨a.val, ha, rfl⟩
    · rw [chosenMap_restrict]
      rfl

/-- Uniqueness: an algebraic section is the extension of its singleton restriction. -/
theorem algebraic_extend_restrict (F : PositiveFamily N P) {t : Section P.A}
    (h : Algebraic F t) : extend F (restrict t) = t := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro u
  cases u
  rw [extend_apply, ← pairs_unit F t x]
  exact (h x (x.2.1.map (unit A)) (join_map_unit x.2.1)).symm

/-- An algebraic section's value at any tail context is the motive action over the transported
body values of its current witnesses, at every future endpoint. -/
theorem algebraic_apply (F : PositiveFamily N P) {t : Section P.A} (h : Algebraic F t)
    (x : (totalFunctor Θ).Elements) :
    t.app x PUnit.unit =
      P.a.app x ((classify (evidence F (restrict t))).app x PUnit.unit) := by
  have same := congrArg (fun s : Section P.A => s.app x PUnit.unit)
    (algebraic_extend_restrict F h)
  rw [extend_apply] at same
  exact same.symm

/-- Singleton restriction is a bijection from algebraic sections onto bodies; its inverse is
the dependent extension. -/
noncomputable def restrictEquiv (F : PositiveFamily N P) :
    { t : Section P.A // Algebraic F t } ≃ Body P where
  toFun t := restrict t.1
  invFun b := ⟨extend F b, extend_algebraic F b⟩
  left_inv t := Subtype.ext (algebraic_extend_restrict F t.2)
  right_inv b := unit_law F b

theorem restrict_extend (F : PositiveFamily N P) (b : Body P) : restrict (extend F b) = b :=
  unit_law F b

theorem restrict_comp {Q : Algebra (totalFunctor Θ).Elements} (k : P ⟶ Q) (s : Section P.A) :
    restrict (s ≫ k.f) = mapBody k (restrict s) := rfl

theorem along_map {Q : Algebra (totalFunctor Θ).Elements} {F : PositiveFamily N P}
    {G : PositiveFamily N Q} (h : PositiveMap F G) (t : Section P.A) :
    along F.transport.f t ≫ h.map.f = along G.transport.f (t ≫ h.map.f) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro M
  exact (h.preserves_apply (pair x M) _).symm

/-- Compatible motive maps preserve algebraicity. -/
theorem algebraic_map {Q : Algebra (totalFunctor Θ).Elements} {F : PositiveFamily N P}
    {G : PositiveFamily N Q} (h : PositiveMap F G) {t : Section P.A} (ht : Algebraic F t) :
    Algebraic G (t ≫ h.map.f) := by
  intro x Z joined
  have moved := congrArg (fun v => h.map.f.app x v) (ht x Z joined)
  exact moved.trans ((Algebra.hom_action h.map x _).trans
    ((congrArg (fun R => Q.a.app x R) (map_map _ _ _)).trans
      (congrArg (fun k => Q.a.app x ((pairs x Z).map k)) (along_map h t))))

/-- K3 through the universal property: both sides are algebraic with the same restriction. -/
theorem extend_map_of_algebraic {Q : Algebra (totalFunctor Θ).Elements} {F : PositiveFamily N P}
    {G : PositiveFamily N Q} (h : PositiveMap F G) (b : Body P) :
    extend F b ≫ h.map.f = extend G (mapBody h.map b) := by
  have same := algebraic_extend_restrict G (algebraic_map h (extend_algebraic F b))
  rw [restrict_comp, restrict_extend] at same
  exact same.symm

end MinervaOrder.FutureEvidence.AlgebraicSection

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.members' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.members

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pair

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pair_larger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pair_larger

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pairArrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pairArrow

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.along

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pairs

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.mem_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.mem_pairs

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.member_included' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.member_included

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.Algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.Algebraic

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.map_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.map_map

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.along_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.along_extend

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.join_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.join_along

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.extend_algebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.extend_algebraic

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.restrict

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.chosenMap_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.chosenMap_restrict

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.pairs_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.pairs_unit

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_extend_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_extend_restrict

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_apply

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.restrictEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.restrictEquiv

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.restrict_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.restrict_extend

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.restrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.along_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.along_map

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.algebraic_map

/-- info: 'MinervaOrder.FutureEvidence.AlgebraicSection.extend_map_of_algebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraicSection.extend_map_of_algebraic
