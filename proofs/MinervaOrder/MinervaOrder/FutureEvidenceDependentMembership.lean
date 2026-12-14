import MinervaOrder.FutureEvidenceMembershipExtension
import MinervaOrder.FutureEvidenceDependentExtensionMaps
import MinervaOrder.FutureEvidenceOrdinaryAgreement
import MinervaOrder.RestrictedEvidenceDependentSupport

/-!
# Dependent values retained by membership extension

Each selected witness carries an ordinary dependent value. Refinement retains
both; the actual singleton extension collects these correlated pairs.
-/

namespace MinervaOrder.FutureEvidence.DependentMembership

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  (Θ : (FutureEvidence.diagram A).Elements ⥤ Type u) (Z : A.Elements ⥤ Type u)

def family : (totalFunctor Θ).Elements ⥤ Type u :=
  (bound (Θ := Θ)).dependentSupport (CategoryOfElements.π (totalFunctor Θ)) Z

def pack {x : (totalFunctor Θ).Elements} (a : (MembershipTransport.generators Θ).obj x)
    (value : Z.obj ⟨x.1, a.val⟩) : (family Θ Z).obj x := ⟨a, value⟩

def transport (N : NegativeTail Θ) : PositiveValueTransport N (family Θ Z) where
  app x := ↾fun r => pack Θ Z ((MembershipTransport.inclusion Θ N).app x r.1) r.2
  naturality _ _ _ := rfl

private theorem cast_payload {X : C ⥤ Type u} {f g : X ⟶ totalFunctor Θ}
    (same : f = g) (x : X.Elements) (r : (reindex f (family Θ Z)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (family Θ Z)) same)).app x r).1.val = r.1.val := by
  subst g
  rfl

private theorem cast_value {X : C ⥤ Type u} {f g : X ⟶ totalFunctor Θ}
    (same : f = g) (x : X.Elements) (r : (reindex f (family Θ Z)).obj x) :
    ((eqToHom (congrArg (fun k => reindex k (family Θ Z)) same)).app x r).2 ≍ r.2 := by
  subst g
  rfl

private theorem result_ext {x : (totalFunctor Θ).Elements} {r s : (family Θ Z).obj x}
    (payload : r.1.val = s.1.val) (value : r.2 ≍ s.2) : r = s := by
  rcases r with ⟨⟨a, ha⟩, z⟩
  rcases s with ⟨⟨b, hb⟩, w⟩
  dsimp at payload value
  subst b
  cases value
  rfl

def positive (N : NegativeTail Θ) : PositiveValueFamily N (family Θ Z) where
  transport := transport Θ Z N
  identity := (PositiveValueTransport.identity_apply_iff _).mpr (fun _ _ => HEq.rfl)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x r
    apply result_ext Θ Z
    · exact (cast_payload Θ Z (chainTail_lower Θ N) x r).symm
    · exact (cast_value Θ Z (chainTail_lower Θ N) x r).symm

noncomputable def free (N : NegativeTail Θ) : PositiveFamily N (monad.free.obj (family Θ Z)) :=
  (positive Θ Z N).free

variable (g : Section Z)

def values : MembershipTransport.generators Θ ⟶ family Θ Z where
  app x := ↾fun a => pack Θ Z a (g.app ⟨x.1, a.val⟩ PUnit.unit)
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply result_ext Θ Z
    · rfl
    · have law := g.naturality_apply
        (CategoryOfElements.homMk ⟨x.1, a.val⟩ ⟨y.1, A.map f.val a.val⟩ f.val rfl) PUnit.unit
      apply heq_of_eq
      convert law using 1 <;> rfl

def admittedValues (N : NegativeTail Θ) :
    PositiveValueMap (MembershipTransport.valueFamily Θ N) (positive Θ Z N) where
  map := values Θ Z g
  preserves := by ext x a; rfl

noncomputable def body : Body (monad.free.obj (family Θ Z)) :=
  mapBody (monad.free.map (values Θ Z g)) (membershipBody Θ)

noncomputable def extend (N : NegativeTail Θ) : Section (diagram (family Θ Z)) :=
  DependentExtension.extend (free Θ Z N) (body Θ Z g)

theorem extend_eq (N : NegativeTail Θ) :
    extend Θ Z g N = classify (bound (Θ := Θ)).selected ≫ map (values Θ Z g) := by
  have law := extend_map (admittedValues Θ Z g N).free (membershipBody Θ)
  change DependentExtension.extend (MembershipTransport.positiveFamily Θ N) (membershipBody Θ) ≫
    map (values Θ Z g) = extend Θ Z g N at law
  rw [membership_extend] at law
  exact law.symm

open scoped Classical in
theorem extend_future (N : NegativeTail Θ) {x y : (totalFunctor Θ).Elements} (f : x ⟶ y) :
    ((extend Θ Z g N).app x PUnit.unit).app f =
      (y.2.1.app (𝟙 y.1)).attach.image
        (fun a => pack Θ Z a (g.app ⟨y.1, a.val⟩ PUnit.unit)) := by
  rw [extend_eq]
  rfl

variable {Θ Z}

def computationIndex (M : Computation A) :
    C ⥤ (totalFunctor (OrdinaryAgreement.emptyTail A)).Elements where
  obj c := ⟨c, ⟨(classify M).app c PUnit.unit, PUnit.unit⟩⟩
  map f := CategoryOfElements.homMk _ _ f
    (Sigma.ext ((classify M).naturality_apply f PUnit.unit).symm HEq.rfl)
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

theorem computationIndex_family (M : Computation A) (Z : A.Elements ⥤ Type u) :
    computationIndex M ⋙ family (OrdinaryAgreement.emptyTail A) Z =
      M.dependentSupport (𝟭 C) Z := rfl

noncomputable def select (M : Computation A) (g : Section Z) :
    Section (diagram (M.dependentSupport (𝟭 C) Z)) :=
  (extend (OrdinaryAgreement.emptyTail A) Z g (OrdinaryAgreement.emptyNegativeTail A)).precompose
      (computationIndex M) ≫ comparison (computationIndex M) (family (OrdinaryAgreement.emptyTail A) Z)

open scoped Classical in
theorem select_future (M : Computation A) (g : Section Z) {c d : C} (f : c ⟶ d) :
    ((select M g).app c PUnit.unit).app f =
      (M.app d).attach.image (fun a => ⟨a, g.app ⟨d, a.val⟩ PUnit.unit⟩) := by
  change ((extend (OrdinaryAgreement.emptyTail A) Z g
    (OrdinaryAgreement.emptyNegativeTail A)).app _ PUnit.unit).app ((computationIndex M).map f) = _
  rw [extend_future]
  rfl

theorem mem_select_iff (M : Computation A) (g : Section Z) {c d : C} (f : c ⟶ d)
    (r : (M.dependentSupport (𝟭 C) Z).obj d) :
    r ∈ ((select M g).app c PUnit.unit).app f ↔
      r.2 = g.app ⟨d, r.1.val⟩ PUnit.unit := by
  classical
  rw [select_future]
  constructor
  · intro member
    obtain ⟨a, _, same⟩ := Finset.mem_image.mp member
    subst r
    rfl
  · intro same
    refine Finset.mem_image.mpr ⟨r.1, Finset.mem_attach _ _, ?_⟩
    rcases r with ⟨a, v⟩
    dsimp at same
    exact Sigma.ext rfl (heq_of_eq same.symm)

end MinervaOrder.FutureEvidence.DependentMembership

/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.family
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.pack
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.transport
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.positive
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.free
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.values
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.admittedValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.admittedValues
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.body
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.extend
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.extend_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.extend_eq
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.extend_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.extend_future
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.computationIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.computationIndex
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.computationIndex_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.computationIndex_family
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.select
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.select_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.select_future
/-- info: 'MinervaOrder.FutureEvidence.DependentMembership.mem_select_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentMembership.mem_select_iff
