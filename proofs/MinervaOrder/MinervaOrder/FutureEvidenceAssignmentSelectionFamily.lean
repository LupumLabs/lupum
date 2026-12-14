import MinervaOrder.FutureEvidenceAssignmentSelection
import MinervaOrder.FutureEvidenceNegativeFamily

/-! The bounded-selection field displayed over its preceding assignment. -/

namespace MinervaOrder.FutureEvidence.Assignment.Selection

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

private theorem world_bound {x y : (totalFunctor (assign A)).Elements} (h : x ⟶ y) :
    Assignment.world h.val (congrArg Sigma.fst h.property) x.2.2 = y.2.2 := by
  rcases y with ⟨d, y⟩
  rcases h with ⟨h, same⟩
  change x.1 ⟶ d at h
  change (totalFunctor (assign A)).map h x.2 = y at same
  subst y
  rfl

private def along {x y : (totalFunctor (assign A)).Elements} (h : x ⟶ y)
    (s : Selection x.2.2) : Selection y.2.2 where
  values := Assignment.world h.val (congrArg Sigma.fst h.property) s.values
  bounded f a member := by
    have bounded := (s.world h.val (congrArg Sigma.fst h.property)).bounded f a member
    change (Assignment.world h.val (congrArg Sigma.fst h.property) s.values).app f a member ≤
      (Assignment.world h.val (congrArg Sigma.fst h.property) x.2.2).app f a member at bounded
    rwa [world_bound h] at bounded

def family (A : C ⥤ Type u) : (totalFunctor (assign A)).Elements ⥤ Type u where
  obj x := Selection x.2.2
  map h := ↾along h
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro s
    apply ext
    apply Assignment.ext
    intro d f a member
    exact s.values.app_congr (Category.id_comp f)
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro s
    apply ext
    apply Assignment.ext
    intro d f a member
    exact s.values.app_congr (Category.assoc h.val k.val f)

def negativeFamily (A : C ⥤ Type u) : NegativeFamily (assignTail A) (family A) where
  tail := tail A
  preserves := rfl

theorem negativeFamily_projection (A : C ⥤ Type u) :
    (negativeFamily A).projection = boundProjection A := rfl

theorem restrictArgument_eq (c : C) (p : Refinement A c) (bound : Assignment p.upper)
    (s : Selection bound) :
    (negativeFamily A).restrictArgument ⟨c, p⟩ bound s = s.restrict p.included := rfl

theorem read_natural {x y : (totalFunctor (assign A)).Elements} (h : x ⟶ y)
    (s : (family A).obj x) (w : (MembershipTransport.generators (assign A)).obj x) :
    Fin.cast (congrArg (· + 1) (lookup_natural h w))
      (((family A).map h s).read ((MembershipTransport.generators (assign A)).map h w)) =
      s.read w := by
  apply Fin.ext
  exact lookup_map
    (CategoryOfElements.homMk (⟨x.1, x.2.1⟩ : (FutureEvidence.diagram A).Elements)
      ⟨y.1, y.2.1⟩ h.val (congrArg Sigma.fst h.property)) s.values w

end MinervaOrder.FutureEvidence.Assignment.Selection

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.family

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.negativeFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.negativeFamily

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.negativeFamily_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.negativeFamily_projection

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.restrictArgument_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.restrictArgument_eq

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_natural
