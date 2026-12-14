import MinervaOrder.FiniteTable
import MinervaOrder.FutureEvidencePresentation

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u v

variable {K L : Type u} [Category.{u} K] [Category.{u} L]
  {J : K ⥤ L} {c : L} {n m : Nat}

/-- Already valid families need coverage for comparison, without relation data. -/
theorem Generators.compare_eq_true (G : Generators J c n) (B : K ⥤ Type u)
    {Code : Fin n → Type v} (decode : ∀ i, Code i → B.obj (G.point i).right)
    (equal : ∀ i, Code i → Code i → Bool)
    (reflects : ∀ i a b, equal i a b = true ↔ decode i a = decode i b)
    (left right : ∀ i, Code i) (f g : FutureFamily J B c)
    (leftRealized : ∀ i, decode i (left i) = G.evaluate f i)
    (rightRealized : ∀ i, decode i (right i) = G.evaluate g i) :
    FiniteTable.compare equal left right = true ↔ f = g := by
  rw [FiniteTable.compare_eq_true decode equal reflects]
  constructor
  · intro same
    apply G.evaluate_injective B
    funext i
    exact (leftRealized i).symm.trans ((same i).trans (rightRealized i))
  · rintro rfl i
    exact (leftRealized i).trans (rightRealized i).symm

/-- Relation codes must realize both transports into their actual common endpoint. -/
theorem Presentation.check_eq_true {G : Generators J c n} (P : Presentation G m)
    (B : K ⥤ Type u) {Code : Fin m → Type v}
    (decode : ∀ r, Code r → B.obj (P.relation r).endpoint.right)
    (equal : ∀ r, Code r → Code r → Bool)
    (reflects : ∀ r a b, equal r a b = true ↔ decode r a = decode r b)
    (left right : ∀ r, Code r) (table : G.Table B)
    (leftRealized : ∀ r, decode r (left r) =
      B.map (P.relation r).leftMap.right (table (P.relation r).left))
    (rightRealized : ∀ r, decode r (right r) =
      B.map (P.relation r).rightMap.right (table (P.relation r).right)) :
    FiniteTable.compare equal left right = true ↔ ∀ r, (P.relation r).Holds table := by
  rw [FiniteTable.compare_eq_true decode equal reflects]
  simp only [leftRealized, rightRealized, Generators.Relation.Holds]

namespace Algebra

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  {θ : D ⟶ E} {B : D.Elements ⥤ Type u} {c : E.Elements}

noncomputable def evaluateGenerators (G : Generators (CategoryOfElements.map θ) c n)
    (f : ((valueDependentProduct θ).obj B).obj c) : G.Table B :=
  G.evaluate (dependentFamilyEquiv θ B c f)

theorem evaluateGenerators_apply (G : Generators (CategoryOfElements.map θ) c n)
    (f : ((valueDependentProduct θ).obj B).obj c) (i : Fin n) :
    evaluateGenerators G f i = (dependentProductEvaluation θ B).app (G.point i).right
      (((valueDependentProduct θ).obj B).map (G.point i).hom f) :=
  dependentFamilyEquiv_apply θ B c f _

/-- Construction requires compatibility of decoded entries, including duplicate generators. -/
noncomputable def decodePresentation {G : Generators (CategoryOfElements.map θ) c n}
    (P : Presentation G m) {Code : Fin n → Type v}
    (decode : ∀ i, Code i → B.obj (G.point i).right) (table : ∀ i, Code i)
    (compatible : ∀ r, (P.relation r).Holds (fun i => decode i (table i))) :
    ((valueDependentProduct θ).obj B).obj c :=
  (dependentPresentationEquiv θ B c P).symm ⟨fun i => decode i (table i), compatible⟩

theorem decodePresentation_entry {G : Generators (CategoryOfElements.map θ) c n}
    (P : Presentation G m) {Code : Fin n → Type v}
    (decode : ∀ i, Code i → B.obj (G.point i).right) (table : ∀ i, Code i)
    (compatible : ∀ r, (P.relation r).Holds (fun i => decode i (table i))) (i : Fin n) :
    evaluateGenerators G (decodePresentation P decode table compatible) i = decode i (table i) :=
  congrArg (fun t => t.val i) ((dependentPresentationEquiv θ B c P).apply_symm_apply
    ⟨fun i => decode i (table i), compatible⟩)

theorem compareGenerators_eq_true (G : Generators (CategoryOfElements.map θ) c n)
    {Code : Fin n → Type v} (decode : ∀ i, Code i → B.obj (G.point i).right)
    (equal : ∀ i, Code i → Code i → Bool)
    (reflects : ∀ i a b, equal i a b = true ↔ decode i a = decode i b)
    (left right : ∀ i, Code i) (f g : ((valueDependentProduct θ).obj B).obj c)
    (leftRealized : ∀ i, decode i (left i) = evaluateGenerators G f i)
    (rightRealized : ∀ i, decode i (right i) = evaluateGenerators G g i) :
    FiniteTable.compare equal left right = true ↔ f = g :=
  (G.compare_eq_true B decode equal reflects left right
    (dependentFamilyEquiv θ B c f) (dependentFamilyEquiv θ B c g)
    leftRealized rightRealized).trans (dependentFamilyEquiv θ B c).injective.eq_iff

end Algebra
end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Generators.compare_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Generators.compare_eq_true

/-- info: 'MinervaOrder.FutureEvidence.Presentation.check_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Presentation.check_eq_true

/-- info: 'MinervaOrder.FutureEvidence.Algebra.evaluateGenerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.evaluateGenerators

/-- info: 'MinervaOrder.FutureEvidence.Algebra.evaluateGenerators_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.evaluateGenerators_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.decodePresentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.decodePresentation

/-- info: 'MinervaOrder.FutureEvidence.Algebra.decodePresentation_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.decodePresentation_entry

/-- info: 'MinervaOrder.FutureEvidence.Algebra.compareGenerators_eq_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.compareGenerators_eq_true
