import MinervaOrder.FutureEvidenceCoequalizers
import MinervaOrder.FutureEvidenceAggregate

/-! Every full family has a same-universe aggregate, with its universal handler. -/

namespace MinervaOrder.FutureEvidence.Aggregate

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- No carrier quotient or surjectivity premise is needed. -/
noncomputable def canonical (P : Algebra A.Elements) : Aggregate P :=
  ofCoequalizer P
    (Algebra.coequalizerCofork (presentResolve P) (presentTag P))
    (Algebra.coequalizerIsColimit (presentResolve P) (presentTag P))

/-- The general construction recovers the existing free-family aggregate. -/
noncomputable def canonicalFreeIso (B : A.Elements ⥤ Type u) :
    (canonical (monad.free.obj B)).algebra ≅ monad.free.obj (totalFunctor B) :=
  (canonical (monad.free.obj B)).uniqueIso (free B)

theorem canonicalFreeIso_unit (B : A.Elements ⥤ Type u) :
    (canonical (monad.free.obj B)).unit.comp (canonicalFreeIso B).hom = (free B).unit :=
  (canonical (monad.free.obj B)).unit_uniqueIso (free B)

end MinervaOrder.FutureEvidence.Aggregate

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.canonical

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.canonicalFreeIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.canonicalFreeIso

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.canonicalFreeIso_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.canonicalFreeIso_unit
