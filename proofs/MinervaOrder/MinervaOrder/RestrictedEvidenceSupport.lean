import MinervaOrder.RestrictedEvidenceSequencing

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u v w

variable {C : Type u} [Category.{v} C] {B : C ⥤ Type w}

/-- Membership is retained in the type of every transported witness. -/
def Computation.support (M : Computation B) : C ⥤ Type w where
  obj c := {b // b ∈ M.app c}
  map f := ↾fun b ↦ ⟨B.map f b.1, M.transport f b.2⟩
  map_id c := by
    ext b
    exact B.map_id_apply c b.1
  map_comp f g := by
    ext b
    exact B.map_comp_apply f g b.1

def Computation.supportInclusion (M : Computation B) : M.support ⟶ B where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

def Computation.selected (M : Computation B) : Computation M.support where
  app c := (M.app c).attach
  transport := by
    intro s t f b _
    exact Finset.mem_attach _ _

/-- Finite selected fibres suffice even when ambient evidence transports merge infinitely. -/
theorem Computation.finite_support (M : Computation B) : FiniteTransport M.support := by
  intro s t f y
  change {x : {b // b ∈ M.app s} | M.support.map f x = y}.Finite
  exact Set.toFinite _

variable {D E : C ⥤ Type w}

def Computation.supportContext {B : D.Elements ⥤ Type w} (M : Computation B) :
    C ⥤ Type w := totalFunctor M.support

theorem Computation.finite_supportContext {B : D.Elements ⥤ Type w}
    (hD : FiniteTransport D) (M : Computation B) : FiniteTransport M.supportContext :=
  finite_total hD M.support M.finite_support

/-- Lax reindexing identifies support fibres without an exactness assumption. -/
theorem Computation.support_reindex {B : E.Elements ⥤ Type w}
    (θ : D ⟶ E) (M : Computation B) :
    (M.reindex θ).support = RestrictedEvidence.reindex θ M.support := rfl

def Computation.supportMap {B : E.Elements ⥤ Type w}
    (θ : D ⟶ E) (M : Computation B) :
    (M.reindex θ).supportContext ⟶ M.supportContext := extensionMap θ M.support

theorem Computation.supportMap_comp {F : C ⥤ Type w} {B : F.Elements ⥤ Type w}
    (θ : D ⟶ E) (ρ : E ⟶ F) (M : Computation B) :
    M.supportMap (θ ≫ ρ) = (M.reindex ρ).supportMap θ ≫ M.supportMap ρ := rfl

private def supportPullbackEquiv {B : E.Elements ⥤ Type w}
    (θ : D ⟶ E) (M : Computation B) (s : C) :
    (M.reindex θ).supportContext.obj s ≃
      (pullback θ (totalProjection M.support)).obj s where
  toFun p := ⟨(p.1, ⟨θ.app s p.1, p.2⟩), rfl⟩
  invFun := by
    rintro ⟨⟨y, ⟨x, b⟩⟩, h⟩
    change θ.app s y = x at h
    subst x
    exact ⟨y, b⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨y, ⟨x, b⟩⟩, h⟩
    change θ.app s y = x at h
    subst x
    rfl

def Computation.supportPullbackIso {B : E.Elements ⥤ Type w}
    (θ : D ⟶ E) (M : Computation B) :
    (M.reindex θ).supportContext ≅ pullback θ (totalProjection M.support) :=
  NatIso.ofComponents (fun s => (supportPullbackEquiv θ M s).toIso) (by
    intro s t f
    ext p
    change (supportPullbackEquiv θ M t) ((M.reindex θ).supportContext.map f p) =
      (pullback θ (totalProjection M.support)).map f ((supportPullbackEquiv θ M s) p)
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (M.supportMap θ).app t ((M.reindex θ).supportContext.map f p) =
        M.supportContext.map f ((M.supportMap θ).app s p)
      exact (M.supportMap θ).naturality_apply f p)

end MinervaOrder.RestrictedEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.support

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.selected

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.supportPullbackIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.supportPullbackIso

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.finite_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.finite_support

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.finite_supportContext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.finite_supportContext

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.support_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.support_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.supportMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.supportMap_comp
