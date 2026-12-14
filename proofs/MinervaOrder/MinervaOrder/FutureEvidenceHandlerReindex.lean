import MinervaOrder.FutureEvidenceAggregate

/-!
# Reindexing dependent handlers

Tagging commutes with the specified context extension. This equality transports
the whole handler action and induces a comparison between supplied aggregates.
No existence or invertibility of aggregates is assumed.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A A' : C ⥤ Type u} (θ : A' ⟶ A)

theorem tag_precompose_context {B : A.Elements ⥤ Type u} {x : A'.Elements}
    (R : Behavior B ((CategoryOfElements.map θ).obj x)) :
    (tag (R.precompose (CategoryOfElements.map θ))).map (extensionMap θ B) = tag R := by
  apply Behavior.ext_mem
  intro e f w
  rw [Behavior.mem_map, mem_tag_of R f (θ.naturality_apply f x.2).symm
    ((CategoryOfElements.map θ).map (liftArrow x f)) rfl]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_tag _ f v).mp hv
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨A'.map f x.2, p⟩, (mem_tag _ f _).mpr ⟨p, hp, rfl⟩, rfl⟩

theorem tag_extendContext {B : A.Elements ⥤ Type u} {x : A'.Elements}
    (R : Behavior (CategoryOfElements.map θ ⋙ B) x) :
    tag (R.extendContext θ) = (tag R).map (extensionMap θ B) := by
  have same := tag_precompose_context θ (R.extendContext θ)
  rw [Behavior.precompose_extendContext] at same
  exact same.symm

namespace DependentHandler

variable {P : Algebra A.Elements} {Q Q' : Algebra C}

noncomputable def precomp {P' : Algebra A.Elements} (h : DependentHandler P Q)
    (m : P' ⟶ P) : DependentHandler P' Q where
  j := totalNatTrans m.f ≫ h.j
  full x R := by
    change h.j.app x.1 ⟨x.2, m.f.app x (P'.a.app x R)⟩ = _
    rw [Algebra.hom_action]
    exact (h.full x (R.map m.f)).trans
      (congrArg (Q.a.app x.1) ((congrArg (fun V => V.map h.j) (tag_map m.f R)).trans
        (Behavior.map_map (totalNatTrans m.f) h.j (tag R))))

noncomputable def reindex (h : DependentHandler P Q) :
    DependentHandler ((Algebra.reindex θ).obj P) Q where
  j := extensionMap θ P.A ≫ h.j
  full x R := by
    change h.j.app x.1 ⟨θ.app x.1 x.2, P.a.app _ (R.extendContext θ)⟩ = _
    exact (h.full ((CategoryOfElements.map θ).obj x) (R.extendContext θ)).trans
      (congrArg (Q.a.app x.1) ((congrArg (fun V => V.map h.j) (tag_extendContext θ R)).trans
        (Behavior.map_map (extensionMap θ P.A) h.j (tag R))))

theorem reindex_apply (h : DependentHandler P Q) (c : C) (a : A'.obj c)
    (p : P.A.obj ⟨c, θ.app c a⟩) :
    (h.reindex θ).j.app c ⟨a, p⟩ = h.j.app c ⟨θ.app c a, p⟩ := rfl

theorem reindex_comp (h : DependentHandler P Q) (m : Q ⟶ Q') :
    (h.comp m).reindex θ = (h.reindex θ).comp m := by
  apply DependentHandler.ext
  exact (Category.assoc _ _ _).symm

theorem reindex_identity (h : DependentHandler P Q) :
    h.reindex (𝟙 A) = h.precomp ((Algebra.reindexIdentity (D := A)).hom.app P) := by
  apply DependentHandler.ext
  rfl

theorem reindex_composition {A'' : C ⥤ Type u} (ρ : A ⟶ A'')
    {P : Algebra A''.Elements} (h : DependentHandler P Q) :
    h.reindex (θ ≫ ρ) = ((h.reindex ρ).reindex θ).precomp
      ((Algebra.reindexComposition θ ρ).hom.app P) := by
  apply DependentHandler.ext
  rfl

theorem reindex_precomp {P' : Algebra A.Elements} (h : DependentHandler P Q) (m : P' ⟶ P) :
    (h.precomp m).reindex θ = (h.reindex θ).precomp ((Algebra.reindex θ).map m) := by
  apply DependentHandler.ext
  rfl

end DependentHandler

namespace Aggregate

variable {P : Algebra A.Elements} (G : Aggregate P)
    (G' : Aggregate ((Algebra.reindex θ).obj P))

noncomputable def reindexComparison : G'.algebra ⟶ G.algebra :=
  G'.desc (G.unit.reindex θ)

theorem unit_reindexComparison : G'.unit.comp (G.reindexComparison θ G') = G.unit.reindex θ :=
  G'.fac _

theorem reindexComparison_desc {Q : Algebra C} (h : DependentHandler P Q) :
    G.reindexComparison θ G' ≫ G.desc h = G'.desc (h.reindex θ) := by
  unfold reindexComparison
  rw [← G'.desc_naturality, ← DependentHandler.reindex_comp, G.fac]

end Aggregate

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.tag_precompose_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag_precompose_context

/-- info: 'MinervaOrder.FutureEvidence.tag_extendContext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag_extendContext

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.precomp

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.reindex

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.reindex_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.reindex_apply

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.reindex_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.reindex_comp

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.reindex_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.reindex_identity

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.reindex_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.reindex_composition

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.reindex_precomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.reindex_precomp

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.reindexComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.reindexComparison

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.unit_reindexComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.unit_reindexComparison

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.reindexComparison_desc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.reindexComparison_desc
