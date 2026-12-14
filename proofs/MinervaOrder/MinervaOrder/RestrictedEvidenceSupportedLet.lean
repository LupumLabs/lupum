import MinervaOrder.RestrictedEvidenceGenerated

namespace MinervaOrder.RestrictedEvidence.Worlds

open CategoryTheory FunctorToTypesSlice

universe u w

variable {A : Type u} {D E : Finset A ⥤ Type w}
  {hD : FiniteTransport D} {hE : FiniteTransport E}

/-- The continuation is generated over precisely the first computation's returned support. -/
def Generated.bind {B : D.Elements ⥤ Type w} (M : Generated hD B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F) :
    Generated hD (sigmaDisplay M.computation.support F) where
  computation := M.computation.selected.bindExtended N.computation
  generated T d := by
    classical
    apply Finset.Subset.antisymm
    · rintro ⟨b, z⟩ member
      have hz : z ∈ N.computation.app ⟨T, ⟨d, b⟩⟩ := (Finset.mem_sigma.mp member).2
      rw [N.generated] at hz
      obtain ⟨a, ha, hz⟩ := (mem_aggregate M.finite_support F N.seed T ⟨d, b⟩ z).1 hz
      obtain ⟨⟨x, b₀⟩, hx, z₀, h₀, he⟩ :=
        (mem_propagate M.finite_support F _ (N.seed a) ⟨d, b⟩ z).1 hz
      have hd : D.map (homOfLE (Finset.singleton_subset_iff.mpr ha)) x = d :=
        congrArg Sigma.fst hx
      subst d
      have hb : M.computation.support.map
          (CategoryOfElements.homMk _ _ (homOfLE (Finset.singleton_subset_iff.mpr ha)) rfl) b₀ = b :=
        eq_of_heq (Sigma.mk.inj hx).2
      subst b
      apply (mem_aggregate hD (sigmaDisplay M.computation.support F) _ T _ _).2
      refine ⟨a, ha, ?_⟩
      apply (mem_propagate hD (sigmaDisplay M.computation.support F) _ _ _ _).2
      refine ⟨x, rfl, ⟨b₀, z₀⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, h₀⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq he)
    · exact aggregate_seed_subset hD (M.computation.selected.bindExtended N.computation) T d

theorem Generated.bind_fusion {B : D.Elements ⥤ Type w} (M : Generated hD B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F)
    (T : Finset A) (d : D.obj T) :
    (M.bind N).computation.app ⟨T, d⟩ =
      aggregate hD (sigmaDisplay M.computation.support F)
        (fun a x => (M.seed a x).attach.sigma (fun b => N.seed a ⟨x, b⟩)) T d :=
  (M.bind N).generated T d

theorem Generated.bind_reindex {B : E.Elements ⥤ Type w} (M : Generated hE B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F)
    (θ : SingletonSubstitution D E) (hD : FiniteTransport D) :
    ((M.bind N).reindex θ hD).computation =
      ((M.reindex θ hD).bind
        (N.reindex (M.supportSubstitution θ hD) (M.reindex θ hD).finite_support)).computation := rfl

private def bindSupportEquiv {B : D.Elements ⥤ Type w} (M : Generated hD B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F)
    (T : Finset A) : (M.bind N).support.obj T ≃ N.support.obj T where
  toFun := by
    rintro ⟨d, ⟨b, z⟩, member⟩
    exact ⟨⟨d, b⟩, z, (Finset.mem_sigma.mp member).2⟩
  invFun := by
    rintro ⟨⟨d, b⟩, z, member⟩
    exact ⟨d, ⟨b, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, member⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Flattened and nested supports retain the same complete dependent prefix. -/
def Generated.bindSupportIso {B : D.Elements ⥤ Type w} (M : Generated hD B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F) :
    (M.bind N).support ≅ N.support :=
  NatIso.ofComponents (fun T => (bindSupportEquiv M N T).toIso) (by
    intro S T f
    ext p
    rfl)

def Generated.bindSupportSubstitution {B : D.Elements ⥤ Type w} (M : Generated hD B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F) :
    SingletonSubstitution (M.bind N).support N.support :=
  SingletonSubstitution.ofSubstitution (Substitution.ofIso (M.bindSupportIso N))

/-- A third dependent stage can be reindexed from the nested prefix to its flattened support. -/
def Generated.bindNext {B : D.Elements ⥤ Type w} (M : Generated hD B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F)
    {G : N.support.Elements ⥤ Type w} (P : Generated N.finite_support G) :=
  (M.bind N).bind (P.reindex (M.bindSupportSubstitution N) (M.bind N).finite_support)

theorem supported_let_base_change {B : E.Elements ⥤ Type w} (M : Generated hE B)
    {F : M.support.Elements ⥤ Type w} (N : Generated M.finite_support F)
    (θ : SingletonSubstitution D E) (hD : FiniteTransport D)
    (T : Finset A) (e : E.obj T) :
    Lifts (M.supportSubstitution θ hD).map ∧
    Nonempty ((M.reindex θ hD).support ≅
      pullback θ.map (totalProjection M.computation.support)) ∧
    (M.bind N).computation.app ⟨T, e⟩ =
      aggregate hE (sigmaDisplay M.computation.support F)
        (fun a x => (M.seed a x).attach.sigma (fun b => N.seed a ⟨x, b⟩)) T e ∧
    ((M.bind N).reindex θ hD).computation =
      ((M.reindex θ hD).bind
        (N.reindex (M.supportSubstitution θ hD) (M.reindex θ hD).finite_support)).computation :=
  ⟨(M.supportSubstitutionAll θ hD).lifts, ⟨M.computation.supportPullbackIso θ.map⟩,
    M.bind_fusion N T e, M.bind_reindex N θ hD⟩

end MinervaOrder.RestrictedEvidence.Worlds

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.bind

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.bindSupportIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.bindSupportIso

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.bindNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.bindNext

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.bind_fusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.bind_fusion

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.bind_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.bind_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.supported_let_base_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.supported_let_base_change
