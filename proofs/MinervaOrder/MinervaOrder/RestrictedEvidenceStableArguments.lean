import MinervaOrder.RestrictedEvidence

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u v w

variable {C : Type u} [Category.{v} C] {E : C ⥤ Type w}

/-- A comprehension is Cartesian exactly when every argument transport is bijective. -/
theorem cartesian_totalProjection_iff (A : E.Elements ⥤ Type w) :
    Cartesian (totalProjection A) ↔
      ∀ {s t : E.Elements} (f : s ⟶ t), Function.Bijective (A.map f) := by
  constructor
  · intro stable
    rintro ⟨s, x⟩ ⟨t, y⟩ ⟨f, h⟩
    change s ⟶ t at f
    change E.map f x = y at h
    subst y
    constructor
    · intro a b same
      have pairs : (⟨x, a⟩ : (totalFunctor A).obj s) = ⟨x, b⟩ :=
        stable.2 f (Sigma.ext rfl (heq_of_eq same)) rfl
      exact eq_of_heq (Sigma.mk.inj pairs).2
    · intro b
      obtain ⟨⟨z, a⟩, mapped, atBase⟩ := stable.1 f ⟨E.map f x, b⟩ x rfl
      change z = x at atBase
      subst z
      exact ⟨a, eq_of_heq (Sigma.mk.inj mapped).2⟩
  · intro bijective
    constructor
    · rintro s t f ⟨y, b⟩ x h
      change E.map f x = y at h
      subst y
      obtain ⟨a, mapped⟩ :=
        (bijective (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, E.map f x⟩ f rfl)).2 b
      exact ⟨⟨x, a⟩, Sigma.ext rfl (heq_of_eq mapped), rfl⟩
    · rintro s t f ⟨x, a⟩ ⟨y, b⟩ mapped sameBase
      change x = y at sameBase
      subst y
      have same : a = b :=
        (bijective (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, E.map f x⟩ f rfl)).1
          (eq_of_heq (Sigma.mk.inj mapped).2)
      exact Sigma.ext rfl (heq_of_eq same)

theorem cartesian_totalProjection_reindex {D : C ⥤ Type w} (σ : D ⟶ E)
    (A : E.Elements ⥤ Type w) (stable : Cartesian (totalProjection A)) :
    Cartesian (totalProjection (reindex σ A)) := by
  apply (cartesian_totalProjection_iff _).2
  intro s t f
  exact (cartesian_totalProjection_iff A).1 stable ((CategoryOfElements.map σ).map f)

/-- Natural application graphs lift when argument transport cannot merge predecessors. -/
theorem ReadOnlyValue.graph_cartesian_of_injective {A : E.Elements ⥤ Type w}
    (v : ReadOnlyValue A)
    (injective : ∀ {s t : E.Elements} (f : s ⟶ t), Function.Injective (A.map f)) :
    Cartesian v.graph := by
  apply (graph_cartesian_iff v).2
  apply (graph_lifts_iff v).2
  intro s t f a same
  exact injective f (same.trans (v.natural f).symm)

theorem ReadOnlyValue.graph_cartesian_of_stable {A : E.Elements ⥤ Type w}
    (v : ReadOnlyValue A) (stable : Cartesian (totalProjection A)) :
    Cartesian v.graph :=
  v.graph_cartesian_of_injective (fun f => ((cartesian_totalProjection_iff A).1 stable f).1)

end MinervaOrder.RestrictedEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.cartesian_totalProjection_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.cartesian_totalProjection_iff

/-- info: 'MinervaOrder.RestrictedEvidence.cartesian_totalProjection_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.cartesian_totalProjection_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.ReadOnlyValue.graph_cartesian_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.ReadOnlyValue.graph_cartesian_of_injective

/-- info: 'MinervaOrder.RestrictedEvidence.ReadOnlyValue.graph_cartesian_of_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.ReadOnlyValue.graph_cartesian_of_stable
