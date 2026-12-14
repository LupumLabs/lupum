import MinervaOrder.RestrictedEvidenceSupport

namespace MinervaOrder.RestrictedEvidence.Worlds

open CategoryTheory FunctorToTypesSlice

universe u w

variable {A : Type u} {D E F : Finset A ⥤ Type w}

def SingletonLifts (θ : D ⟶ E) : Prop :=
  ∀ a T (ha : a ∈ T), LiftsAlong θ (homOfLE (Finset.singleton_subset_iff.mpr ha))

/-- Exact aggregation tests singleton legs, including their identities, but not empty legs. -/
structure SingletonSubstitution (D E : Finset A ⥤ Type w) where
  map : D ⟶ E
  lifts : SingletonLifts map

def SingletonSubstitution.ofSubstitution (θ : Substitution D E) :
    SingletonSubstitution D E := ⟨θ.map, fun _ _ _ => θ.lifts _⟩

def SingletonSubstitution.id (D : Finset A ⥤ Type w) : SingletonSubstitution D D :=
  ofSubstitution (Substitution.id D)

def SingletonSubstitution.comp (θ : SingletonSubstitution D E)
    (ρ : SingletonSubstitution E F) : SingletonSubstitution D F where
  map := θ.map ≫ ρ.map
  lifts a T ha d y h := by
    obtain ⟨z, hz, hρ⟩ := ρ.lifts a T ha (θ.map.app T d) y h
    obtain ⟨x, hx, hθ⟩ := θ.lifts a T ha d z hz
    exact ⟨x, hx, by change ρ.map.app _ (θ.map.app _ x) = y; rw [hθ, hρ]⟩

theorem SingletonSubstitution.ext {θ ρ : SingletonSubstitution D E}
    (h : θ.map = ρ.map) : θ = ρ := by
  cases θ
  cases ρ
  cases h
  rfl

theorem SingletonSubstitution.id_comp (θ : SingletonSubstitution D E) :
    (id D).comp θ = θ := by
  apply SingletonSubstitution.ext
  simp [comp, id, ofSubstitution, Substitution.id]

theorem SingletonSubstitution.comp_id (θ : SingletonSubstitution D E) :
    θ.comp (id E) = θ := by
  apply SingletonSubstitution.ext
  simp [comp, id, ofSubstitution, Substitution.id]

theorem SingletonSubstitution.comp_assoc {G : Finset A ⥤ Type w}
    (θ : SingletonSubstitution D E) (ρ : SingletonSubstitution E F)
    (σ : SingletonSubstitution F G) : (θ.comp ρ).comp σ = θ.comp (ρ.comp σ) := by
  apply SingletonSubstitution.ext
  simp [comp]

def Reachable (D : Finset A ⥤ Type w) : Prop :=
  ∀ T (d : D.obj T), ∃ a, ∃ ha : a ∈ T, ∃ x : D.obj {a},
    D.map (homOfLE (Finset.singleton_subset_iff.mpr ha)) x = d

/-- A reachable target reduces every lifting problem to a singleton predecessor. -/
theorem SingletonSubstitution.lifts_of_reachable (θ : SingletonSubstitution D E)
    (reachable : Reachable E) : Lifts θ.map := by
  intro S T f d y hy
  obtain ⟨a, ha, y₀, he⟩ := reachable S y
  have haT : a ∈ T := (leOfHom f) ha
  have hsource : E.map (homOfLE (Finset.singleton_subset_iff.mpr haT)) y₀ =
      θ.map.app T d := by
    calc
      _ = E.map f (E.map (homOfLE (Finset.singleton_subset_iff.mpr ha)) y₀) :=
        E.map_comp_apply _ _ _
      _ = _ := by rw [he, hy]
  obtain ⟨x, hx, hθ⟩ := θ.lifts a T haT d y₀ hsource
  refine ⟨D.map (homOfLE (Finset.singleton_subset_iff.mpr ha)) x, ?_, ?_⟩
  · rw [← D.map_comp_apply]
    exact hx
  · rw [θ.map.naturality_apply, hθ, he]

def SingletonSubstitution.toSubstitution (θ : SingletonSubstitution D E)
    (reachable : Reachable E) : Substitution D E :=
  ⟨θ.map, θ.lifts_of_reachable reachable⟩

theorem aggregate_singleton_reindex (hD : FiniteTransport D) (hE : FiniteTransport E)
    (θ : SingletonSubstitution D E) (B : E.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : E.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (T : Finset A) (d : D.obj T) :
    aggregate hD (reindex θ.map B) (fun a x => branch a (θ.map.app {a} x)) T d =
      aggregate hE B branch T (θ.map.app T d) := by
  classical
  unfold aggregate
  apply Finset.biUnion_congr rfl
  intro a _
  exact propagate_reindex_of_lifts hD hE θ.map B _ (θ.lifts a.1 T a.2) _ d

theorem aggregate_seed_subset (hD : FiniteTransport D) {B : D.Elements ⥤ Type w}
    (M : Computation B) (T : Finset A) (d : D.obj T) :
    aggregate hD B (fun a x => M.app ⟨{a}, x⟩) T d ⊆ M.app ⟨T, d⟩ := by
  intro b hb
  obtain ⟨a, ha, h⟩ := (mem_aggregate hD B _ T d b).1 hb
  obtain ⟨x, hx, b₀, h₀, he⟩ := (mem_propagate hD B _ _ d b).1 h
  exact he ▸ M.transport (CategoryOfElements.homMk _ _ _ hx) h₀

theorem aggregate_empty_seed (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (T : Finset A) (d : D.obj T) : aggregate hD B (fun _ _ => ∅) T d = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨a, ha, h⟩ := (mem_aggregate hD B _ T d b).1 hb
  obtain ⟨x, hx, b₀, h₀, he⟩ := (mem_propagate hD B _ _ d b).1 h
  exact Finset.notMem_empty b₀ h₀

/-- Generatedness is a checked boundary on a lax computation, not an ambient convention. -/
structure Generated (hD : FiniteTransport D) (B : D.Elements ⥤ Type w) where
  computation : Computation B
  generated : ∀ T d, computation.app ⟨T, d⟩ =
    aggregate hD B (fun a x => computation.app ⟨{a}, x⟩) T d

variable {hD : FiniteTransport D} {hE : FiniteTransport E}

def Generated.seed {B : D.Elements ⥤ Type w} (M : Generated hD B)
    (a : A) (x : D.obj {a}) : Finset (B.obj ⟨{a}, x⟩) := M.computation.app ⟨{a}, x⟩

noncomputable def Generated.ofSeed {B : D.Elements ⥤ Type w}
    (hD : FiniteTransport D)
    (seed : ∀ a, ∀ x : D.obj {a}, Finset (B.obj ⟨{a}, x⟩)) : Generated hD B where
  computation := aggregateComputation hD B seed
  generated T d := by
    change aggregate hD B seed T d =
      aggregate hD B (fun a x => aggregate hD B seed {a} x) T d
    simp only [aggregate_singleton]

theorem Generated.seed_ofSeed {B : D.Elements ⥤ Type w}
    (hD : FiniteTransport D) (seed : ∀ a, ∀ x : D.obj {a}, Finset (B.obj ⟨{a}, x⟩))
    (a : A) (x : D.obj {a}) : (ofSeed hD seed).seed a x = seed a x :=
  aggregate_singleton hD B seed a x

def Generated.reindex {B : E.Elements ⥤ Type w}
    (θ : SingletonSubstitution D E) (M : Generated hE B)
    (hD : FiniteTransport D) : Generated hD (RestrictedEvidence.reindex θ.map B) where
  computation := M.computation.reindex θ.map
  generated T d := by
    change M.computation.app ⟨T, θ.map.app T d⟩ =
      aggregate hD (RestrictedEvidence.reindex θ.map B) (fun a x => M.seed a (θ.map.app {a} x)) T d
    rw [aggregate_singleton_reindex hD hE θ B M.seed, M.generated]
    rfl

theorem Generated.computation_reindex {B : E.Elements ⥤ Type w}
    (θ : SingletonSubstitution D E) (M : Generated hE B) (hD : FiniteTransport D) :
    (M.reindex θ hD).computation = M.computation.reindex θ.map := rfl

def Generated.support {B : D.Elements ⥤ Type w} (M : Generated hD B) :
    Finset A ⥤ Type w := M.computation.supportContext

theorem Generated.finite_support {B : D.Elements ⥤ Type w}
    (M : Generated hD B) : FiniteTransport M.support :=
  M.computation.finite_supportContext hD

theorem Generated.reachable_support {B : D.Elements ⥤ Type w}
    (M : Generated hD B) : Reachable M.support := by
  intro T ⟨d, b, hb⟩
  rw [M.generated] at hb
  obtain ⟨a, ha, h⟩ := (mem_aggregate hD B M.seed T d b).1 hb
  obtain ⟨x, hx, b₀, h₀, he⟩ := (mem_propagate hD B _ (M.seed a) d b).1 h
  refine ⟨a, ha, ⟨x, b₀, h₀⟩, ?_⟩
  subst d
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext he))

def Generated.supportSubstitution {B : E.Elements ⥤ Type w}
    (θ : SingletonSubstitution D E) (M : Generated hE B) (hD : FiniteTransport D) :
    SingletonSubstitution (M.reindex θ hD).support M.support where
  map := M.computation.supportMap θ.map
  lifts a T ha := liftsAlong_extension θ.map M.computation.support _ (θ.lifts a T ha)

/-- Once the target is returned support, the existing all-arrow interface is available. -/
def Generated.supportSubstitutionAll {B : E.Elements ⥤ Type w}
    (θ : SingletonSubstitution D E) (M : Generated hE B) (hD : FiniteTransport D) :
    Substitution (M.reindex θ hD).support M.support :=
  (M.supportSubstitution θ hD).toSubstitution M.reachable_support

def Generated.returnValue {B : D.Elements ⥤ Type w} (hD : FiniteTransport D)
    (reachable : Reachable D) (value : ReadOnlyValue B) : Generated hD B where
  computation := Computation.returnValue value
  generated T d := by
    classical
    apply Finset.Subset.antisymm
    · intro b hb
      have hb' : b = value.app ⟨T, d⟩ := Finset.mem_singleton.mp hb
      subst b
      obtain ⟨a, ha, x, hx⟩ := reachable T d
      apply (mem_aggregate hD B _ T d _).2
      refine ⟨a, ha, ?_⟩
      exact (mem_propagate hD B _ _ d _).2
        ⟨x, hx, value.app ⟨{a}, x⟩, Finset.mem_singleton_self _, value.natural _⟩
    · exact aggregate_seed_subset hD (Computation.returnValue value) T d

end MinervaOrder.RestrictedEvidence.Worlds

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.ofSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.ofSeed

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.reindex

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.supportSubstitutionAll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.supportSubstitutionAll

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.returnValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.returnValue

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.ext

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.id_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.id_comp

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.comp_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.comp_id

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.comp_assoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.comp_assoc

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.lifts_of_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.SingletonSubstitution.lifts_of_reachable

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_singleton_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_singleton_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_seed_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_seed_subset

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.aggregate_empty_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.aggregate_empty_seed

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.seed_ofSeed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.seed_ofSeed

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.computation_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.computation_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.finite_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.finite_support

/-- info: 'MinervaOrder.RestrictedEvidence.Worlds.Generated.reachable_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Worlds.Generated.reachable_support
