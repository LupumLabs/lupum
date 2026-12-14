import MinervaOrder.FutureEvidenceTrajectory

/-!
# Resolution along an algebra index

The filter retains the supplied entries on the resolved index's trajectory.
Its multiplication law uses antisymmetry of the index algebra order. No
finite total support or executable equality test is assumed.
-/

namespace MinervaOrder.FutureEvidence.ResolvedIndex

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] (G : Algebra C)
  {B D : G.A.Elements ⥤ Type u}

noncomputable def indexMap : diagram (totalFunctor B) ⟶ G.A :=
  map (totalProjection B) ≫ G.a

noncomputable def resolve {c : C} (R : Behavior (totalFunctor B) c) : G.A.obj c :=
  G.a.app c (R.map (totalProjection B))

theorem index_restrict {c d : C} (R : Behavior (totalFunctor B) c) (f : c ⟶ d) :
    resolve G (B := B) (R.restrict f) = G.A.map f (resolve G (B := B) R) :=
  (indexMap G (B := B)).naturality_apply f R

theorem index_pure {c : C} (w : (totalFunctor B).obj c) :
    resolve G (B := B) (Behavior.pure w) = w.1 := by
  change G.a.app c ((Behavior.pure w).map (totalProjection B)) = w.1
  rw [Behavior.map_pure, Algebra.action_pure]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem index_join {c : C} (R : Behavior (diagram (totalFunctor B)) c) :
    resolve G (B := B) R.join = G.a.app c (R.map (indexMap G (B := B))) := by
  change G.a.app c (R.join.map (totalProjection B)) = _
  rw [Behavior.join_map, Algebra.action_join, Behavior.map_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
noncomputable def filter : diagram (totalFunctor B) ⟶ totalFunctor (diagram B) where
  app c := ↾fun R => ⟨resolve G (B := B) R, selectProfile ⟨c, resolve G (B := B) R⟩ R⟩
  naturality c d f := by
    ext R
    let lifted := CategoryOfElements.homMk (F := G.A)
      ⟨c, resolve G (B := B) R⟩ ⟨d, resolve G (B := B) (R.restrict f)⟩ f
      (index_restrict G R f).symm
    change (⟨resolve G (B := B) (R.restrict f),
      selectProfile ⟨d, resolve G (B := B) (R.restrict f)⟩ (R.restrict f)⟩ :
      (totalFunctor (diagram B)).obj d) =
      (totalFunctor (diagram B)).map f ⟨resolve G (B := B) R,
        selectProfile ⟨c, resolve G (B := B) R⟩ R⟩
    exact (congrArg (fun S : Behavior B ⟨d, resolve G (B := B) (R.restrict f)⟩ =>
      (⟨resolve G (B := B) (R.restrict f), S⟩ : (totalFunctor (diagram B)).obj d))
      (selectProfile_restrict (A := G.A) (B := B)
        (x := ⟨c, resolve G (B := B) R⟩)
        (y := ⟨d, resolve G (B := B) (R.restrict f)⟩) R lifted).symm).trans
      (total_map_mk (B := diagram B) lifted _).symm

theorem filter_index {c : C} (R : Behavior (totalFunctor B) c) :
    ((filter G (B := B)).app c R).1 = resolve G (B := B) R := rfl

theorem filter_eq {c : C} (R : Behavior (totalFunctor B) c) (a : G.A.obj c)
    (same : resolve G (B := B) R = a) :
    (filter G (B := B)).app c R =
      (⟨a, selectProfile ⟨c, a⟩ R⟩ : (totalFunctor (diagram B)).obj c) := by
  subst a
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem filter_pure {c : C} (w : (totalFunctor B).obj c) :
    (filter G (B := B)).app c (Behavior.pure w) =
      (totalNatTrans (unit B)).app c w := by
  rcases w with ⟨a, b⟩
  refine (filter_eq G _ a (index_pure G _)).trans ?_
  change (⟨a, selectProfile ⟨c, a⟩ (Behavior.pure ⟨a, b⟩)⟩ :
    (totalFunctor (diagram B)).obj c) = ⟨a, Behavior.pure b⟩
  apply congrArg (fun S : Behavior B ⟨c, a⟩ =>
    (⟨a, S⟩ : (totalFunctor (diagram B)).obj c))
  exact (congrArg (selectProfile ⟨c, a⟩) (tag_pure b).symm).trans (selectProfile_tag (Behavior.pure b))

theorem index_map (β : B ⟶ D) {c : C} (R : Behavior (totalFunctor B) c) :
    resolve G (B := D) (R.map (totalNatTrans β)) = resolve G (B := B) R := by
  change G.a.app c ((R.map (totalNatTrans β)).map (totalProjection D)) = _
  rw [Behavior.map_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem filter_map (β : B ⟶ D) {c : C} (R : Behavior (totalFunctor B) c) :
    (filter G (B := D)).app c (R.map (totalNatTrans β)) =
      (totalNatTrans (map β)).app c ((filter G (B := B)).app c R) := by
  refine (filter_eq G _ (resolve G (B := B) R) (index_map G β R)).trans ?_
  exact congrArg (fun S : Behavior D ⟨c, resolve G (B := B) R⟩ =>
    (⟨resolve G (B := B) R, S⟩ : (totalFunctor (diagram D)).obj c))
    (selectProfile_map β ⟨c, resolve G (B := B) R⟩ R)

theorem inner_index {c d : C} (R : Behavior (diagram (totalFunctor B)) c)
    (f : c ⟶ d) (Q : Behavior (totalFunctor B) d) (outer : Q ∈ R.app f)
    (w : (totalFunctor B).obj d) (inner : w ∈ Q.app (𝟙 d))
    (resolved : w.1 = G.A.map f (resolve G (B := B) R.join)) :
    resolve G (B := B) Q = w.1 := by
  apply AlgebraOrder.Le.antisymm
  · rw [resolved, index_join]
    exact AlgebraOrder.action_upper_bound G (R.map (indexMap G (B := B))) f _
      ((Behavior.mem_map _ R f _).mpr ⟨Q, outer, rfl⟩)
  · have below := AlgebraOrder.action_upper_bound G (Q.map (totalProjection B)) (𝟙 d) w.1
      ((Behavior.mem_map _ Q (𝟙 d) _).mpr ⟨w, inner, rfl⟩)
    simpa only [G.A.map_id_apply, resolve] using below

set_option backward.isDefEq.respectTransparency false in
theorem select_join {c : C} (R : Behavior (diagram (totalFunctor B)) c) :
    selectProfile (⟨c, resolve G (B := B) R.join⟩ : G.A.Elements) R.join =
      (selectProfile (⟨c, resolve G (B := B) R.join⟩ : G.A.Elements)
        (R.map (filter G (B := B)))).join := by
  apply Behavior.ext_mem
  intro y f p
  rw [mem_selectProfile, CurrentGenerated.mem_join_iff, CurrentGenerated.mem_join_iff]
  constructor
  · rintro ⟨Q, outer, inner⟩
    have same := inner_index G R f.1 Q outer ⟨y.2, p⟩ inner f.property.symm
    let S : Behavior B y := selectProfile y Q
    refine ⟨S, (mem_selectProfile (A := G.A) (B := diagram B)
      ⟨c, resolve G (B := B) R.join⟩ (R.map (filter G (B := B))) f S).mpr ?_, ?_⟩
    · apply (Behavior.mem_map (filter G (B := B)) R f.1 ⟨y.2, S⟩).mpr
      refine ⟨Q, outer, ?_⟩
      exact filter_eq G Q y.2 same
    · exact (mem_selectProfile y Q (𝟙 y) p).mpr inner
  · rintro ⟨S, outer, inner⟩
    obtain ⟨Q, hQ, same⟩ := (Behavior.mem_map (filter G (B := B)) R f.1 ⟨y.2, S⟩).mp
      ((mem_selectProfile (A := G.A) (B := diagram B)
        ⟨c, resolve G (B := B) R.join⟩ (R.map (filter G (B := B))) f S).mp outer)
    have member : p ∈ (selectProfile y Q).app (𝟙 y) := by
      have indices := congrArg Sigma.fst same
      change resolve G (B := B) Q = y.2 at indices
      have payload := (Sigma.mk.inj ((filter_eq G Q y.2 indices).symm.trans same)).2.eq
      exact payload.symm ▸ inner
    exact ⟨Q, hQ, (mem_selectProfile y Q (𝟙 y) p).mp member⟩

set_option backward.isDefEq.respectTransparency false in
theorem resolve_filter {c : C} (R : Behavior (diagram (totalFunctor B)) c) :
    resolve G (B := diagram B) (R.map (filter G)) = resolve G (B := B) R.join := by
  change G.a.app c ((R.map (filter G)).map (totalProjection (diagram B))) = _
  rw [Behavior.map_map, index_join]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem filter_join {c : C} (R : Behavior (diagram (totalFunctor B)) c) :
    (filter G).app c R.join =
      (totalNatTrans (multiplication B)).app c
        ((filter G).app c (R.map (filter G (B := B)))) := by
  let a := resolve G (B := B) R.join
  have selected := congrArg (fun S : Behavior B ⟨c, a⟩ =>
    (⟨a, S⟩ : (totalFunctor (diagram B)).obj c)) (select_join G R)
  exact selected.trans (congrArg ((totalNatTrans (multiplication B)).app c)
    (filter_eq G (R.map (filter G (B := B))) a (resolve_filter G R)).symm)

end MinervaOrder.FutureEvidence.ResolvedIndex

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.indexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.indexMap

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.resolve

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.index_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.index_restrict

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.index_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.index_pure

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.index_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.index_join

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.filter

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.filter_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.filter_index

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.filter_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.filter_eq

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.filter_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.filter_pure

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.index_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.index_map

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.filter_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.filter_map

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.inner_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.inner_index

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.select_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.select_join

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.resolve_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.resolve_filter

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.filter_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.filter_join
