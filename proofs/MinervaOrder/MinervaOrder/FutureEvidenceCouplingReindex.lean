import MinervaOrder.FutureEvidenceMotiveCoupling
import MinervaOrder.FutureEvidenceSelectionReindex
import MinervaOrder.FunctorToTypesComprehension
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Changing the algebra index of a resolved coupling

The canonical total-space map is full exactly when the motive is transparent
for the index map's fibre history. In that case its square is an algebra
pullback, and full sections transport through it.
-/

namespace MinervaOrder.FutureEvidence.ResolvedIndex

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {G' G : Algebra C}
  (κ : G' ⟶ G) (K : Algebra G.A.Elements)

set_option backward.isDefEq.respectTransparency false in
theorem index_extension {c : C}
    (R : Behavior (totalFunctor ((Algebra.reindex κ.f).obj K).A) c) :
    resolve G (R.map (extensionMap κ.f K.A)) = κ.f.app c (resolve G' R) := by
  change G.a.app c ((R.map (extensionMap κ.f K.A)).map (totalProjection K.A)) =
    κ.f.app c (G'.a.app c (R.map (totalProjection ((Algebra.reindex κ.f).obj K).A)))
  rw [Behavior.map_map, Algebra.hom_action, Behavior.map_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem action_extension {c : C}
    (R : Behavior (totalFunctor ((Algebra.reindex κ.f).obj K).A) c) :
    (coupling G K).a.app c (R.map (extensionMap κ.f K.A)) =
      ⟨κ.f.app c (resolve G' R), K.a.app _
        (selectProfile ⟨c, κ.f.app c (resolve G' R)⟩ (R.map (extensionMap κ.f K.A)))⟩ :=
  congrArg ((totalNatTrans K.a).app c)
    (filter_eq G _ _ (index_extension κ K R))

set_option backward.isDefEq.respectTransparency false in
noncomputable def reindexMap
    (transparent : Transparent K (fiberFunctor (Over.mk κ.f))) :
    coupling G' ((Algebra.reindex κ.f).obj K) ⟶ coupling G K where
  f := extensionMap κ.f K.A
  h := by
    ext c R
    change (coupling G K).a.app c (R.map (extensionMap κ.f K.A)) =
      (extensionMap κ.f K.A).app c ((coupling G' ((Algebra.reindex κ.f).obj K)).a.app c R)
    rw [action_extension κ K R]
    change (⟨κ.f.app c (resolve G' R), K.a.app _ _⟩ : (totalFunctor K.A).obj c) =
      ⟨κ.f.app c (resolve G' R), K.a.app _ ((selectProfile ⟨c, resolve G' R⟩ R).extendContext κ.f)⟩
    exact congrArg (fun p : K.A.obj ⟨c, κ.f.app c (resolve G' R)⟩ =>
      (⟨κ.f.app c (resolve G' R), p⟩ : (totalFunctor K.A).obj c))
      (selection_action_of_transparent κ.f K transparent ⟨c, resolve G' R⟩ R)

theorem reindexMap_projection (transparent : Transparent K (fiberFunctor (Over.mk κ.f))) :
    reindexMap κ K transparent ≫ projection G K =
      projection G' ((Algebra.reindex κ.f).obj K) ≫ κ := by
  apply Monad.Algebra.Hom.ext
  rfl

theorem reindex_isPullback (transparent : Transparent K (fiberFunctor (Over.mk κ.f))) :
    IsPullback (projection G' ((Algebra.reindex κ.f).obj K))
      (reindexMap κ K transparent) κ (projection G K) := by
  apply IsPullback.of_map monad.forget (reindexMap_projection κ K transparent).symm
  exact FunctorToTypesComprehension.comprehension_isPullback K.A κ.f

set_option backward.isDefEq.respectTransparency false in
theorem selection_action_of_full
    (m : coupling G' ((Algebra.reindex κ.f).obj K) ⟶ coupling G K)
    (carrier : m.f = extensionMap κ.f K.A) {c : C}
    (R : Behavior (totalFunctor ((Algebra.reindex κ.f).obj K).A) c)
    (b : G'.A.obj c) (resolved : resolve G' R = b) :
    K.a.app _ (selectProfile ⟨c, κ.f.app c b⟩ (R.map (extensionMap κ.f K.A))) =
      K.a.app _ ((selectProfile ⟨c, b⟩ R).extendContext κ.f) := by
  have source := congrArg ((extensionMap κ.f K.A).app c ∘
    (totalNatTrans ((Algebra.reindex κ.f).obj K).a).app c)
    (filter_eq G' R b resolved)
  have target := congrArg ((totalNatTrans K.a).app c)
    (filter_eq G (R.map (extensionMap κ.f K.A)) (κ.f.app c b)
      ((index_extension κ K R).trans (congrArg (κ.f.app c) resolved)))
  have full := Algebra.hom_action m c R
  rw [carrier] at full
  exact (Sigma.mk.inj (target.symm.trans (full.symm.trans source))).2.eq

set_option backward.isDefEq.respectTransparency false in
/-- A bottom payload at the larger index isolates the merging cut. -/
theorem mergeCut_fixed_of_full_of_le
    (m : coupling G' ((Algebra.reindex κ.f).obj K) ⟶ coupling G K)
    (carrier : m.f = extensionMap κ.f K.A) {c : C} (b : G'.A.obj c)
    (w : (totalFunctor ((Algebra.reindex κ.f).obj K).A).obj c)
    (p : K.A.obj ⟨c, κ.f.app c b⟩)
    (same : (extensionMap κ.f K.A).app c w = ⟨κ.f.app c b, p⟩)
    (below : AlgebraOrder.Le G' w.1 b) :
    mergeCut K (fiberFunctor (Over.mk κ.f)) (c := ⟨c, κ.f.app c b⟩)
      ⟨w.1, congrArg Sigma.fst same⟩ ⟨b, rfl⟩ p = p := by
  let v : (totalFunctor ((Algebra.reindex κ.f).obj K).A).obj c :=
    ⟨b, Algebra.bottom K ⟨c, κ.f.app c b⟩⟩
  let R := (Behavior.pure w).union (Behavior.pure v)
  have resolved : resolve G' R = b := by
    change G'.a.app c (((Behavior.pure w).union (Behavior.pure v)).map
      (totalProjection ((Algebra.reindex κ.f).obj K).A)) = b
    rw [Behavior.map_union, Behavior.map_pure, Behavior.map_pure]
    exact below
  have law := selection_action_of_full κ K m carrier R b resolved
  dsimp only [R] at law
  erw [select_mapped_union κ.f (B := K.A) ⟨c, b⟩ (Behavior.pure w) (Behavior.pure v),
    extend_select_union κ.f (B := K.A) ⟨c, b⟩ (Behavior.pure w) (Behavior.pure v),
    select_mapped_pure κ.f ⟨c, b⟩ w p same,
    select_mapped_pure κ.f ⟨c, b⟩ v (Algebra.bottom K _) rfl,
    extend_select_pure κ.f ⟨c, b⟩ w p same,
    extend_select_pure κ.f ⟨c, b⟩ v (Algebra.bottom K _) rfl,
    Merge.self, Behavior.mask_top, AlgebraOrder.action_union, AlgebraOrder.action_union,
    Algebra.action_pure, Algebra.action_pure] at law
  change AlgebraOrder.join K p (Algebra.bottom K _) =
    AlgebraOrder.join K (mergeCut K _ _ _ p) (Algebra.bottom K _) at law
  simpa only [AlgebraOrder.join_bottom] using law.symm

set_option backward.isDefEq.respectTransparency false in
theorem mergeCut_fixed_of_full
    (m : coupling G' ((Algebra.reindex κ.f).obj K) ⟶ coupling G K)
    (carrier : m.f = extensionMap κ.f K.A)
    (y : G.A.Elements) (h h' : (fiberFunctor (Over.mk κ.f)).obj y)
    (below : AlgebraOrder.Le G' h.1 h'.1) (p : K.A.obj y) :
    mergeCut K (fiberFunctor (Over.mk κ.f)) h h' p = p := by
  rcases y with ⟨c, e⟩
  rcases h with ⟨a, ha⟩
  rcases h' with ⟨b, hb⟩
  change G'.A.obj c at a b
  change κ.f.app c a = e at ha
  change κ.f.app c b = e at hb
  change K.A.obj ⟨c, e⟩ at p
  change AlgebraOrder.Le G' a b at below
  cases hb
  let q : K.A.obj ⟨c, κ.f.app c a⟩ := ha.symm ▸ p
  let w : (totalFunctor ((Algebra.reindex κ.f).obj K).A).obj c := ⟨a, q⟩
  have same : (extensionMap κ.f K.A).app c w = ⟨κ.f.app c b, p⟩ := by
    apply Sigma.ext ha
    change q ≍ p
    exact eqRec_heq (φ := fun e => K.A.obj ⟨c, e⟩) ha.symm p
  exact mergeCut_fixed_of_full_of_le κ K m carrier b w p same below

set_option backward.isDefEq.respectTransparency false in
theorem transparent_of_full
    (m : coupling G' ((Algebra.reindex κ.f).obj K) ⟶ coupling G K)
    (carrier : m.f = extensionMap κ.f K.A) :
    Transparent K (fiberFunctor (Over.mk κ.f)) := by
  intro y h h' p
  let j : (fiberFunctor (Over.mk κ.f)).obj y :=
    ⟨AlgebraOrder.join G' h.1 h'.1, by
      change κ.f.app y.1 (AlgebraOrder.join G' h.1 h'.1) = y.2
      rw [AlgebraOrder.hom_join κ y.1]
      exact (congrArg₂ (AlgebraOrder.join G) h.property h'.property).trans
        (AlgebraOrder.join_self G y.2)⟩
  have left : AlgebraOrder.Le G' h.1 j.1 := AlgebraOrder.le_join_left G' _ _
  have right : AlgebraOrder.Le G' h'.1 j.1 := by
    dsimp only [j]
    rw [AlgebraOrder.join_comm]
    exact AlgebraOrder.le_join_left G' _ _
  have leftFixed := mergeCut_fixed_of_full κ K m carrier y h j left p
  have rightFixed := mergeCut_fixed_of_full κ K m carrier y h' j right p
  have intersect : cut K ((merge _ h j).inter (merge _ h' j)) p = p := by
    rw [← Cut.comp]
    exact (congrArg (cut K (merge _ h j)) rightFixed).trans leftFixed
  apply Cut.fixed_of_le K (S := (merge _ h j).inter (merge _ h' j)) (T := merge _ h h') _ intersect
  intro z f equal
  exact equal.1.trans equal.2.symm

/-- The canonical carrier map admits a full algebra map exactly for transparent fibres. -/
theorem reindex_full_iff :
    (∃ m : coupling G' ((Algebra.reindex κ.f).obj K) ⟶ coupling G K,
      m.f = extensionMap κ.f K.A) ↔ Transparent K (fiberFunctor (Over.mk κ.f)) :=
  ⟨fun ⟨m, carrier⟩ => transparent_of_full κ K m carrier,
    fun transparent => ⟨reindexMap κ K transparent, rfl⟩⟩

section ChosenPullback

variable [HasPullback κ (projection G K)]

noncomputable def reindexIso (transparent : Transparent K (fiberFunctor (Over.mk κ.f))) :
    coupling G' ((Algebra.reindex κ.f).obj K) ≅ pullback κ (projection G K) :=
  (reindex_isPullback κ K transparent).isoPullback

theorem reindexIso_fst (transparent : Transparent K (fiberFunctor (Over.mk κ.f))) :
    (reindexIso κ K transparent).hom ≫ pullback.fst κ (projection G K) =
      projection G' ((Algebra.reindex κ.f).obj K) :=
  (reindex_isPullback κ K transparent).isoPullback_hom_fst

theorem reindexIso_snd (transparent : Transparent K (fiberFunctor (Over.mk κ.f))) :
    (reindexIso κ K transparent).hom ≫ pullback.snd κ (projection G K) =
      reindexMap κ K transparent :=
  (reindex_isPullback κ K transparent).isoPullback_hom_snd

end ChosenPullback

set_option backward.isDefEq.respectTransparency false in
/-- One free family of markers detects every noninjective component. -/
theorem uniform_reindex_full_iff :
    (∀ K : Algebra G.A.Elements,
      ∃ m : coupling G' ((Algebra.reindex κ.f).obj K) ⟶ coupling G K,
        m.f = extensionMap κ.f K.A) ↔ ∀ c, Function.Injective (κ.f.app c) := by
  constructor
  · intro all c a b same
    let markers : G.A.Elements ⥤ Type u := (Functor.const _).obj PUnit
    have transparent := (reindex_full_iff κ (monad.free.obj markers)).mp (all _)
    by_contra different
    have empty := (free_transparent_iff markers (fiberFunctor (Over.mk κ.f))).mp transparent
      ⟨c, κ.f.app c a⟩ ⟨a, rfl⟩ ⟨b, same.symm⟩
      (fun equal => different (congrArg Subtype.val equal))
    exact empty.elim PUnit.unit
  · intro injective K
    exact (reindex_full_iff κ K).mpr (transparent_fibres_of_injective κ.f K injective)

theorem reindexMap_identity (K : Algebra G.A.Elements)
    (transparent : Transparent K (fiberFunctor (Over.mk (𝟙 G.A)))) :
    reindexMap (𝟙 G) K transparent = couplingMap G ((Algebra.reindexIdentity).hom.app K) := by
  apply Monad.Algebra.Hom.ext
  rfl

theorem reindexMap_natural {L : Algebra G.A.Elements} (m : K ⟶ L)
    (hK : Transparent K (fiberFunctor (Over.mk κ.f)))
    (hL : Transparent L (fiberFunctor (Over.mk κ.f))) :
    couplingMap G' ((Algebra.reindex κ.f).map m) ≫ reindexMap κ L hL =
      reindexMap κ K hK ≫ couplingMap G m := by
  apply Monad.Algebra.Hom.ext
  rfl

noncomputable def reindexSection
    (transparent : Transparent K (fiberFunctor (Over.mk κ.f)))
    (s : Algebra.FullSection (projection G K)) :
    Algebra.FullSection (projection G' ((Algebra.reindex κ.f).obj K)) := by
  let square := reindex_isPullback κ K transparent
  have comm : 𝟙 G' ≫ κ = (κ ≫ s.val) ≫ projection G K := by
    rw [Category.id_comp, Category.assoc, s.property, Category.comp_id]
  exact ⟨square.lift (𝟙 G') (κ ≫ s.val) comm, square.lift_fst _ _ comm⟩

theorem reindexSection_map
    (transparent : Transparent K (fiberFunctor (Over.mk κ.f)))
    (s : Algebra.FullSection (projection G K)) :
    (reindexSection κ K transparent s).val ≫ reindexMap κ K transparent = κ ≫ s.val :=
  (reindex_isPullback κ K transparent).lift_snd _ _ _

/-- Transport retains the source index while its payload follows the target section. -/
theorem reindexSection_apply
    (transparent : Transparent K (fiberFunctor (Over.mk κ.f)))
    (s : Algebra.FullSection (projection G K)) (c : C) (a : G'.A.obj c) :
    (extensionMap κ.f K.A).app c ((reindexSection κ K transparent s).val.f.app c a) =
      s.val.f.app c (κ.f.app c a) :=
  congrArg (fun m : G' ⟶ coupling G K => m.f.app c a) (reindexSection_map κ K transparent s)

theorem reindexSection_unique
    (transparent : Transparent K (fiberFunctor (Over.mk κ.f)))
    (s : Algebra.FullSection (projection G K))
    (t : Algebra.FullSection (projection G' ((Algebra.reindex κ.f).obj K)))
    (over : t.val ≫ reindexMap κ K transparent = κ ≫ s.val) :
    t = reindexSection κ K transparent s := by
  apply Subtype.ext
  apply (reindex_isPullback κ K transparent).hom_ext
  · exact t.property.trans (reindexSection κ K transparent s).property.symm
  · exact over.trans (reindexSection_map κ K transparent s).symm

set_option backward.isDefEq.respectTransparency false in
theorem reindexSection_identity (K : Algebra G.A.Elements)
    (transparent : Transparent K (fiberFunctor (Over.mk (𝟙 G.A))))
    (s : Algebra.FullSection (projection G K)) :
    (reindexSection (𝟙 G) K transparent s).val ≫
      couplingMap G ((Algebra.reindexIdentity).hom.app K) = s.val := by
  erw [← reindexMap_identity K transparent, reindexSection_map, Category.id_comp]

variable {G'' : Algebra C} (ρ : G'' ⟶ G')

theorem transparent_comp
    (hκ : Transparent K (fiberFunctor (Over.mk κ.f)))
    (hρ : Transparent ((Algebra.reindex κ.f).obj K) (fiberFunctor (Over.mk ρ.f))) :
    Transparent K (fiberFunctor (Over.mk (ρ ≫ κ).f)) :=
  transparent_of_full (ρ ≫ κ) K
    (couplingMap G'' ((Algebra.reindexComposition ρ.f κ.f).hom.app K) ≫
      reindexMap ρ ((Algebra.reindex κ.f).obj K) hρ ≫ reindexMap κ K hκ) rfl

theorem reindexMap_comp
    (hκ : Transparent K (fiberFunctor (Over.mk κ.f)))
    (hρ : Transparent ((Algebra.reindex κ.f).obj K) (fiberFunctor (Over.mk ρ.f))) :
    reindexMap (ρ ≫ κ) K (transparent_comp κ K ρ hκ hρ) =
      couplingMap G'' ((Algebra.reindexComposition ρ.f κ.f).hom.app K) ≫
        reindexMap ρ ((Algebra.reindex κ.f).obj K) hρ ≫ reindexMap κ K hκ := by
  apply Monad.Algebra.Hom.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem reindexSection_comp
    (hκ : Transparent K (fiberFunctor (Over.mk κ.f)))
    (hρ : Transparent ((Algebra.reindex κ.f).obj K) (fiberFunctor (Over.mk ρ.f)))
    (s : Algebra.FullSection (projection G K)) :
    (reindexSection (ρ ≫ κ) K (transparent_comp κ K ρ hκ hρ) s).val ≫
        couplingMap G'' ((Algebra.reindexComposition ρ.f κ.f).hom.app K) =
      (reindexSection ρ ((Algebra.reindex κ.f).obj K) hρ (reindexSection κ K hκ s)).val := by
  let t := reindexSection (ρ ≫ κ) K (transparent_comp κ K ρ hκ hρ) s
  let u := reindexSection ρ ((Algebra.reindex κ.f).obj K) hρ (reindexSection κ K hκ s)
  apply Monad.Algebra.Hom.ext
  ext c a
  change (couplingMap G'' ((Algebra.reindexComposition ρ.f κ.f).hom.app K)).f.app c
    (t.val.f.app c a) = u.val.f.app c a
  have ti := t.projection_apply c a
  have ui := u.projection_apply c a
  have first := reindexSection_apply (ρ ≫ κ) K (transparent_comp κ K ρ hκ hρ) s c a
  have second := (congrArg ((extensionMap κ.f K.A).app c)
    (reindexSection_apply ρ ((Algebra.reindex κ.f).obj K) hρ
      (reindexSection κ K hκ s) c a)).trans (reindexSection_apply κ K hκ s c (ρ.f.app c a))
  have same : (extensionMap (ρ ≫ κ).f K.A).app c (t.val.f.app c a) =
      (extensionMap κ.f K.A).app c ((extensionMap ρ.f ((Algebra.reindex κ.f).obj K).A).app c
        (u.val.f.app c a)) := first.trans second.symm
  generalize t.val.f.app c a = v at ti same ⊢
  generalize u.val.f.app c a = w at ui same ⊢
  rcases v with ⟨b, p⟩
  rcases w with ⟨b', q⟩
  change b = a at ti
  change b' = a at ui
  subst b
  subst b'
  exact Sigma.ext rfl (Sigma.mk.inj same).2

end MinervaOrder.FutureEvidence.ResolvedIndex

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.index_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.index_extension

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.action_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.action_extension

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_projection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindex_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindex_isPullback

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.selection_action_of_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.selection_action_of_full

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.mergeCut_fixed_of_full_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.mergeCut_fixed_of_full_of_le

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.mergeCut_fixed_of_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.mergeCut_fixed_of_full

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.transparent_of_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.transparent_of_full

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindex_full_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindex_full_iff

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexIso

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexIso_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexIso_fst

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexIso_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexIso_snd

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.uniform_reindex_full_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.uniform_reindex_full_iff

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_identity

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_natural

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_map

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_apply

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.transparent_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.transparent_comp

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexMap_comp

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_unique

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_identity

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.reindexSection_comp
