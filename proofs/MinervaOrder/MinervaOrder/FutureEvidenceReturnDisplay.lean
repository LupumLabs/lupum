import MinervaOrder.FutureEvidenceReturnAdmission
import MinervaOrder.FutureEvidencePositiveFree

/-!
# Signed transport of displayed return witnesses

Witnesses survive at precisely those future endpoints where the larger profile
returns the same value. A current-only decision would discard delayed recovery.
-/

namespace MinervaOrder.FutureEvidence.ReturnDisplay

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}

abbrev tail (A : C ⥤ Type u) : (diagram A).Elements ⥤ Type u := (Functor.const _).obj PUnit

def negative (A : C ⥤ Type u) : NegativeTail (tail A) := NegativeTail.constant ((Functor.const C).obj PUnit)

def family (π : X ⟶ A) : (diagram A).Elements ⥤ Type u where
  obj z := { value : X.obj z.1 // z.2 = Behavior.pure (π.app z.1 value) }
  map {x y} f := ↾fun w => ⟨X.map f.val w.val,
    f.property.symm.trans (((congrArg
      (fun R : Behavior A x.1 => R.restrict f.val) w.property).trans
        (Behavior.restrict_pure (π.app x.1 w.val) f.val)).trans
          (congrArg Behavior.pure (π.naturality_apply f.val w.val).symm))⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro w
    exact Subtype.ext (X.map_id_apply x.1 w.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro w
    exact Subtype.ext (X.map_comp_apply f.val g.val w.val)

variable (π : X ⟶ A)

abbrev totalFamily : (totalFunctor (tail A)).Elements ⥤ Type u :=
  reindex (totalProjection (tail A)) (family π)

noncomputable abbrev positiveMotive := monad.free.obj (totalFamily π)

abbrev lowerFamily : (tailContext (tail A)).Elements ⥤ Type u :=
  reindex (smallerTail (tail A) (negative A)) (totalFamily π)

abbrev upperFamily : (tailContext (tail A)).Elements ⥤ Type u :=
  reindex (largerTail (tail A)) (totalFamily π)

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
noncomputable def transferProfile (x : (tailContext (tail A)).Elements)
    (w : (lowerFamily π).obj x) : Behavior (upperFamily π) x where
  app {y} f := ({X.map f.val w.val} : Finset (X.obj y.1)).subtype
    (fun a => y.2.1.upper = Behavior.pure (π.app y.1 a))
  transport := by
    intro y z f g b member
    have same : b.val = X.map f.val w.val := Finset.mem_singleton.mp (Finset.mem_subtype.mp member)
    apply Finset.mem_subtype.mpr
    apply Finset.mem_singleton.mpr
    change X.map g.val b.val = X.map (f.val ≫ g.val) w.val
    rw [same, X.map_comp_apply]

set_option backward.isDefEq.respectTransparency false in
theorem mem_transferProfile (x : (tailContext (tail A)).Elements)
    (w : (lowerFamily π).obj x) {y : (tailContext (tail A)).Elements}
    (f : x ⟶ y) (b : (upperFamily π).obj y) :
    b ∈ (transferProfile π x w).app f ↔ b.val = X.map f.val w.val := by
  classical
  exact Finset.mem_subtype.trans Finset.mem_singleton

noncomputable def witnessTransfer : lowerFamily π ⟶ diagram (upperFamily π) where
  app x := ↾fun w => transferProfile π x w
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro w
    apply Behavior.ext
    intro z g
    apply Finset.ext
    intro b
    change b ∈ (transferProfile π y ((lowerFamily π).map f w)).app g ↔
      b ∈ (transferProfile π x w).app (f ≫ g)
    rw [mem_transferProfile, mem_transferProfile]
    change b.val = X.map g.val (X.map f.val w.val) ↔ b.val = X.map (f.val ≫ g.val) w.val
    rw [X.map_comp_apply]

noncomputable def positiveTransport :
    PositiveTransport (tail A) (negative A) (positiveMotive π) :=
  ((Algebra.freeReindex (smallerTail (tail A) (negative A))).app (totalFamily π)).hom ≫
    (Algebra.homEquiv (lowerFamily π) (monad.free.obj (upperFamily π))).symm (witnessTransfer π) ≫
      ((Algebra.freeReindex (largerTail (tail A))).app (totalFamily π)).inv

theorem positiveTransport_precompose (x : (tailContext (tail A)).Elements)
    (v : (positiveMotive π).A.obj ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x)) :
    ((positiveTransport π).f.app x v).precompose (CategoryOfElements.map (largerTail (tail A))) =
      ((v.precompose (CategoryOfElements.map (smallerTail (tail A) (negative A)))).map
        (witnessTransfer π)).join := by
  change ((((Algebra.homEquiv (lowerFamily π) (monad.free.obj (upperFamily π))).symm
    (witnessTransfer π)).f.app x (v.precompose (CategoryOfElements.map
      (smallerTail (tail A) (negative A))))).extendContext (largerTail (tail A))).precompose _ = _
  rw [Algebra.homEquiv_symm_apply]
  exact Behavior.precompose_extendContext _ _

set_option backward.isDefEq.respectTransparency false in
theorem positiveTransport_mem (x : (tailContext (tail A)).Elements)
    (v : (positiveMotive π).A.obj ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x))
    (b : (upperFamily π).obj x) :
    b ∈ ((positiveTransport π).f.app x v).app
        (𝟙 ((CategoryOfElements.map (largerTail (tail A))).obj x)) ↔
      ∃ w ∈ v.app (𝟙 ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x)),
        (w : (lowerFamily π).obj x).val = b.val := by
  classical
  have step := congrArg (fun R : Behavior (upperFamily π) x => R.app (𝟙 x))
    (positiveTransport_precompose π x v)
  simp only [Behavior.precompose, CategoryTheory.Functor.map_id] at step
  rw [step]
  change b ∈ ((((v.precompose (CategoryOfElements.map (smallerTail (tail A) (negative A)))).map
    (witnessTransfer π))).join).app (𝟙 x) ↔ _
  rw [Behavior.mem_join]
  constructor
  · rintro ⟨R, member, hb⟩
    obtain ⟨w, hw, rfl⟩ := (Behavior.mem_map _ _ _ _).mp member
    refine ⟨w, ?_, ?_⟩
    · simpa only [Behavior.precompose, CategoryTheory.Functor.map_id] using hw
    · have same := (mem_transferProfile π x w (𝟙 x) b).mp hb
      exact (same.trans (X.map_id_apply x.1 w.val)).symm
  · rintro ⟨w, hw, same⟩
    refine ⟨(witnessTransfer π).app x w, ?_, ?_⟩
    · exact (Behavior.mem_map _ _ _ _).mpr ⟨w, by
        simpa only [Behavior.precompose, CategoryTheory.Functor.map_id] using hw, rfl⟩
    · exact (mem_transferProfile π x w (𝟙 x) b).mpr
        (same.symm.trans (X.map_id_apply x.1 w.val).symm)

set_option backward.isDefEq.respectTransparency false in
theorem positiveTransport_future {x y : (tailContext (tail A)).Elements} (f : x ⟶ y)
    (v : (positiveMotive π).A.obj ((CategoryOfElements.map (smallerTail (tail A) (negative A))).obj x))
    (b : (upperFamily π).obj y) :
    b ∈ ((positiveTransport π).f.app x v).app ((CategoryOfElements.map (largerTail (tail A))).map f) ↔
      ∃ w ∈ v.app ((CategoryOfElements.map (smallerTail (tail A) (negative A))).map f),
        (w : (lowerFamily π).obj y).val = b.val := by
  have natural := (positiveTransport π).f.naturality_apply f v
  change (positiveTransport π).f.app y
    (v.restrict ((CategoryOfElements.map (smallerTail (tail A) (negative A))).map f)) =
      ((positiveTransport π).f.app x v).restrict ((CategoryOfElements.map (largerTail (tail A))).map f)
    at natural
  have law := positiveTransport_mem π y
    (v.restrict ((CategoryOfElements.map (smallerTail (tail A) (negative A))).map f)) b
  rw [natural] at law
  simpa only [Behavior.restrict, Category.comp_id] using law

private theorem context_ext {Y : C ⥤ Type u} (θ : Y ⟶ totalFunctor (tail A)) {x : Y.Elements}
    {R S : Behavior (totalFamily π) ((CategoryOfElements.map θ).obj x)}
    (same : ∀ (y : Y.Elements) (f : x ⟶ y),
      R.app ((CategoryOfElements.map θ).map f) = S.app ((CategoryOfElements.map θ).map f)) : R = S := by
  have eq : R.precompose (CategoryOfElements.map θ) =
      S.precompose (CategoryOfElements.map θ) := Behavior.ext same
  have lifted := congrArg (fun v => v.extendContext θ) eq
  simpa only [Behavior.extendContext_precompose] using lifted

set_option backward.isDefEq.respectTransparency false in
theorem positiveTransport_identity_pure (x : (totalFunctor (tail A)).Elements)
    (a : (totalFamily π).obj x) :
    (positiveTransport π).f.app ((CategoryOfElements.map (diagonalTail (tail A))).obj x)
      (Behavior.pure a) = Behavior.pure a := by
  apply context_ext π (largerTail (tail A))
  intro y f
  apply Finset.ext
  intro b
  rw [positiveTransport_future, Behavior.pure_app_mem]
  constructor
  · rintro ⟨w, hw, same⟩
    have pure := (Behavior.pure_app_mem a _ w).mp hw
    apply Subtype.ext
    exact same.symm.trans (congrArg Subtype.val pure)
  · intro same
    refine ⟨(totalFamily π).map ((CategoryOfElements.map (smallerTail (tail A) (negative A))).map f) a,
      (Behavior.pure_app_mem a _ _).mpr rfl, ?_⟩
    exact (congrArg Subtype.val same).symm

private theorem algebraEqToHom_heq {X : C ⥤ Type u}
    {P Q : Algebra X.Elements} (same : P = Q) (x : X.Elements) (v : P.A.obj x) :
    (eqToHom same : P ⟶ Q).f.app x v ≍ v := by
  subst Q
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem positiveTransport_composition_apply (x : (chainTailContext (tail A)).Elements)
    (v : (positiveMotive π).A.obj ((CategoryOfElements.map
      (firstTail (tail A) (negative A) ≫ smallerTail (tail A) (negative A))).obj x)) :
    (positiveTransport π).f.app ((CategoryOfElements.map (lastTail (tail A))).obj x)
        ((positiveTransport π).f.app ((CategoryOfElements.map (firstTail (tail A) (negative A))).obj x) v) =
      (positiveTransport π).f.app ((CategoryOfElements.map (compositeTail (tail A))).obj x)
        ((eqToHom (congrArg (fun f => (Algebra.reindex f).obj (positiveMotive π))
          (chainTail_lower (tail A) (negative A)))).f.app x v) := by
  have cast_id : (eqToHom (congrArg (fun f => (Algebra.reindex f).obj (positiveMotive π))
      (chainTail_lower (tail A) (negative A)))).f.app x v = v :=
    eq_of_heq (algebraEqToHom_heq (congrArg (fun f => (Algebra.reindex f).obj (positiveMotive π))
      (chainTail_lower (tail A) (negative A))) x v)
  rw [cast_id]
  apply context_ext π (compositeTail (tail A) ≫ largerTail (tail A))
  intro y f
  apply Finset.ext
  intro b
  change b ∈ ((positiveTransport π).f.app ((CategoryOfElements.map (lastTail (tail A))).obj x) _).app
      ((CategoryOfElements.map (largerTail (tail A))).map ((CategoryOfElements.map (lastTail (tail A))).map f)) ↔
    b ∈ ((positiveTransport π).f.app ((CategoryOfElements.map (compositeTail (tail A))).obj x) v).app
      ((CategoryOfElements.map (largerTail (tail A))).map ((CategoryOfElements.map (compositeTail (tail A))).map f))
  rw [positiveTransport_future, positiveTransport_future]
  constructor
  · rintro ⟨middle, hm, hb⟩
    obtain ⟨w, hw, same⟩ := (positiveTransport_future π
      ((CategoryOfElements.map (firstTail (tail A) (negative A))).map f) v middle).mp hm
    exact ⟨w, hw, same.trans hb⟩
  · rintro ⟨w, hw, hb⟩
    have last : y.2.1.last = Behavior.pure (B := A) (π.app y.1 w.val) := by
      rw [hb]
      exact b.property
    have mid : y.2.1.middle = Behavior.pure (B := A) (π.app y.1 w.val) :=
      Behavior.Included.antisymm (last ▸ y.2.1.lastIncluded)
        (w.property ▸ y.2.1.firstIncluded)
    refine ⟨⟨w.val, mid⟩, ?_, hb⟩
    exact (positiveTransport_future π
      ((CategoryOfElements.map (firstTail (tail A) (negative A))).map f) v ⟨w.val, mid⟩).mpr
        ⟨w, hw, rfl⟩

set_option backward.isDefEq.respectTransparency false in
noncomputable def positiveFamily : PositiveFamily (negative A) (positiveMotive π) where
  transport := positiveTransport π
  identity := by
    apply Algebra.reindex_free_hom_ext _ (totalFamily π)
    intro x a
    have moved := Algebra.reindex_free_eqToHom_pure
      ((diagonalTail_smaller (tail A) (negative A)).trans (diagonalTail_larger (tail A)).symm)
      (totalFamily π) x a
    change (positiveTransport π).f.app ((CategoryOfElements.map (diagonalTail (tail A))).obj x)
      (Behavior.pure a) = _
    rw [positiveTransport_identity_pure]
    exact moved.symm
  composition := (PositiveTransport.composition_apply_iff _).mpr
    (positiveTransport_composition_apply π)

variable {Y : C ⥤ Type u} {ρ : Y ⟶ A}

def familyMap (h : Over.mk π ⟶ Over.mk ρ) : family π ⟶ family ρ where
  app x := ↾fun w => ⟨h.left.app x.1 w.val,
    w.property.trans (congrArg Behavior.pure
      (congrArg (fun f => f.app x.1 w.val) h.w).symm)⟩
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro w
    apply Subtype.ext
    change h.left.app y.1 (X.map f.val w.val) = Y.map f.val (h.left.app x.1 w.val)
    exact h.left.naturality_apply f.val w.val

def totalMap (h : Over.mk π ⟶ Over.mk ρ) : totalFamily π ⟶ totalFamily ρ :=
  Functor.whiskerLeft (CategoryOfElements.map (totalProjection (tail A))) (familyMap π h)

set_option backward.isDefEq.respectTransparency false in
noncomputable def positiveMap (h : Over.mk π ⟶ Over.mk ρ) :
    PositiveMap (positiveFamily π) (positiveFamily ρ) where
  map := monad.free.map (totalMap π h)
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    apply context_ext ρ (largerTail (tail A))
    intro y f
    apply Finset.ext
    intro b
    change b ∈ ((positiveTransport ρ).f.app x (v.map (totalMap π h))).app
        ((CategoryOfElements.map (largerTail (tail A))).map f) ↔
      b ∈ (((positiveTransport π).f.app x v).map (totalMap π h)).app
        ((CategoryOfElements.map (largerTail (tail A))).map f)
    rw [positiveTransport_future, Behavior.mem_map]
    constructor
    · rintro ⟨mapped, hm, same⟩
      obtain ⟨w, hw, rfl⟩ := (Behavior.mem_map _ _ _ _).mp hm
      change h.left.app y.1 w.val = b.val at same
      have upper : y.2.1.upper = Behavior.pure (π.app y.1 w.val) := by
        have comm : ρ.app y.1 (h.left.app y.1 w.val) = π.app y.1 w.val :=
          congrArg (fun k => k.app y.1 w.val) h.w
        exact b.property.trans (congrArg Behavior.pure
          ((congrArg (ρ.app y.1) same).symm.trans comm))
      refine ⟨⟨w.val, upper⟩, (positiveTransport_future π f v _).mpr ⟨w, hw, rfl⟩, ?_⟩
      exact Subtype.ext same
    · rintro ⟨upper, hu, rfl⟩
      obtain ⟨w, hw, same⟩ := (positiveTransport_future π f v upper).mp hu
      refine ⟨(totalMap π h).app _ w, (Behavior.mem_map _ _ _ _).mpr ⟨w, hw, rfl⟩, ?_⟩
      exact congrArg (h.left.app y.1) same

theorem positiveMap_pure (h : Over.mk π ⟶ Over.mk ρ)
    (x : (totalFunctor (tail A)).Elements) (w : (totalFamily π).obj x) :
    (positiveMap π h).map.f.app x (Behavior.pure w) =
      Behavior.pure ((totalMap π h).app x w) :=
  (congrArg (fun k => k.app x w) (unit_natural (totalMap π h))).symm

theorem positiveMap_id : positiveMap π (𝟙 (Over.mk π)) = PositiveMap.id (positiveFamily π) := by
  apply PositiveMap.ext
  change monad.free.map (𝟙 (totalFamily π)) = _
  exact monad.free.map_id _

theorem positiveMap_comp {Z : C ⥤ Type u} {τ : Z ⟶ A}
    (h : Over.mk π ⟶ Over.mk ρ) (k : Over.mk ρ ⟶ Over.mk τ) :
    positiveMap π (h ≫ k) = (positiveMap π h).comp (positiveMap ρ k) := by
  apply PositiveMap.ext
  change monad.free.map (totalMap π h ≫ totalMap ρ k) = _
  exact monad.free.map_comp _ _

end MinervaOrder.FutureEvidence.ReturnDisplay

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.tail

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.negative

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.family

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.totalFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.totalFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveMotive

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.lowerFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.lowerFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.upperFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.upperFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.transferProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.transferProfile

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.mem_transferProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.mem_transferProfile

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.witnessTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.witnessTransfer

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_precompose

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_mem

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_future

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_identity_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_identity_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_composition_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveTransport_composition_apply

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.familyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.familyMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.totalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.totalMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap_id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.positiveMap_comp
