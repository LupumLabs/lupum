import MinervaOrder.FutureEvidenceTope
import MinervaOrder.FunctorToTypesFuturePullback
import Mathlib.CategoryTheory.Subfunctor.Subobject
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
Contextual topes are predicates on the category of elements, equivalently
subobjects of the context. Pure substitution is inverse image, between
existential and future-sensitive universal quantification. These operations do
not construct an aggregate or lift arbitrary effectful substitutions.
-/

namespace Minerva.Affect.Geometry.Contextual

open CategoryTheory CategoryTheory.Limits MinervaOrder.FutureEvidence

universe u
variable {C : Type u} [Category.{u} C]
variable {Γ Δ Ξ H K : C ⥤ Type u}

abbrev Phase (Γ : C ⥤ Type u) := Tope Γ.Elements

def toSubfunctor (P : Phase Γ) : Subfunctor Γ where
  obj c := {x | P.holds ⟨c, x⟩}
  map f _ member := P.up (CategoryOfElements.homMk _ _ f rfl) member

def ofSubfunctor (S : Subfunctor Γ) : Phase Γ where
  holds c := c.2 ∈ S.obj c.1
  up {c d} f member := by
    have moved := S.map f.val member
    change Γ.map f.val c.2 ∈ S.obj d.1 at moved
    simpa only [f.property] using moved

def subfunctorEquiv (Γ : C ⥤ Type u) : Phase Γ ≃ Subfunctor Γ where
  toFun := toSubfunctor
  invFun := ofSubfunctor
  left_inv _ := Tope.ext fun _ => Iff.rfl
  right_inv _ := Subfunctor.ext (by rfl)

theorem toSubfunctor_le_iff (P Q : Phase Γ) :
    toSubfunctor P ≤ toSubfunctor Q ↔ P.Le Q := by
  constructor
  · intro h ⟨c, x⟩ member
    exact h c member
  · intro h c x member
    exact h ⟨c, x⟩ member

noncomputable def subobjectEquiv (Γ : C ⥤ Type u) : Phase Γ ≃ Subobject Γ :=
  (subfunctorEquiv Γ).trans (Subfunctor.orderIsoSubobject Γ).toEquiv

theorem subobject_le_iff (P Q : Phase Γ) :
    subobjectEquiv Γ P ≤ subobjectEquiv Γ Q ↔ P.Le Q :=
  (Subfunctor.orderIsoSubobject Γ).map_rel_iff.trans (toSubfunctor_le_iff P Q)

def reindex (σ : Δ ⟶ Γ) (P : Phase Γ) : Phase Δ where
  holds c := P.holds ((CategoryOfElements.map σ).obj c)
  up f member := P.up ((CategoryOfElements.map σ).map f) member

theorem reindex_id (P : Phase Γ) : reindex (𝟙 Γ) P = P :=
  Tope.ext fun _ => Iff.rfl

theorem reindex_comp (σ : Δ ⟶ Γ) (τ : Ξ ⟶ Δ) (P : Phase Γ) :
    reindex (τ ≫ σ) P = reindex τ (reindex σ P) :=
  Tope.ext fun _ => Iff.rfl

theorem reindex_top (σ : Δ ⟶ Γ) : reindex σ (Tope.top Γ.Elements) = Tope.top Δ.Elements :=
  Tope.ext fun _ => Iff.rfl

theorem reindex_bot (σ : Δ ⟶ Γ) : reindex σ (Tope.bot Γ.Elements) = Tope.bot Δ.Elements :=
  Tope.ext fun _ => Iff.rfl

theorem reindex_inter (σ : Δ ⟶ Γ) (P Q : Phase Γ) :
    reindex σ (P.inter Q) = (reindex σ P).inter (reindex σ Q) :=
  Tope.ext fun _ => Iff.rfl

theorem reindex_union (σ : Δ ⟶ Γ) (P Q : Phase Γ) :
    reindex σ (P.union Q) = (reindex σ P).union (reindex σ Q) :=
  Tope.ext fun _ => Iff.rfl

theorem toSubfunctor_reindex (σ : Δ ⟶ Γ) (P : Phase Γ) :
    toSubfunctor (reindex σ P) = (toSubfunctor P).preimage σ :=
  Subfunctor.ext (by rfl)

theorem reindex_isPullback (σ : Δ ⟶ Γ) (P : Phase Γ) :
    IsPullback ((toSubfunctor P).fromPreimage σ) ((toSubfunctor P).preimage σ).ι
      (toSubfunctor P).ι σ := by
  apply MinervaOrder.FunctorToTypesFuturePullback.of_pointwise
    (q := (toSubfunctor P).fromPreimage σ) (τ := ((toSubfunctor P).preimage σ).ι)
    (θ := (toSubfunctor P).ι) (p := σ) rfl
  intro c
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · intro x y same
    exact Subtype.ext same.2
  · rintro ⟨x, hx⟩ y same
    change x = σ.app c y at same
    subst x
    exact ⟨⟨y, hx⟩, rfl, rfl⟩

theorem subobject_reindex (σ : Δ ⟶ Γ) (P : Phase Γ) :
    subobjectEquiv Δ (reindex σ P) = (Subobject.pullback σ).obj (subobjectEquiv Γ P) := by
  change Subobject.mk (toSubfunctor (reindex σ P)).ι =
    (Subobject.pullback σ).obj (Subobject.mk (toSubfunctor P).ι)
  rw [toSubfunctor_reindex]
  exact (Subobject.pullback_obj_mk (reindex_isPullback σ P)).symm

def existsAlong (σ : Δ ⟶ Γ) (P : Phase Δ) : Phase Γ :=
  ofSubfunctor ((toSubfunctor P).image σ)

theorem existsAlong_holds (σ : Δ ⟶ Γ) (P : Phase Δ) (c : C) (y : Γ.obj c) :
    (existsAlong σ P).holds ⟨c, y⟩ ↔
      ∃ x : Δ.obj c, P.holds ⟨c, x⟩ ∧ σ.app c x = y := Iff.rfl

/-- Existential image and pure substitution form an adjunction of predicate orders. -/
theorem existsAlong_le_iff (σ : Δ ⟶ Γ) (P : Phase Δ) (Q : Phase Γ) :
    (existsAlong σ P).Le Q ↔ P.Le (reindex σ Q) := by
  rw [← toSubfunctor_le_iff, ← toSubfunctor_le_iff, toSubfunctor_reindex]
  exact Subfunctor.image_le_iff _ _ _

theorem existsAlong_id (P : Phase Γ) : existsAlong (𝟙 Γ) P = P := by
  apply Tope.ext
  rintro ⟨c, x⟩
  change (∃ y, P.holds ⟨c, y⟩ ∧ y = x) ↔ P.holds ⟨c, x⟩
  simp

theorem existsAlong_comp (σ : Δ ⟶ Γ) (τ : Ξ ⟶ Δ) (P : Phase Ξ) :
    existsAlong (τ ≫ σ) P = existsAlong σ (existsAlong τ P) := by
  apply (subfunctorEquiv Γ).injective
  exact Subfunctor.image_comp _ _ _

theorem frobenius (σ : Δ ⟶ Γ) (P : Phase Δ) (Q : Phase Γ) :
    existsAlong σ (P.inter (reindex σ Q)) = (existsAlong σ P).inter Q := by
  apply Tope.ext
  rintro ⟨c, y⟩
  change (∃ x, (P.holds ⟨c, x⟩ ∧ Q.holds ⟨c, σ.app c x⟩) ∧ σ.app c x = y) ↔
    (∃ x, P.holds ⟨c, x⟩ ∧ σ.app c x = y) ∧ Q.holds ⟨c, y⟩
  constructor
  · rintro ⟨x, ⟨hp, hq⟩, rfl⟩
    exact ⟨⟨x, hp, rfl⟩, hq⟩
  · rintro ⟨⟨x, hp, rfl⟩, hq⟩
    exact ⟨x, ⟨hp, hq⟩, rfl⟩

/-- Base change uses the actual pullback square, with no injectivity premise. -/
theorem beckChevalley {Ω : C ⥤ Type u} {t : Ω ⟶ Δ} {l : Ω ⟶ Ξ}
    {r : Δ ⟶ Γ} {b : Ξ ⟶ Γ} (square : IsPullback t l r b) (P : Phase Δ) :
    existsAlong l (reindex t P) = reindex b (existsAlong r P) := by
  apply Tope.ext
  rintro ⟨c, x⟩
  change (∃ y, P.holds ⟨c, t.app c y⟩ ∧ l.app c y = x) ↔
    ∃ z, P.holds ⟨c, z⟩ ∧ r.app c z = b.app c x
  constructor
  · rintro ⟨y, member, rfl⟩
    exact ⟨t.app c y, member, congrArg (fun f => f.app c y) square.w⟩
  · rintro ⟨z, member, same⟩
    have pointwise := ((evaluation C (Type u)).obj c).map_isPullback square
    obtain ⟨y, ht, hl⟩ := Types.exists_of_isPullback pointwise z x same
    exact ⟨y, ht.symm ▸ member, hl⟩

/-- Universal quantification checks fibres at every future, including newly appearing values. -/
def forallAlong (σ : Δ ⟶ Γ) (P : Phase Δ) : Phase Γ where
  holds c := ∀ (d : C) (f : c.1 ⟶ d) (x : Δ.obj d),
    σ.app d x = Γ.map f c.2 → P.holds ⟨d, x⟩
  up {c d} f member e g x same := by
    apply member e (f.val ≫ g) x
    rw [Γ.map_comp_apply, f.property]
    exact same

theorem reindex_le_forallAlong_iff (σ : Δ ⟶ Γ) (P : Phase Δ) (Q : Phase Γ) :
    (reindex σ Q).Le P ↔ Q.Le (forallAlong σ P) := by
  constructor
  · intro below c member d f x same
    apply below ⟨d, x⟩
    have moved := Q.up (CategoryOfElements.homMk c ⟨d, Γ.map f c.2⟩ f rfl) member
    change Q.holds ⟨d, σ.app d x⟩
    rw [same]
    exact moved
  · intro below c member
    exact below ((CategoryOfElements.map σ).obj c) member c.1 (𝟙 c.1) c.2
      (Γ.map_id_apply _ _).symm

theorem forallAlong_id (P : Phase Γ) : forallAlong (𝟙 Γ) P = P := by
  apply Tope.ext
  intro c
  constructor
  · intro all
    exact all c.1 (𝟙 c.1) c.2 (Γ.map_id_apply _ _).symm
  · intro member d f x same
    have moved := P.up (CategoryOfElements.homMk c ⟨d, Γ.map f c.2⟩ f rfl) member
    change x = Γ.map f c.2 at same
    rwa [← same] at moved

theorem forallAlong_comp (σ : Δ ⟶ Γ) (τ : Ξ ⟶ Δ) (P : Phase Ξ) :
    forallAlong (τ ≫ σ) P = forallAlong σ (forallAlong τ P) := by
  apply Tope.ext
  intro c
  constructor
  · intro all d f x same e g y equal
    apply all e (f ≫ g) y
    change σ.app e (τ.app e y) = Γ.map (f ≫ g) c.2
    rw [equal, σ.naturality_apply, same, Γ.map_comp_apply]
  · intro all d f y same
    exact all d f (τ.app d y) same d (𝟙 d) y (Δ.map_id_apply _ _).symm

theorem forall_beckChevalley {Ω : C ⥤ Type u} {t : Ω ⟶ Δ} {l : Ω ⟶ Ξ}
    {r : Δ ⟶ Γ} {b : Ξ ⟶ Γ} (square : IsPullback t l r b) (P : Phase Δ) :
    forallAlong l (reindex t P) = reindex b (forallAlong r P) := by
  apply Tope.ext
  rintro ⟨c, x⟩
  constructor
  · intro all d f z same
    have pointwise : IsPullback (t.app d) (l.app d) (r.app d) (b.app d) :=
      ((evaluation C (Type u)).obj d).map_isPullback square
    obtain ⟨y, ht, hl⟩ := Types.exists_of_isPullback pointwise z (Ξ.map f x)
      (same.trans (b.naturality_apply f x).symm)
    have member := all d f y hl
    change P.holds ⟨d, t.app d y⟩ at member
    rwa [ht] at member
  · intro all d f y same
    apply all d f (t.app d y)
    have comm := congrArg (fun k => k.app d y) square.w
    change r.app d (t.app d y) = b.app d (l.app d y) at comm
    rw [comm, same, b.naturality_apply]
    rfl

/-- Contextual equality may become true at a future world. -/
def equality (l r : Γ ⟶ H) : Phase Γ where
  holds c := l.app c.1 c.2 = r.app c.1 c.2
  up {c d} f same := by
    have left := l.naturality_apply f.val c.2
    have right := r.naturality_apply f.val c.2
    rw [f.property] at left right
    exact left.trans ((congrArg (H.map f.val) same).trans right.symm)

theorem equality_reindex (σ : Δ ⟶ Γ) (l r : Γ ⟶ H) :
    reindex σ (equality l r) = equality (σ ≫ l) (σ ≫ r) :=
  Tope.ext fun _ => Iff.rfl

theorem equality_postcompose_le (l r : Γ ⟶ H) (k : H ⟶ K) :
    (equality l r).Le (equality (l ≫ k) (r ≫ k)) :=
  fun c same => congrArg (k.app c.1) same

theorem equality_postcompose_of_injective (l r : Γ ⟶ H) (k : H ⟶ K)
    (injective : ∀ c, Function.Injective (k.app c)) :
    equality (l ≫ k) (r ≫ k) = equality l r :=
  Tope.ext fun c => ⟨fun same => injective c.1 same, fun same => congrArg (k.app c.1) same⟩

theorem equality_cosieve (l r : Γ ⟶ H) (c : Γ.Elements) :
    (equality l r).cosieve c =
      merge (CategoryOfElements.π Γ ⋙ H) (l.app c.1 c.2) (r.app c.1 c.2) := by
  ext d f
  change (l.app d.1 d.2 = r.app d.1 d.2) ↔
    H.map f.val (l.app c.1 c.2) = H.map f.val (r.app c.1 c.2)
  rw [← l.naturality_apply, ← r.naturality_apply, f.property]

theorem equality_cut (l r : Γ ⟶ H) (X : Algebra Γ.Elements) (c : Γ.Elements)
    (x : X.A.obj c) :
    ((equality l r).cutHom X).f.app c x =
      mergeCut X (CategoryOfElements.π Γ ⋙ H) (l.app c.1 c.2) (r.app c.1 c.2) x := by
  change cut X ((equality l r).cosieve c) x = _
  rw [equality_cosieve]
  rfl

noncomputable def kernelEquality (q : H ⟶ Γ) : Phase (pullback q q) :=
  equality (pullback.fst q q) (pullback.snd q q)

theorem kernelEquality_reindex (q : H ⟶ Γ) (σ : Δ ⟶ pullback q q) :
    reindex σ (kernelEquality q) = equality (σ ≫ pullback.fst q q) (σ ≫ pullback.snd q q) :=
  equality_reindex _ _ _

/-- Pure context substitution preserves the entire phase cut on every algebra. -/
theorem reindex_cut (σ : Δ ⟶ Γ) (P : Phase Γ) (X : Algebra Γ.Elements)
    (c : Δ.Elements) (x : X.A.obj ((CategoryOfElements.map σ).obj c)) :
    ((reindex σ P).cutHom ((Algebra.reindex σ).obj X)).f.app c x =
      (P.cutHom X).f.app ((CategoryOfElements.map σ).obj c) x := by
  change X.a.app _ (((Behavior.pure (B := CategoryOfElements.map σ ⋙ X.A) x).mask
    ((reindex σ P).cosieve c)).extendContext σ) = X.a.app _ _
  have masked : ((Behavior.pure (B := X.A) x).mask
      (P.cosieve ((CategoryOfElements.map σ).obj c))).precompose (CategoryOfElements.map σ) =
      (Behavior.pure (B := CategoryOfElements.map σ ⋙ X.A) x).mask
        ((reindex σ P).cosieve c) := rfl
  rw [← masked, Behavior.extendContext_precompose]

end Minerva.Affect.Geometry.Contextual

/-- info: 'Minerva.Affect.Geometry.Contextual.Phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Phase

/-- info: 'Minerva.Affect.Geometry.Contextual.toSubfunctor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.toSubfunctor

/-- info: 'Minerva.Affect.Geometry.Contextual.ofSubfunctor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.ofSubfunctor

/-- info: 'Minerva.Affect.Geometry.Contextual.subfunctorEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.subfunctorEquiv

/-- info: 'Minerva.Affect.Geometry.Contextual.toSubfunctor_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.toSubfunctor_le_iff

/-- info: 'Minerva.Affect.Geometry.Contextual.subobjectEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.subobjectEquiv

/-- info: 'Minerva.Affect.Geometry.Contextual.subobject_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.subobject_le_iff

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_id

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_comp

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_top

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_bot

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_inter

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_union

/-- info: 'Minerva.Affect.Geometry.Contextual.toSubfunctor_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.toSubfunctor_reindex

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_isPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_isPullback

/-- info: 'Minerva.Affect.Geometry.Contextual.subobject_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.subobject_reindex

/-- info: 'Minerva.Affect.Geometry.Contextual.existsAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.existsAlong

/-- info: 'Minerva.Affect.Geometry.Contextual.existsAlong_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.existsAlong_holds

/-- info: 'Minerva.Affect.Geometry.Contextual.existsAlong_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.existsAlong_le_iff

/-- info: 'Minerva.Affect.Geometry.Contextual.existsAlong_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.existsAlong_id

/-- info: 'Minerva.Affect.Geometry.Contextual.existsAlong_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.existsAlong_comp

/-- info: 'Minerva.Affect.Geometry.Contextual.frobenius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.frobenius

/-- info: 'Minerva.Affect.Geometry.Contextual.beckChevalley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.beckChevalley

/-- info: 'Minerva.Affect.Geometry.Contextual.forallAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.forallAlong

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_le_forallAlong_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_le_forallAlong_iff

/-- info: 'Minerva.Affect.Geometry.Contextual.forallAlong_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.forallAlong_id

/-- info: 'Minerva.Affect.Geometry.Contextual.forallAlong_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.forallAlong_comp

/-- info: 'Minerva.Affect.Geometry.Contextual.forall_beckChevalley' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.forall_beckChevalley

/-- info: 'Minerva.Affect.Geometry.Contextual.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.equality

/-- info: 'Minerva.Affect.Geometry.Contextual.equality_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.equality_reindex

/-- info: 'Minerva.Affect.Geometry.Contextual.equality_cosieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.equality_cosieve

/-- info: 'Minerva.Affect.Geometry.Contextual.equality_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.equality_cut

/-- info: 'Minerva.Affect.Geometry.Contextual.kernelEquality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.kernelEquality

/-- info: 'Minerva.Affect.Geometry.Contextual.kernelEquality_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.kernelEquality_reindex

/-- info: 'Minerva.Affect.Geometry.Contextual.reindex_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.reindex_cut

/-- info: 'Minerva.Affect.Geometry.Contextual.equality_postcompose_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.equality_postcompose_le

/-- info: 'Minerva.Affect.Geometry.Contextual.equality_postcompose_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.equality_postcompose_of_injective
