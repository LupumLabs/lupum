import MinervaOrder.FutureEvidenceCut

/-!
# The tagging map of a display

Let `A` be a value diagram and let `B` be a family over the elements of `A`. A
local profile at a tagged point `(c, a)` reads its arrows in the category of
elements. The tagging map sends it to a profile of the total diagram over the
world `c`: the entry at a world arrow `f` is the entry of the local profile at
the lift of `f`, tagged by the transported value of `a`. This is the comparison
`λ : Σ_p M_{X.A} ⟶ M_X Σ_p`.

The total diagram is the shipped `totalFunctor`, so the reassociation of nested
elements carries the dependent bookkeeping. One transfer lemma moves a component
of a local profile between two equal tags with the same underlying world arrow.
Every law of the module reduces to it.

The tagging map is natural in the world, natural in the family, and compatible
with the unit and with the multiplication of the two profile monads:

* `tag (η b) = η (a, b)`;
* `tag (μ 𝓡) = μ (M λ (tag 𝓡))`.

So the dependent sum of value families carries local profiles to profiles over
the base, coherently. The tagged profile follows the trajectory of one existing
tag: every tag at the arrow `f` is the transport of the current tag along `f`,
and evidence that the local profile delays stays delayed. A tag that is born at
a later world has no current predecessor, so it is not in the image of the
tagging map. Where no tag exists yet, the source of the tagging map is empty.
Such tags occur in the profiles of the total diagram, which is where the free
aggregate of `FutureEvidenceDependentHandler` keeps them. No fiber is assumed
finite.

Boundary: the base category has world arrows only.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- The lift of a world arrow out of a tagged point. -/
abbrev liftArrow (x : A.Elements) {e : C} (f : x.1 ⟶ e) :
    x ⟶ (⟨e, A.map f x.2⟩ : A.Elements) :=
  CategoryOfElements.homMk x ⟨e, A.map f x.2⟩ f rfl

variable {B D : A.Elements ⥤ Type u}

/-- The transfer lemma. A component of a local profile, tagged, does not depend on the
presentation of the tag: two equal tags and two arrows with the same underlying world arrow
give the same tagged set. -/
theorem tagged_transfer {x : A.Elements} (R : Behavior B x) {e : C} {b b' : A.obj e}
    (same : b = b') (φ : x ⟶ (⟨e, b⟩ : A.Elements)) (φ' : x ⟶ (⟨e, b'⟩ : A.Elements))
    (arrow : φ.1 = φ'.1) :
    (R.app φ).map (Function.Embedding.sigmaMk (β := fun b => B.obj ⟨e, b⟩) b) =
      (R.app φ').map (Function.Embedding.sigmaMk (β := fun b => B.obj ⟨e, b⟩) b') := by
  subst same
  have equal : φ = φ' := Subtype.ext arrow
  subst equal
  rfl

/-- The tagged profile of a local profile. -/
def tag {x : A.Elements} (R : Behavior B x) : Behavior (totalFunctor B) x.1 where
  app {e} f :=
    (R.app (liftArrow x f)).map
      (Function.Embedding.sigmaMk (β := fun b => B.obj ⟨e, b⟩) (A.map f x.2))
  transport := by
    intro e e' f g w member
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp member
    let ψ := liftArrow (A := A) ⟨e, A.map f x.2⟩ g
    have moved : B.map ψ p ∈ R.app (liftArrow x f ≫ ψ) := R.transport (liftArrow x f) ψ hp
    have placed : (⟨A.map g (A.map f x.2), B.map ψ p⟩ : Σ b, B.obj ⟨e', b⟩) ∈
        (R.app (liftArrow x f ≫ ψ)).map
          (Function.Embedding.sigmaMk (β := fun b => B.obj ⟨e', b⟩) (A.map g (A.map f x.2))) :=
      Finset.mem_map.mpr ⟨_, moved, rfl⟩
    rw [tagged_transfer R (A.map_comp_apply f g x.2).symm (liftArrow x f ≫ ψ)
      (liftArrow x (f ≫ g)) rfl] at placed
    exact placed

theorem mem_tag {x : A.Elements} (R : Behavior B x) {e : C} (f : x.1 ⟶ e)
    (w : (totalFunctor B).obj e) :
    w ∈ (tag R).app f ↔
      ∃ p ∈ R.app (liftArrow x f), (⟨A.map f x.2, p⟩ : Σ b, B.obj ⟨e, b⟩) = w := by
  change w ∈ (R.app (liftArrow x f)).map _ ↔ _
  rw [Finset.mem_map]
  rfl

/-- The tagged profile of a current component, read at any presentation of the tag. -/
theorem mem_tag_of {x : A.Elements} (R : Behavior B x) {e : C} (f : x.1 ⟶ e) {b : A.obj e}
    (same : A.map f x.2 = b) (φ : x ⟶ (⟨e, b⟩ : A.Elements)) (arrow : φ.1 = f)
    (w : (totalFunctor B).obj e) :
    w ∈ (tag R).app f ↔ ∃ p ∈ R.app φ, (⟨b, p⟩ : Σ b, B.obj ⟨e, b⟩) = w := by
  exact (Finset.ext_iff.mp (tagged_transfer R same (liftArrow x f) φ arrow.symm) w).trans
    Finset.mem_map

/-- The tagging map commutes with world restriction. -/
theorem tag_restrict {x : A.Elements} (R : Behavior B x) {e : C} (g : x.1 ⟶ e) :
    tag (R.restrict (liftArrow x g)) = (tag R).restrict g := by
  apply Behavior.ext
  intro e' f
  change ((R.restrict (liftArrow x g)).app (liftArrow ⟨e, A.map g x.2⟩ f)).map _ =
    (R.app (liftArrow x (g ≫ f))).map _
  exact tagged_transfer R (A.map_comp_apply g f x.2).symm
    (liftArrow x g ≫ liftArrow ⟨e, A.map g x.2⟩ f) (liftArrow x (g ≫ f)) rfl

/-- The tagging map: local profiles over the elements, as profiles of the total diagram. -/
def tagging (B : A.Elements ⥤ Type u) : totalFunctor (diagram B) ⟶ diagram (totalFunctor B) where
  app c := ↾fun w => tag (x := ⟨c, w.1⟩) w.2
  naturality c e g := by
    ext w
    exact tag_restrict (x := ⟨c, w.1⟩) w.2 g

theorem tagging_apply (c : C) (a : A.obj c) (R : Behavior B ⟨c, a⟩) :
    (tagging B).app c ⟨a, R⟩ = tag (x := ⟨c, a⟩) R := rfl

/-- The tagging map is natural in the family. -/
theorem tag_map (θ : B ⟶ D) {x : A.Elements} (R : Behavior B x) :
    tag (R.map θ) = (tag R).map (totalNatTrans θ) := by
  apply Behavior.ext_mem
  intro e f w
  rw [mem_tag, Behavior.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (Behavior.mem_map θ R (liftArrow x f) q).mp hq
    exact ⟨⟨A.map f x.2, p⟩, (mem_tag R f _).mpr ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (mem_tag R f v).mp hv
    exact ⟨θ.app _ p, (Behavior.mem_map θ R (liftArrow x f) _).mpr ⟨p, hp, rfl⟩, rfl⟩

/-- The unit law: the tagged profile of a unit profile is the unit profile of the pair. -/
theorem tag_pure {x : A.Elements} (b : B.obj x) :
    tag (Behavior.pure b) = Behavior.pure (B := totalFunctor B) (c := x.1) ⟨x.2, b⟩ := by
  apply Behavior.ext_mem
  intro e f w
  rw [mem_tag, Behavior.pure_app_mem]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Behavior.pure_app_mem] at hp
    rw [hp]
    rfl
  · intro same
    subst same
    exact ⟨B.map (liftArrow x f) b, (Behavior.pure_app_mem b _ _).mpr rfl, rfl⟩

/-- The multiplication law: tag a multiplied profile, or tag the outer profile, tag every inner
profile, and multiply over the base. -/
theorem tag_join {x : A.Elements} (Z : Behavior (diagram B) x) :
    tag Z.join = ((tag Z).map (tagging B)).join := by
  apply Behavior.ext_mem
  intro e f w
  rw [mem_tag, Behavior.mem_join]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨r, hr, inner⟩ := (Behavior.mem_join Z (liftArrow x f) p).mp hp
    refine ⟨tag (x := ⟨e, A.map f x.2⟩) r, ?_, ?_⟩
    · exact (Behavior.mem_map (tagging B) (tag Z) f _).mpr
        ⟨⟨A.map f x.2, r⟩, (mem_tag Z f _).mpr ⟨r, hr, rfl⟩, rfl⟩
    · exact (mem_tag_of (x := ⟨e, A.map f x.2⟩) r (𝟙 e) (A.map_id_apply e _)
        (𝟙 _) rfl _).mpr ⟨p, inner, rfl⟩
  · rintro ⟨T, hT, inner⟩
    obtain ⟨v, hv, rfl⟩ := (Behavior.mem_map (tagging B) (tag Z) f T).mp hT
    obtain ⟨r, hr, rfl⟩ := (mem_tag Z f v).mp hv
    obtain ⟨p, hp, rfl⟩ := (mem_tag_of (x := ⟨e, A.map f x.2⟩) r (𝟙 e) (A.map_id_apply e _)
      (𝟙 _) rfl w).mp inner
    exact ⟨p, (Behavior.mem_join Z (liftArrow x f) p).mpr ⟨r, hr, hp⟩, rfl⟩

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.liftArrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.liftArrow

/-- info: 'MinervaOrder.FutureEvidence.tagged_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tagged_transfer

/-- info: 'MinervaOrder.FutureEvidence.tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag

/-- info: 'MinervaOrder.FutureEvidence.mem_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_tag

/-- info: 'MinervaOrder.FutureEvidence.mem_tag_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_tag_of

/-- info: 'MinervaOrder.FutureEvidence.tag_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag_restrict

/-- info: 'MinervaOrder.FutureEvidence.tagging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tagging

/-- info: 'MinervaOrder.FutureEvidence.tagging_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tagging_apply

/-- info: 'MinervaOrder.FutureEvidence.tag_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag_map

/-- info: 'MinervaOrder.FutureEvidence.tag_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag_pure

/-- info: 'MinervaOrder.FutureEvidence.tag_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag_join
