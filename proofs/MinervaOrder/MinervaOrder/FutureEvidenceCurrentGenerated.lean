import MinervaOrder.FutureEvidenceAlgebraOrder
import Mathlib.CategoryTheory.Groupoid

/-!
# Current-generated profiles and the pointwise finite powerset

A profile is current-generated when every future component is the direct image
of its current component. `FreeTransport.generated` builds such a profile from a
current finite set. This module names the image of that map and shows it is
closed under the unit, restriction, union, value transport, and multiplication.

The pointwise finite powerset with direct images is a monad on the same diagram
category. `embed` sends a current finite set to the profile it generates. It is
a monad morphism, and its induced action on a free profile algebra is
componentwise union of profiles. Over a groupoid every profile is
current-generated, so the monad embedding is componentwise bijective.

Over the two-world chain with a value born at the last world, the full profile
has a current witness and is not current-generated, and the profile that carries
only the late value has no current witness at all. The difference between the
two monads is therefore not delay alone.

Finite-set operations keep classical decidability inside named definitions;
membership lemmas keep proofs independent of the chosen instances.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FreeTransport

universe u

variable {C : Type u} [Category.{u} C] {A D : C ⥤ Type u}

/-- Every future component is the direct image of the current component. -/
def Behavior.CurrentGenerated {c : C} (R : Behavior A c) : Prop :=
  R = generated (R.app (𝟙 c))

namespace CurrentGenerated

section Membership

theorem mem_generated_iff {c d : C} (X : Finset (A.obj c)) (f : c ⟶ d) (b : A.obj d) :
    b ∈ (generated X).app f ↔ ∃ a ∈ X, A.map f a = b := by
  classical
  change b ∈ X.image (A.map f) ↔ _
  rw [Finset.mem_image]

theorem mem_union_iff {c d : C} (R S : Behavior A c) (f : c ⟶ d) (b : A.obj d) :
    b ∈ (R.union S).app f ↔ b ∈ R.app f ∨ b ∈ S.app f := by
  classical
  change b ∈ R.app f ∪ S.app f ↔ _
  rw [Finset.mem_union]

theorem mem_map_iff (θ : A ⟶ D) {c d : C} (R : Behavior A c) (f : c ⟶ d) (b : D.obj d) :
    b ∈ (R.map θ).app f ↔ ∃ a ∈ R.app f, θ.app d a = b := by
  classical
  change b ∈ (R.app f).image (θ.app d) ↔ _
  rw [Finset.mem_image]

theorem mem_join_iff {c d : C} (Z : Behavior (diagram A) c) (f : c ⟶ d) (b : A.obj d) :
    b ∈ Z.join.app f ↔ ∃ r ∈ Z.app f, b ∈ r.app (𝟙 d) := by
  classical
  change b ∈ (Z.app f).biUnion (fun r => r.app (𝟙 d)) ↔ _
  rw [Finset.mem_biUnion]

theorem mem_restrict_iff {c d e : C} (R : Behavior A c) (f : c ⟶ d) (g : d ⟶ e)
    (b : A.obj e) : b ∈ (R.restrict f).app g ↔ b ∈ R.app (f ≫ g) := Iff.rfl

theorem mem_finUnion_iff {c d : C} {α : Type u} (X : Finset α) (F : α → Behavior A c)
    (f : c ⟶ d) (b : A.obj d) : b ∈ (finUnion X F).app f ↔ ∃ a ∈ X, b ∈ (F a).app f := by
  classical
  change b ∈ X.biUnion (fun a => (F a).app f) ↔ _
  rw [Finset.mem_biUnion]

end Membership

section Generated

theorem generated_singleton {c : C} (a : A.obj c) : generated {a} = Behavior.pure a := by
  apply Behavior.ext
  intro d f
  ext b
  rw [mem_generated_iff, Behavior.pure_app_mem]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_singleton] at hx
    rw [hx]
  · rintro rfl
    exact ⟨a, Finset.mem_singleton_self a, rfl⟩

open scoped Classical in
theorem generated_union {c : C} (X Y : Finset (A.obj c)) :
    generated (X ∪ Y) = (generated X).union (generated Y) := by
  apply Behavior.ext
  intro d f
  ext b
  rw [mem_union_iff, mem_generated_iff, mem_generated_iff, mem_generated_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Finset.mem_union_left _ ha, rfl⟩
    · exact ⟨a, Finset.mem_union_right _ ha, rfl⟩

theorem generated_restrict {c d : C} (X : Finset (A.obj c)) (f : c ⟶ d) :
    (generated X).restrict f = generated ((generated X).app f) := by
  apply Behavior.ext
  intro e g
  ext b
  rw [mem_restrict_iff, mem_generated_iff, mem_generated_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨A.map f a, (mem_generated_iff X f _).mpr ⟨a, ha, rfl⟩, (A.map_comp_apply f g a).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_generated_iff X f x).mp hx
    exact ⟨a, ha, A.map_comp_apply f g a⟩

theorem generated_map (θ : A ⟶ D) {c : C} (X : Finset (A.obj c)) :
    (generated X).map θ = generated (((generated X).map θ).app (𝟙 c)) := by
  apply Behavior.ext
  intro d f
  ext b
  rw [mem_map_iff, mem_generated_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_generated_iff X f x).mp hx
    refine ⟨θ.app c a, (mem_map_iff θ _ _ _).mpr ⟨a, ?_, rfl⟩, ?_⟩
    · exact (mem_generated_iff X (𝟙 c) a).mpr ⟨a, ha, A.map_id_apply c a⟩
    · exact (θ.naturality_apply f a).symm
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_map_iff θ _ _ _).mp hy
    obtain ⟨a, ha, rfl⟩ := (mem_generated_iff X (𝟙 c) x).mp hx
    refine ⟨A.map f a, (mem_generated_iff X f _).mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [A.map_id_apply]
    exact θ.naturality_apply f a

/-- The transported current component sits inside every profile. -/
theorem generated_current_included {c : C} (R : Behavior A c) :
    (generated (R.app (𝟙 c))).Included R := by
  intro d f b member
  obtain ⟨a, ha, rfl⟩ := (mem_generated_iff _ f b).mp member
  simpa using R.transport (𝟙 c) f ha

theorem currentGenerated_iff_included {c : C} (R : Behavior A c) :
    R.CurrentGenerated ↔ R.Included (generated (R.app (𝟙 c))) := by
  constructor
  · intro same d f b member
    rw [Behavior.CurrentGenerated] at same
    rw [← same]
    exact member
  · intro included
    exact Behavior.Included.antisymm included (generated_current_included R)

theorem currentGenerated_iff_app {c : C} (R : Behavior A c) :
    R.CurrentGenerated ↔ ∀ (d : C) (f : c ⟶ d) (b : A.obj d), b ∈ R.app f →
      ∃ a ∈ R.app (𝟙 c), A.map f a = b := by
  rw [currentGenerated_iff_included]
  constructor
  · intro included d f b member
    exact (mem_generated_iff _ f b).mp (included d f member)
  · intro cover d f b member
    exact (mem_generated_iff _ f b).mpr (cover d f b member)

theorem generated_currentGenerated {c : C} (X : Finset (A.obj c)) :
    (generated X).CurrentGenerated := by
  rw [Behavior.CurrentGenerated, generated_current]

theorem currentGenerated_iff_exists {c : C} (R : Behavior A c) :
    R.CurrentGenerated ↔ ∃ X : Finset (A.obj c), R = generated X := by
  constructor
  · intro same
    exact ⟨_, same⟩
  · rintro ⟨X, rfl⟩
    exact generated_currentGenerated X

theorem empty_currentGenerated (c : C) : (Behavior.empty : Behavior A c).CurrentGenerated := by
  rw [Behavior.CurrentGenerated]
  change _ = generated ∅
  rw [generated_empty]

theorem pure_currentGenerated {c : C} (a : A.obj c) : (Behavior.pure a).CurrentGenerated := by
  rw [← generated_singleton]
  exact generated_currentGenerated _

theorem currentGenerated_union {c : C} {R S : Behavior A c} (hR : R.CurrentGenerated)
    (hS : S.CurrentGenerated) : (R.union S).CurrentGenerated := by
  classical
  obtain ⟨X, rfl⟩ := (currentGenerated_iff_exists R).mp hR
  obtain ⟨Y, rfl⟩ := (currentGenerated_iff_exists S).mp hS
  rw [← generated_union]
  exact generated_currentGenerated _

theorem currentGenerated_restrict {c d : C} {R : Behavior A c} (hR : R.CurrentGenerated)
    (f : c ⟶ d) : (R.restrict f).CurrentGenerated := by
  obtain ⟨X, rfl⟩ := (currentGenerated_iff_exists R).mp hR
  rw [generated_restrict]
  exact generated_currentGenerated _

theorem currentGenerated_map (θ : A ⟶ D) {c : C} {R : Behavior A c}
    (hR : R.CurrentGenerated) : (R.map θ).CurrentGenerated := by
  obtain ⟨X, rfl⟩ := (currentGenerated_iff_exists R).mp hR
  rw [generated_map]
  exact generated_currentGenerated _

/-- A current-generated outer profile of current-generated profiles multiplies to a
current-generated profile. -/
theorem currentGenerated_join {c : C} {Z : Behavior (diagram A) c} (hZ : Z.CurrentGenerated)
    (inner : ∀ R ∈ Z.app (𝟙 c), R.CurrentGenerated) : Z.join.CurrentGenerated := by
  rw [currentGenerated_iff_app]
  intro d f b member
  obtain ⟨r, hr, hb⟩ := (mem_join_iff Z f b).mp member
  obtain ⟨R, hR, rfl⟩ := (currentGenerated_iff_app Z).mp hZ d f r hr
  change b ∈ R.app (f ≫ 𝟙 d) at hb
  rw [Category.comp_id] at hb
  obtain ⟨a, ha, rfl⟩ := (currentGenerated_iff_app R).mp (inner R hR) d f b hb
  exact ⟨a, (mem_join_iff Z (𝟙 c) a).mpr ⟨R, hR, ha⟩, rfl⟩

end Generated

section Kuratowski

/-- Direct image of a current finite set along a world arrow. -/
noncomputable def imageOf {c d : C} (f : c ⟶ d) (X : Finset (A.obj c)) : Finset (A.obj d) := by
  classical exact X.image (A.map f)

theorem mem_imageOf {c d : C} (f : c ⟶ d) (X : Finset (A.obj c)) (b : A.obj d) :
    b ∈ imageOf f X ↔ ∃ a ∈ X, A.map f a = b := by
  classical
  change b ∈ X.image (A.map f) ↔ _
  rw [Finset.mem_image]

/-- Direct image of a current finite set along a value map. -/
noncomputable def imageAlong (θ : A ⟶ D) {c : C} (X : Finset (A.obj c)) : Finset (D.obj c) := by
  classical exact X.image (θ.app c)

theorem mem_imageAlong (θ : A ⟶ D) {c : C} (X : Finset (A.obj c)) (b : D.obj c) :
    b ∈ imageAlong θ X ↔ ∃ a ∈ X, θ.app c a = b := by
  classical
  change b ∈ X.image (θ.app c) ↔ _
  rw [Finset.mem_image]

/-- The union of a finite set of finite sets. -/
noncomputable def unionOf {α : Type u} (Z : Finset (Finset α)) : Finset α := by
  classical exact Z.biUnion (fun X => X)

theorem mem_unionOf {α : Type u} (Z : Finset (Finset α)) (b : α) :
    b ∈ unionOf Z ↔ ∃ X ∈ Z, b ∈ X := by
  classical
  change b ∈ Z.biUnion (fun X => X) ↔ _
  rw [Finset.mem_biUnion]

theorem generated_app_eq_imageOf {c d : C} (X : Finset (A.obj c)) (f : c ⟶ d) :
    (generated X).app f = imageOf f X := by
  ext b
  rw [mem_generated_iff, mem_imageOf]

/-- The pointwise finite powerset with direct images. -/
noncomputable def kuratowski (A : C ⥤ Type u) : C ⥤ Type u where
  obj c := Finset (A.obj c)
  map f := ↾imageOf f
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro X
    change imageOf (𝟙 c) X = X
    ext b
    rw [mem_imageOf]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [A.map_id_apply]
    · intro hb
      exact ⟨b, hb, A.map_id_apply c b⟩
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro X
    change imageOf (f ≫ g) X = imageOf g (imageOf f X)
    ext b
    rw [mem_imageOf, mem_imageOf]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨A.map f a, (mem_imageOf f X _).mpr ⟨a, ha, rfl⟩, (A.map_comp_apply f g a).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_imageOf f X x).mp hx
      exact ⟨a, ha, A.map_comp_apply f g a⟩

theorem kuratowski_map_apply {c d : C} (f : c ⟶ d) (X : Finset (A.obj c)) :
    (kuratowski A).map f X = imageOf f X := rfl

/-- The current finite set is a singleton. -/
def kuratowskiUnit (A : C ⥤ Type u) : A ⟶ kuratowski A where
  app c := ↾fun a => ({a} : Finset (A.obj c))
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro a
    change ({A.map f a} : Finset (A.obj d)) = imageOf f {a}
    ext b
    rw [mem_imageOf, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨a, Finset.mem_singleton_self a, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Finset.mem_singleton] at hx
      rw [hx]

theorem kuratowskiUnit_apply (c : C) (a : A.obj c) :
    (kuratowskiUnit A).app c a = ({a} : Finset (A.obj c)) := rfl

/-- A finite set of finite sets multiplies to its union. -/
noncomputable def kuratowskiMultiplication (A : C ⥤ Type u) :
    kuratowski (kuratowski A) ⟶ kuratowski A where
  app c := ↾fun Z => unionOf Z
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro Z
    change unionOf (imageOf f Z) = imageOf f (unionOf Z)
    ext b
    rw [mem_unionOf, mem_imageOf]
    constructor
    · rintro ⟨Y, hY, hb⟩
      obtain ⟨X, hX, rfl⟩ := (mem_imageOf f Z Y).mp hY
      obtain ⟨a, ha, rfl⟩ := (mem_imageOf f X b).mp hb
      exact ⟨a, (mem_unionOf Z a).mpr ⟨X, hX, ha⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨X, hX, ha⟩ := (mem_unionOf Z a).mp ha
      exact ⟨imageOf f X, (mem_imageOf f Z _).mpr ⟨X, hX, rfl⟩, (mem_imageOf f X _).mpr ⟨a, ha, rfl⟩⟩

theorem kuratowskiMultiplication_apply (c : C) (Z : Finset (Finset (A.obj c))) :
    (kuratowskiMultiplication A).app c Z = unionOf Z := rfl

/-- Direct image along a value map, at every world. -/
noncomputable def kuratowskiMap (θ : A ⟶ D) : kuratowski A ⟶ kuratowski D where
  app c := ↾fun X => imageAlong θ X
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro X
    change imageAlong θ (imageOf f X) = imageOf f (imageAlong θ X)
    ext b
    rw [mem_imageAlong, mem_imageOf]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_imageOf f X x).mp hx
      exact ⟨θ.app c a, (mem_imageAlong θ X _).mpr ⟨a, ha, rfl⟩, (θ.naturality_apply f a).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_imageAlong θ X y).mp hy
      exact ⟨A.map f a, (mem_imageOf f X _).mpr ⟨a, ha, rfl⟩, θ.naturality_apply f a⟩

theorem kuratowskiMap_apply (θ : A ⟶ D) (c : C) (X : Finset (A.obj c)) :
    (kuratowskiMap θ).app c X = imageAlong θ X := rfl

noncomputable def kuratowskiFunctor : (C ⥤ Type u) ⥤ (C ⥤ Type u) where
  obj := kuratowski
  map := kuratowskiMap
  map_id A := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro X
    change imageAlong (𝟙 A) X = X
    ext b
    rw [mem_imageAlong]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hb
      exact ⟨b, hb, rfl⟩
  map_comp θ ρ := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro X
    change imageAlong (θ ≫ ρ) X = imageAlong ρ (imageAlong θ X)
    ext b
    rw [mem_imageAlong, mem_imageAlong]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨θ.app c a, (mem_imageAlong θ X _).mpr ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (mem_imageAlong θ X y).mp hy
      exact ⟨a, ha, rfl⟩

/-- The pointwise finite powerset monad. -/
noncomputable def kuratowskiMonad : Monad (C ⥤ Type u) where
  toFunctor := kuratowskiFunctor
  η := {
    app := kuratowskiUnit
    naturality := by
      intro A D θ
      apply NatTrans.ext
      funext c
      apply ConcreteCategory.hom_ext
      intro a
      change ({θ.app c a} : Finset (D.obj c)) = imageAlong θ ({a} : Finset (A.obj c))
      ext b
      rw [mem_imageAlong, Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨a, Finset.mem_singleton_self a, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain rfl := Finset.mem_singleton.mp hx
        rfl }
  μ := {
    app := kuratowskiMultiplication
    naturality := by
      intro A D θ
      apply NatTrans.ext
      funext c
      apply ConcreteCategory.hom_ext
      intro Z
      change unionOf (imageAlong (kuratowskiMap θ) Z) = imageAlong θ (unionOf Z)
      ext b
      rw [mem_unionOf, mem_imageAlong]
      constructor
      · rintro ⟨Y, hY, hb⟩
        obtain ⟨X, hX, rfl⟩ := (mem_imageAlong (kuratowskiMap θ) Z Y).mp hY
        obtain ⟨a, ha, rfl⟩ := (mem_imageAlong θ X b).mp hb
        exact ⟨a, (mem_unionOf Z a).mpr ⟨X, hX, ha⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨X, hX, ha⟩ := (mem_unionOf Z a).mp ha
        exact ⟨imageAlong θ X, (mem_imageAlong (kuratowskiMap θ) Z _).mpr ⟨X, hX, rfl⟩,
          (mem_imageAlong θ X _).mpr ⟨a, ha, rfl⟩⟩ }
  assoc A := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro Z
    change unionOf (imageAlong (kuratowskiMultiplication A) Z) = unionOf (unionOf Z)
    ext b
    rw [mem_unionOf, mem_unionOf]
    constructor
    · rintro ⟨Y, hY, hb⟩
      obtain ⟨W, hW, rfl⟩ := (mem_imageAlong (kuratowskiMultiplication A) Z Y).mp hY
      obtain ⟨X, hX, hb⟩ := (mem_unionOf W b).mp hb
      exact ⟨X, (mem_unionOf Z X).mpr ⟨W, hW, hX⟩, hb⟩
    · rintro ⟨X, hX, hb⟩
      obtain ⟨W, hW, hX⟩ := (mem_unionOf Z X).mp hX
      exact ⟨unionOf W, (mem_imageAlong (kuratowskiMultiplication A) Z _).mpr ⟨W, hW, rfl⟩,
        (mem_unionOf W b).mpr ⟨X, hX, hb⟩⟩
  left_unit A := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro X
    change unionOf {X} = X
    ext b
    rw [mem_unionOf]
    constructor
    · rintro ⟨Y, hY, hb⟩
      obtain rfl := Finset.mem_singleton.mp hY
      exact hb
    · intro hb
      exact ⟨X, Finset.mem_singleton_self X, hb⟩
  right_unit A := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro X
    change unionOf (imageAlong (kuratowskiUnit A) X) = X
    ext b
    rw [mem_unionOf]
    constructor
    · rintro ⟨Y, hY, hb⟩
      obtain ⟨a, ha, rfl⟩ := (mem_imageAlong (kuratowskiUnit A) X Y).mp hY
      obtain rfl := Finset.mem_singleton.mp hb
      exact ha
    · intro hb
      exact ⟨{b}, (mem_imageAlong (kuratowskiUnit A) X _).mpr ⟨b, hb, rfl⟩,
        Finset.mem_singleton_self b⟩

end Kuratowski

section Embed

/-- A current finite set embeds as the profile it generates. -/
noncomputable def embed (A : C ⥤ Type u) : kuratowski A ⟶ diagram A where
  app c := ↾fun X => generated X
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro X
    change generated (imageOf f X) = (generated X).restrict f
    rw [generated_restrict, generated_app_eq_imageOf]

theorem embed_apply (c : C) (X : Finset (A.obj c)) : (embed A).app c X = generated X := rfl

theorem embed_injective (c : C) : Function.Injective ((embed A).app c) := by
  intro X Y same
  have current := congrArg (fun R : Behavior A c => R.app (𝟙 c)) same
  change (generated X).app (𝟙 c) = (generated Y).app (𝟙 c) at current
  rwa [generated_current, generated_current] at current

theorem mem_range_embed_iff {c : C} (R : Behavior A c) :
    R ∈ Set.range ((embed A).app c) ↔ R.CurrentGenerated := by
  rw [currentGenerated_iff_exists]
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨X, rfl⟩
  · rintro ⟨X, rfl⟩
    exact ⟨X, rfl⟩

theorem embed_natural (θ : A ⟶ D) : kuratowskiMap θ ≫ embed D = embed A ≫ map θ := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro X
  change generated (imageAlong θ X) = (generated X).map θ
  rw [generated_map]
  congr 1
  ext b
  rw [mem_imageAlong, mem_map_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (mem_generated_iff X (𝟙 c) a).mpr ⟨a, ha, A.map_id_apply c a⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_generated_iff X (𝟙 c) x).mp hx
    exact ⟨a, ha, by rw [A.map_id_apply]⟩

theorem embed_unit : kuratowskiUnit A ≫ embed A = unit A := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro a
  change generated {a} = Behavior.pure a
  exact generated_singleton a

/-- The multiplication square of the monad morphism, in Mathlib's orientation. -/
theorem embed_multiplication :
    kuratowskiMultiplication A ≫ embed A =
      (kuratowskiMap (embed A) ≫ embed (diagram A)) ≫ multiplication A := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro Z
  change generated (unionOf Z) = (generated (imageAlong (embed A) Z)).join
  apply Behavior.ext
  intro d f
  ext b
  rw [mem_generated_iff, mem_join_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨X, hX, ha⟩ := (mem_unionOf Z a).mp ha
    refine ⟨(diagram A).map f (generated X), ?_, ?_⟩
    · exact (mem_generated_iff _ f _).mpr
        ⟨generated X, (mem_imageAlong _ Z _).mpr ⟨X, hX, rfl⟩, rfl⟩
    · change A.map f a ∈ (generated X).app (f ≫ 𝟙 d)
      rw [Category.comp_id]
      exact (mem_generated_iff _ f _).mpr ⟨a, ha, rfl⟩
  · rintro ⟨r, hr, hb⟩
    obtain ⟨R, hR, rfl⟩ := (mem_generated_iff _ f r).mp hr
    obtain ⟨X, hX, rfl⟩ := (mem_imageAlong _ Z R).mp hR
    change b ∈ (generated X).app (f ≫ 𝟙 d) at hb
    rw [Category.comp_id] at hb
    obtain ⟨a, ha, rfl⟩ := (mem_generated_iff _ f b).mp hb
    exact ⟨a, (mem_unionOf Z a).mpr ⟨X, hX, ha⟩, rfl⟩

/-- The monad morphism from the pointwise finite powerset to the profile monad. -/
noncomputable def embedMonadHom : MonadHom (kuratowskiMonad (C := C)) monad where
  app := embed
  naturality _ _ θ := embed_natural θ
  app_η A := embed_unit (A := A)
  app_μ A := embed_multiplication (A := A)

/-- The induced pointwise-finite-powerset action on a free profile algebra is componentwise
union of profiles. -/
theorem generated_join {c : C} (Z : Finset (Behavior A c)) :
    (generated Z).join = finUnion Z id := by
  apply Behavior.ext
  intro d f
  ext b
  rw [mem_join_iff, mem_finUnion_iff]
  constructor
  · rintro ⟨r, hr, hb⟩
    obtain ⟨R, hR, rfl⟩ := (mem_generated_iff _ f r).mp hr
    refine ⟨R, hR, ?_⟩
    change b ∈ R.app (f ≫ 𝟙 d) at hb
    rwa [Category.comp_id] at hb
  · rintro ⟨R, hR, hb⟩
    refine ⟨(diagram A).map f R, (mem_generated_iff _ f _).mpr ⟨R, hR, rfl⟩, ?_⟩
    change b ∈ R.app (f ≫ 𝟙 d)
    rwa [Category.comp_id]

end Embed

section Groupoid

variable [IsGroupoid C]

/-- Over a groupoid every profile is current-generated. -/
theorem currentGenerated_of_isGroupoid {c : C} (R : Behavior A c) : R.CurrentGenerated := by
  rw [currentGenerated_iff_app]
  intro d f b member
  refine ⟨A.map (inv f) b, ?_, ?_⟩
  · have step := R.transport f (inv f) member
    rwa [IsIso.hom_inv_id] at step
  · rw [← A.map_comp_apply, IsIso.inv_hom_id, A.map_id_apply]

theorem embed_surjective_of_isGroupoid (c : C) : Function.Surjective ((embed A).app c) :=
  fun R => (mem_range_embed_iff R).mpr (currentGenerated_of_isGroupoid R)

end Groupoid

section LateBorn

/-- A value born at the last world: one value at the first world, two at the last, with the
inclusion as transport. -/
def lateValues : Fin 2 ⥤ Type where
  obj c := Fin (c.val + 1)
  map {c d} f := ↾Fin.castLE (Nat.succ_le_succ (leOfHom f))
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

theorem lateValues_map_val {c d : Fin 2} (f : c ⟶ d) (x : Fin (c.val + 1)) :
    (lateValues.map f x : Fin (d.val + 1)).val = x.val := rfl

instance lateValues_fintype (d : Fin 2) : Fintype (lateValues.obj d) :=
  inferInstanceAs (Fintype (Fin (d.val + 1)))

instance lateValues_decidableEq (d : Fin 2) : DecidableEq (lateValues.obj d) :=
  inferInstanceAs (DecidableEq (Fin (d.val + 1)))

/-- Every value at every endpoint. -/
def lateBorn (c : Fin 2) : Behavior lateValues c where
  app _ := Finset.univ
  transport := by
    intro d e f g b _
    exact Finset.mem_univ _

/-- Only the value born at the last world. -/
def lateOnly (c : Fin 2) : Behavior lateValues c where
  app {d} _ := Finset.univ.filter (fun x : lateValues.obj d => x.val = 1)
  transport := by
    intro d e f g b member
    rw [Finset.mem_filter] at member ⊢
    exact ⟨Finset.mem_univ _, member.2⟩

theorem lateBorn_current : (lateBorn 0).app (𝟙 0) = ({0} : Finset (Fin 1)) := by
  show (Finset.univ : Finset (Fin 1)) = {0}
  decide

theorem lateBorn_last : (lateBorn 0).app (toLast 0) = (Finset.univ : Finset (Fin 2)) := rfl

theorem lateOnly_current : (lateOnly 0).app (𝟙 0) = (∅ : Finset (Fin 1)) := by
  show (Finset.univ : Finset (Fin 1)).filter (fun x => x.val = 1) = ∅
  decide

theorem lateOnly_last : (lateOnly 0).app (toLast 0) = ({1} : Finset (Fin 2)) := by
  show (Finset.univ : Finset (Fin 2)).filter (fun x => x.val = 1) = {1}
  decide

/-- The full profile has a current witness and is still not current-generated: the last
world holds a value outside the image of the first. -/
theorem lateBorn_not_currentGenerated : ¬ (lateBorn 0).CurrentGenerated := by
  intro same
  obtain ⟨a, _, hit⟩ := (currentGenerated_iff_app (lateBorn 0)).mp same 1 (toLast 0)
    (1 : Fin 2) (Finset.mem_univ _)
  have value : a.val = 1 := by
    have := congrArg Fin.val hit
    rw [lateValues_map_val] at this
    exact this
  have small : a.val < 1 := a.isLt
  omega

/-- The profile holding only the late value has no current witness and is not
current-generated. -/
theorem lateOnly_not_currentGenerated : ¬ (lateOnly 0).CurrentGenerated := by
  intro same
  obtain ⟨a, ha, _⟩ := (currentGenerated_iff_app (lateOnly 0)).mp same 1 (toLast 0)
    (1 : Fin 2) (by rw [lateOnly_last]; exact Finset.mem_singleton_self _)
  rw [lateOnly_current] at ha
  exact Finset.notMem_empty _ ha

/-- The current-generated profiles at the first world are the empty profile and the unit of
a current value, of which there is exactly one. -/
theorem currentGenerated_first_world (R : Behavior lateValues 0) (same : R.CurrentGenerated) :
    R = Behavior.empty ∨ ∃ a, R = Behavior.pure a := by
  obtain ⟨X, rfl⟩ := (currentGenerated_iff_exists R).mp same
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact Or.inl (generated_empty _)
  · right
    refine ⟨x, ?_⟩
    have single : X = {x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx, fun y _ => (Fin.eq_zero y).trans (Fin.eq_zero x).symm⟩
    rw [single]
    exact generated_singleton x

end LateBorn

end CurrentGenerated

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.CurrentGenerated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.CurrentGenerated

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_generated_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_generated_iff

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_union_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_union_iff

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_map_iff

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_join_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_join_iff

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_restrict_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_restrict_iff

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_finUnion_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_finUnion_iff

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_singleton

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_union

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_restrict

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_map

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_current_included' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_current_included

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_iff_included' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_iff_included

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_iff_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_iff_app

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_currentGenerated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_currentGenerated

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_iff_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_iff_exists

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.empty_currentGenerated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.empty_currentGenerated

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.pure_currentGenerated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.pure_currentGenerated

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_union

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_restrict

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_map

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_join

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.imageOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.imageOf

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_imageOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_imageOf

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.imageAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.imageAlong

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_imageAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_imageAlong

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.unionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.unionOf

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_unionOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_unionOf

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_app_eq_imageOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_app_eq_imageOf

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowski' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowski

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowski_map_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowski_map_apply

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiUnit

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiUnit_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiUnit_apply

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMultiplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMultiplication

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMultiplication_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMultiplication_apply

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMap

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMap_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMap_apply

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiFunctor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiFunctor

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMonad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.kuratowskiMonad

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embed

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embed_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embed_apply

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embed_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embed_injective

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.mem_range_embed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.mem_range_embed_iff

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embed_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embed_natural

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embed_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embed_unit

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embed_multiplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embed_multiplication

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embedMonadHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embedMonadHom

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.generated_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.generated_join

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_of_isGroupoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_of_isGroupoid

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.embed_surjective_of_isGroupoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.embed_surjective_of_isGroupoid

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateValues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateValues

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateValues_map_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateValues_map_val

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateValues_fintype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateValues_fintype

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateValues_decidableEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateValues_decidableEq

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn_current

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn_last

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly_current

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly_last

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn_not_currentGenerated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateBorn_not_currentGenerated

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly_not_currentGenerated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.lateOnly_not_currentGenerated

/-- info: 'MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_first_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CurrentGenerated.currentGenerated_first_world
