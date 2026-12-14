import Minerva.Experiments.FutureEvidence.ProfilePartialElements
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-!
# The concrete partial-map classifier of complete thin profiles

The total-element map classifies partial natural maps with arbitrary monic
domains. Cosieves retain arrow indices, including parallel futures. The free
full-profile algebra on the terminal diagram is the corresponding truth algebra.
No interpretation of empty evidence as executable failure is made.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileClassifier

open CategoryTheory CategoryTheory.Limits
open MinervaOrder.FutureEvidence
open ProfilePartialElements

universe u

variable {C : Type u} [Category.{u} C] {U V A : C ⥤ Type u}

/-- The domain seen from a value of the ambient diagram. -/
def sourceDomain (m : U ⟶ V) {c : C} (v : V.obj c) : Cosieve c where
  arrows {d} f := ∃ x : U.obj d, m.app d x = V.map f v
  closed {d e f} g := by
    rintro ⟨x, same⟩
    refine ⟨U.map g x, ?_⟩
    rw [m.naturality_apply, same, V.map_comp_apply]

private theorem mono_app_injective (m : U ⟶ V) [Mono m] (c : C) :
    Function.Injective (m.app c) := (mono_iff_injective (m.app c)).mp inferInstance

/-- A monic domain supplies a unique partial value, without selecting a runtime witness. -/
noncomputable def partialAlong (m : U ⟶ V) [Mono m] (g : U ⟶ A) {c : C}
    (v : V.obj c) : PartialValue A c where
  domain := sourceDomain m v
  value f h := g.app _ h.choose
  naturality f k h := by
    have same : U.map k h.choose = ((sourceDomain m v).closed k h).choose := by
      apply mono_app_injective m _
      exact (m.naturality_apply k h.choose).trans
        ((congrArg (V.map k) h.choose_spec).trans
          ((V.map_comp_apply f k v).symm.trans
            ((sourceDomain m v).closed k h).choose_spec.symm))
    exact (g.naturality_apply k h.choose).symm.trans (congrArg (g.app _) same)

theorem mem_partialAlong (m : U ⟶ V) [Mono m] (g : U ⟶ A) {c d : C}
    (v : V.obj c) (f : c ⟶ d) (a : A.obj d) :
    a ∈ (partialAlong m g v).toProfile.1.app f ↔
      ∃ x : U.obj d, m.app d x = V.map f v ∧ g.app d x = a := by
  rw [PartialValue.mem_toProfile]
  constructor
  · rintro ⟨h, value⟩
    exact ⟨h.choose, h.choose_spec, value⟩
  · rintro ⟨x, domain, value⟩
    let h : (sourceDomain m v).arrows f := ⟨x, domain⟩
    refine ⟨h, ?_⟩
    have same : h.choose = x := mono_app_injective m d (h.choose_spec.trans domain.symm)
    exact (congrArg (g.app d) same).trans value

/-- The characteristic partial value of a natural map on a monic domain. -/
noncomputable def classifyPartial (m : U ⟶ V) [Mono m] (g : U ⟶ A) :
    V ⟶ ProfilePartialElements.diagram A where
  app _ := ↾fun v => (partialAlong m g v).toProfile
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    apply Behavior.ext_mem
    intro e k a
    change a ∈ (partialAlong m g (V.map f v)).toProfile.1.app k ↔
      a ∈ (partialAlong m g v).toProfile.1.app (f ≫ k)
    rw [mem_partialAlong, mem_partialAlong, V.map_comp_apply]

theorem classifyPartial_comp (m : U ⟶ V) [Mono m] (g : U ⟶ A) :
    m ≫ classifyPartial m g = g ≫ ProfilePartialElements.unit A := by
  ext c x
  apply Subtype.ext
  apply Behavior.eq_pure_of_sub ((classifyPartial m g).app c (m.app c x)).2
  exact (mem_partialAlong m g (m.app c x) (𝟙 c) _).mpr
    ⟨x, (V.map_id_apply _ _).symm, rfl⟩

/-- Pulling back the actual total-element map recovers every monic partial-map span. -/
theorem partialMap_isPullback (m : U ⟶ V) [Mono m] (g : U ⟶ A) :
    IsPullback m g (classifyPartial m g) (ProfilePartialElements.unit A) := by
  apply IsPullback.of_forall_isPullback_app
  intro c
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨congrArg (fun τ => τ.app c) (classifyPartial_comp m g), ?_, ?_⟩
  · intro x y same
    exact mono_app_injective m c same.1
  · intro v a same
    have member : a ∈ ((classifyPartial m g).app c v).1.app (𝟙 c) := by
      rw [same]
      exact Behavior.mem_pure_current a
    obtain ⟨x, domain, value⟩ := (mem_partialAlong m g v (𝟙 c) a).mp member
    exact ⟨x, by simpa only [V.map_id_apply] using domain, value⟩

/-- Any pullback classifier against total elements is the characteristic partial value. -/
theorem classifyPartial_unique (m : U ⟶ V) [Mono m] (g : U ⟶ A)
    (χ : V ⟶ ProfilePartialElements.diagram A)
    (square : IsPullback m g χ (ProfilePartialElements.unit A)) :
    χ = classifyPartial m g := by
  ext c v
  apply Subtype.ext
  apply Behavior.ext_mem
  intro d f a
  have natural : (χ.app d (V.map f v)).1 = (χ.app c v).1.restrict f :=
    congrArg Subtype.val (χ.naturality_apply f v)
  have atEndpoint : a ∈ (χ.app c v).1.app f ↔ a ∈ (χ.app d (V.map f v)).1.app (𝟙 d) := by
    rw [natural]
    change a ∈ (χ.app c v).1.app f ↔ a ∈ (χ.app c v).1.app (f ≫ 𝟙 d)
    rw [Category.comp_id]
  change a ∈ (χ.app c v).1.app f ↔ a ∈ (partialAlong m g v).toProfile.1.app f
  rw [atEndpoint, mem_partialAlong]
  constructor
  · intro member
    have total : χ.app d (V.map f v) = (ProfilePartialElements.unit A).app d a :=
      Subtype.ext (Behavior.eq_pure_of_sub (χ.app d (V.map f v)).2 member)
    exact Types.exists_of_isPullback (square.app d) _ _ total
  · rintro ⟨x, domain, value⟩
    have total := congrArg (fun τ => τ.app d x) square.w
    change χ.app d (m.app d x) = (ProfilePartialElements.unit A).app d (g.app d x) at total
    rw [domain, value] at total
    rw [total]
    exact Behavior.mem_pure_current a

/-- The truth diagram, in the covariance of the world category. -/
def cosieveDiagram (C : Type u) [Category.{u} C] : C ⥤ Type u where
  obj c := Cosieve c
  map f := ↾fun S => S.restrict f
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro S
    apply Cosieve.ext
    intro d f
    change S.arrows (𝟙 c ≫ f) ↔ S.arrows f
    rw [Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    exact (S.restrict_restrict f g).symm

abbrev one (C : Type u) [Category.{u} C] : C ⥤ Type u := (Functor.const C).obj PUnit

def toOne (A : C ⥤ Type u) : A ⟶ one C where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

def truth : one C ⟶ cosieveDiagram C where
  app c := ↾fun _ => Cosieve.top c
  naturality _ _ _ := rfl

def domain (A : C ⥤ Type u) : ProfilePartialElements.diagram A ⟶ cosieveDiagram C where
  app _ := ↾fun R => support R.1
  naturality _ _ _ := rfl

theorem total_isPullback : IsPullback (ProfilePartialElements.unit A) (toOne A) (domain A)
    (truth (C := C)) := by
  apply IsPullback.of_forall_isPullback_app
  intro c
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · ext a
    exact support_pure a
  · intro a b same
    have profiles := congrArg (fun R : ThinProfile A c => R.1.app (𝟙 c)) same.1
    change (Behavior.pure a).app (𝟙 c) = (Behavior.pure b).app (𝟙 c) at profiles
    rw [Behavior.pure_current, Behavior.pure_current] at profiles
    exact Finset.singleton_inj.mp profiles
  · intro R x total
    obtain ⟨a, same⟩ := (support_eq_top_iff R).mp total
    cases x
    exact ⟨a, same.symm, rfl⟩

/-- The characteristic cosieve of a subdiagram, retaining every future arrow. -/
def characteristic (m : U ⟶ V) : V ⟶ cosieveDiagram C where
  app _ := ↾sourceDomain m
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Cosieve.ext
    intro e k
    change (∃ x, m.app e x = V.map k (V.map f v)) ↔
      ∃ x, m.app e x = V.map (f ≫ k) v
    rw [V.map_comp_apply]

theorem characteristic_comp (m : U ⟶ V) : m ≫ characteristic m = toOne U ≫ truth := by
  ext c x
  apply Cosieve.ext
  intro d f
  change (∃ y, m.app d y = V.map f (m.app c x)) ↔ True
  exact ⟨fun _ => trivial, fun _ => ⟨U.map f x, m.naturality_apply f x⟩⟩

theorem characteristic_isPullback (m : U ⟶ V) [Mono m] :
    IsPullback m (toOne U) (characteristic m) truth := by
  apply IsPullback.of_forall_isPullback_app
  intro c
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨congrArg (fun τ => τ.app c) (characteristic_comp m), ?_, ?_⟩
  · intro x y same
    exact mono_app_injective m c same.1
  · intro v x total
    have member : (sourceDomain m v).arrows (𝟙 c) := by
      change ((characteristic m).app c v).arrows (𝟙 c)
      rw [total]
      trivial
    obtain ⟨a, same⟩ := member
    refine ⟨a, ?_, ?_⟩
    · simpa only [V.map_id_apply] using same
    · cases x
      rfl

theorem characteristic_unique (m : U ⟶ V) [Mono m] {χ₀ : U ⟶ one C}
    {χ : V ⟶ cosieveDiagram C} (square : IsPullback m χ₀ χ truth) :
    χ = characteristic m := by
  ext c v
  apply Cosieve.ext
  intro d f
  have natural : χ.app d (V.map f v) = (χ.app c v).restrict f := χ.naturality_apply f v
  change (χ.app c v).arrows f ↔ ∃ x, m.app d x = V.map f v
  constructor
  · intro member
    have h : (χ.app d (V.map f v)).arrows (𝟙 d) := by
      rw [natural]
      change (χ.app c v).arrows (f ≫ 𝟙 d)
      simpa only [Category.comp_id] using member
    have total : χ.app d (V.map f v) = truth.app d PUnit.unit :=
      Cosieve.eq_top_of_id _ h
    obtain ⟨x, hx, _⟩ := Types.exists_of_isPullback (square.app d) _ _ total
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have total := congrArg (fun τ => τ.app d x) square.w
    change χ.app d (m.app d x) = truth.app d (χ₀.app d x) at total
    have h : (χ.app d (V.map f v)).arrows (𝟙 d) := by
      rw [← hx, total]
      trivial
    rw [natural] at h
    simpa only [Cosieve.restrict, Category.comp_id] using h

/-- The existing cosieve carrier, bundled with the full classifier universal property. -/
def classifier (C : Type u) [Category.{u} C] : Subobject.Classifier (C ⥤ Type u) where
  Ω₀ := one C
  Ω := cosieveDiagram C
  truth := truth
  mono_truth := by
    letI (c : C) : Mono ((truth (C := C)).app c) :=
      (mono_iff_injective _).mpr (by intro x y _; cases x; cases y; rfl)
    exact NatTrans.mono_of_mono_app _
  χ₀ := toOne
  χ := by
    intro U V m _
    exact characteristic m
  isPullback := by
    intro U V m _
    exact characteristic_isPullback m
  uniq := by
    intro U V m _ χ₀ χ square
    exact characteristic_unique m square

/-- Singleton truth exactly on the supplied cosieve. -/
noncomputable def cosieveProfile {c : C} (S : Cosieve c) : Behavior (one C) c :=
  (PartialValue.toProfile (A := one C) {
    domain := S
    value _ _ := PUnit.unit
    naturality _ _ _ := rfl }).1

theorem mem_cosieveProfile {c d : C} (S : Cosieve c) (f : c ⟶ d) (x : (one C).obj d) :
    x ∈ (cosieveProfile S).app f ↔ S.arrows f := by
  rw [cosieveProfile, PartialValue.mem_toProfile]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    refine ⟨h, ?_⟩
    cases x
    rfl

theorem support_cosieveProfile {c : C} (S : Cosieve c) : support (cosieveProfile S) = S := by
  apply Cosieve.ext
  intro d f
  exact ⟨fun ⟨x, hx⟩ => (mem_cosieveProfile S f x).mp hx,
    fun h => ⟨PUnit.unit, (mem_cosieveProfile S f _).mpr h⟩⟩

theorem cosieveProfile_support {c : C} (R : Behavior (one C) c) :
    cosieveProfile (support R) = R := by
  apply Behavior.ext_mem
  intro d f x
  rw [mem_cosieveProfile]
  constructor
  · rintro ⟨y, hy⟩
    have same : y = x := by cases y; cases x; rfl
    exact same ▸ hy
  · exact fun hx => ⟨x, hx⟩

/-- The carrier of the free algebra on one is the subobject classifier. -/
noncomputable def supportIso : MinervaOrder.FutureEvidence.diagram (one C) ≅ cosieveDiagram C where
  hom := {
    app _ := ↾support
    naturality _ _ _ := rfl }
  inv := {
    app _ := ↾cosieveProfile
    naturality c d f := by
      apply ConcreteCategory.hom_ext
      intro S
      apply Behavior.ext_mem
      intro e k x
      change x ∈ (cosieveProfile (S.restrict f)).app k ↔
        x ∈ (cosieveProfile S).app (f ≫ k)
      rw [mem_cosieveProfile, mem_cosieveProfile]
      rfl }
  hom_inv_id := by ext c R; exact cosieveProfile_support R
  inv_hom_id := by ext c S; exact support_cosieveProfile S

/-- The free action on truth: an endpoint is true when an inner cosieve is true there now. -/
def action {c : C} (Z : Behavior (cosieveDiagram C) c) : Cosieve c where
  arrows {d} f := ∃ S ∈ Z.app f, S.arrows (𝟙 d)
  closed {d e f} g := by
    rintro ⟨S, member, h⟩
    refine ⟨S.restrict g, Z.transport f g member, ?_⟩
    change S.arrows (g ≫ 𝟙 e)
    simpa only [Category.id_comp, Category.comp_id] using S.closed g h

def actionMap : MinervaOrder.FutureEvidence.diagram (cosieveDiagram C) ⟶ cosieveDiagram C where
  app _ := ↾action
  naturality _ _ _ := rfl

/-- The cosieve classifier with the full profile action, rather than an unspecified order. -/
noncomputable def algebra (C : Type u) [Category.{u} C] : Algebra C where
  A := cosieveDiagram C
  a := actionMap
  unit := by
    ext c S
    apply Cosieve.ext
    intro d f
    change (∃ T ∈ ({S.restrict f} : Finset (Cosieve d)), T.arrows (𝟙 d)) ↔ S.arrows f
    simp only [Finset.mem_singleton, exists_eq_left, Cosieve.restrict, Category.comp_id]
  assoc := by
    ext c Z
    apply Cosieve.ext
    intro d f
    change (∃ S ∈ Z.join.app f, S.arrows (𝟙 d)) ↔
      ∃ S ∈ (Z.map actionMap).app f, S.arrows (𝟙 d)
    constructor
    · rintro ⟨S, member, h⟩
      obtain ⟨R, hR, hS⟩ := (CurrentGenerated.mem_join_iff Z f S).mp member
      refine ⟨action R, (CurrentGenerated.mem_map_iff actionMap Z f _).mpr ⟨R, hR, rfl⟩, ?_⟩
      exact ⟨S, hS, h⟩
    · rintro ⟨S, member, h⟩
      obtain ⟨R, hR, rfl⟩ := (CurrentGenerated.mem_map_iff actionMap Z f S).mp member
      obtain ⟨T, hT, current⟩ := h
      exact ⟨T, (CurrentGenerated.mem_join_iff Z f T).mpr ⟨R, hR, hT⟩, current⟩

/-- The carrier comparison preserves the full multiplication action. -/
noncomputable def freeOneIso :
    MinervaOrder.FutureEvidence.monad.free.obj (one C) ≅ algebra C :=
  Monad.Algebra.isoMk supportIso (by
    ext c Z
    apply Cosieve.ext
    intro d f
    change (∃ S ∈ (Z.map supportIso.hom).app f, S.arrows (𝟙 d)) ↔ (Z.join.app f).Nonempty
    constructor
    · rintro ⟨S, member, h⟩
      obtain ⟨R, hR, rfl⟩ := (CurrentGenerated.mem_map_iff supportIso.hom Z f S).mp member
      obtain ⟨x, hx⟩ := h
      exact ⟨x, (CurrentGenerated.mem_join_iff Z f x).mpr ⟨R, hR, hx⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨R, hR, member⟩ := (CurrentGenerated.mem_join_iff Z f x).mp hx
      exact ⟨support R, (CurrentGenerated.mem_map_iff supportIso.hom Z f _).mpr ⟨R, hR, rfl⟩,
        x, member⟩)

end Minerva.Experiments.FutureEvidence.ProfileClassifier

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.sourceDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.sourceDomain

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.partialAlong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.partialAlong

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.mem_partialAlong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.mem_partialAlong

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.classifyPartial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.classifyPartial

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.classifyPartial_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.classifyPartial_comp

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.partialMap_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.partialMap_isPullback

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.classifyPartial_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.classifyPartial_unique

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.cosieveDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.cosieveDiagram

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.one

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.toOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.toOne

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.truth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.domain

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.total_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.total_isPullback

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic_comp

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic_isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic_isPullback

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.characteristic_unique

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.classifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.classifier

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.cosieveProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.cosieveProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.mem_cosieveProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.mem_cosieveProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.support_cosieveProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.support_cosieveProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.cosieveProfile_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.cosieveProfile_support

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.supportIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.supportIso

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.action' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.action

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.actionMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.actionMap

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.algebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileClassifier.freeOneIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileClassifier.freeOneIso
