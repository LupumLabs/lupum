import MinervaOrder.FutureEvidenceDelayedBirth

/-!
# The thin submonad and partial elements over cosieves

A thin profile holds at most one value at every future arrow (`DiscardChart.Thin`). The
thin profiles of a value diagram form a subdiagram of the profile diagram (`thinDiagram`).
The unit profile is thin, and value transport and the multiplication keep thinness
(`FutureEvidenceSubsingleton`). So the thin profiles carry a monad (`thinMonad`), and the
inclusion is a monad morphism into the profile monad (`toProfileMonad`). Each component of
the inclusion is injective (`incl_injective`).

A partial element at a world `c` is a cosieve of arrows out of `c` and a compatible family of
values on it (`PartialElement`). Restriction moves both (`partialDiagram`). A thin profile is
its support cosieve with its unique value at each arrow of the support (`toPartial`). The
two diagrams are isomorphic (`thinIsoPartial`). The support of a thin profile is the value
cosieve of the identity display (`support_eq_valueCosieve`). A return has the full cosieve,
the empty profile has the empty cosieve, and a thin profile is a return exactly when its
support holds the identity arrow (`thin_return_iff_support_id`).

The delayed singleton of a value born along an epimorphism `fe` is the principal partial
element of `fe` (`delayed_eq_principal`); its support is the principal cosieve
(`delayed_support`). The union of two thin profiles is thin exactly when their partial
elements are compatible (`union_thin_iff_compatible`). For two delayed singletons this is the
birth agreement of `FutureEvidenceDelayedBirth` (`birthsAgree_iff_compatible`).

Pins use the injection diagram of `FutureEvidenceDiscardChart`. P1 has the full cosieve. P3
has the principal cosieve of the arrow `0 ⟶ 1` and is not a return. The partial elements of
P1 and P3 are not compatible, because their union is P2, which is not thin
(`p1_p3_not_compatible`).

Claims: the thin profiles form a submonad of the profile monad, and they are the partial
elements over cosieves, naturally in the world. Non-claims: no partial-map-classifier
universal property is stated; the module states no partial-element monad structure apart from
the transport along `thinIsoPartial`; no executable reading follows.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceDelayedBirth`. As in the other
modules of the family, the namespace is `FutureEvidence` followed by the rest of the module
name.
-/

namespace MinervaOrder.FutureEvidence.ThinMonad

open CategoryTheory DiscardChart

universe u

variable {C : Type u} [Category.{u} C] {A B D : C ⥤ Type u}

/-! ## Pointwise laws of the profile monad -/

private theorem mem_join {c d : C} (R : Behavior (FutureEvidence.diagram B) c) (f : c ⟶ d)
    (b : B.obj d) : b ∈ R.join.app f ↔ ∃ r ∈ R.app f, b ∈ r.app (𝟙 d) := by
  classical
  change b ∈ (R.app f).biUnion (fun r => r.app (𝟙 d)) ↔ _
  rw [Finset.mem_biUnion]

private theorem map_map {c : C} (R : Behavior A c) (θ : A ⟶ B) (ρ : B ⟶ D) :
    (R.map θ).map ρ = R.map (θ ≫ ρ) := by
  apply Behavior.ext_mem
  intro d f b
  simp only [CurrentGenerated.mem_map_iff]
  constructor
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨θ.app d a, ⟨a, ha, rfl⟩, rfl⟩

private theorem map_id {c : C} (R : Behavior A c) : R.map (𝟙 A) = R := by
  apply Behavior.ext_mem
  intro d f b
  rw [CurrentGenerated.mem_map_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hb
    exact ⟨b, hb, rfl⟩

private theorem join_map_map {c : C} (R : Behavior (FutureEvidence.diagram A) c) (θ : A ⟶ B) :
    (R.map (FutureEvidence.map θ)).join = R.join.map θ := by
  apply Behavior.ext_mem
  intro d f b
  rw [mem_join, CurrentGenerated.mem_map_iff]
  constructor
  · rintro ⟨r, hr, hb⟩
    obtain ⟨s, hs, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hr
    obtain ⟨a, ha, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp hb
    exact ⟨a, (mem_join R f a).mpr ⟨s, hs, ha⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨s, hs, ha⟩ := (mem_join R f a).mp ha
    exact ⟨s.map θ, (CurrentGenerated.mem_map_iff _ _ _ _).mpr ⟨s, hs, rfl⟩,
      (CurrentGenerated.mem_map_iff _ _ _ _).mpr ⟨a, ha, rfl⟩⟩

private theorem join_pure_apply {c : C} (R : Behavior A c) : (Behavior.pure R).join = R :=
  join_pure R

private theorem join_map_unit_apply {c : C} (R : Behavior A c) :
    (R.map (FutureEvidence.unit A)).join = R :=
  join_map_unit R

private theorem join_assoc_apply {c : C}
    (R : Behavior (FutureEvidence.diagram (FutureEvidence.diagram A)) c) :
    (R.map (multiplication A)).join = R.join.join :=
  join_associative R

/-! ## The thin subdiagram -/

/-- The thin profiles of a value diagram, with restriction. -/
def thinDiagram (A : C ⥤ Type u) : C ⥤ Type u where
  obj c := { R : Behavior A c // Thin R }
  map f := ↾fun R => ⟨R.1.restrict f, Behavior.Sub.restrict R.2 f⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact R.1.restrict_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Subtype.ext
    exact (R.1.restrict_comp f g).symm

/-- The inclusion of the thin profiles into all profiles. -/
def incl (A : C ⥤ Type u) : thinDiagram A ⟶ FutureEvidence.diagram A where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

/-- Each component of the inclusion is injective. -/
theorem incl_injective (A : C ⥤ Type u) (c : C) :
    Function.Injective ((incl A).app c) :=
  fun _ _ same => Subtype.ext same

/-- Value transport of thin profiles. -/
noncomputable def thinMap (θ : A ⟶ B) : thinDiagram A ⟶ thinDiagram B where
  app _ := ↾fun R => ⟨R.1.map θ, Behavior.Sub.map θ R.2⟩
  naturality _ _ _ := rfl

/-- The thin profile functor. -/
noncomputable def thinFunctor : (C ⥤ Type u) ⥤ (C ⥤ Type u) where
  obj := thinDiagram
  map := thinMap
  map_id A := by
    ext c R
    exact Subtype.ext (map_id R.1)
  map_comp θ ρ := by
    ext c R
    exact Subtype.ext (map_map R.1 θ ρ).symm

/-- The unit of the thin monad: the return of a value. -/
def thinUnit (A : C ⥤ Type u) : A ⟶ thinDiagram A where
  app _ := ↾fun a => ⟨Behavior.pure a, Behavior.pure_sub a⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    exact (Behavior.restrict_pure a f).symm

/-- An inner profile of a thin profile of thin profiles is thin. -/
theorem inner_thin {c : C} (R : Behavior (thinDiagram A) c) (d : C) (f : c ⟶ d)
    (r : Behavior A d) (member : r ∈ (R.map (incl A)).app f) : Thin r := by
  obtain ⟨s, -, rfl⟩ := (CurrentGenerated.mem_map_iff _ _ _ _).mp member
  exact s.2

/-- The multiplication of the thin monad: the profile multiplication after the inclusion. -/
noncomputable def thinMult (A : C ⥤ Type u) : thinDiagram (thinDiagram A) ⟶ thinDiagram A where
  app _ := ↾fun R => ⟨(R.1.map (incl A)).join,
    Behavior.Sub.join (Behavior.Sub.map (incl A) R.2) (inner_thin R.1)⟩
  naturality _ _ _ := rfl

/-- The unit of the thin monad, natural in the value diagram. -/
def thinUnitNat : 𝟭 (C ⥤ Type u) ⟶ thinFunctor where
  app := thinUnit
  naturality _ _ θ := by
    ext c a
    apply Subtype.ext
    exact (Behavior.map_pure θ a).symm

/-- The multiplication of the thin monad, natural in the value diagram. -/
noncomputable def thinMultNat : thinFunctor ⋙ thinFunctor ⟶ (thinFunctor : (C ⥤ Type u) ⥤ _) where
  app := thinMult
  naturality _ _ θ := by
    ext c R
    apply Subtype.ext
    change ((R.1.map (thinMap θ)).map (incl _)).join = ((R.1.map (incl _)).join).map θ
    rw [map_map, ← join_map_map, map_map]
    rfl

/-- The thin monad: thin profiles with return and the profile multiplication. -/
noncomputable def thinMonad : Monad (C ⥤ Type u) where
  toFunctor := thinFunctor
  η := thinUnitNat
  μ := thinMultNat
  assoc A := by
    ext c R
    apply Subtype.ext
    change ((R.1.map (thinMult A)).map (incl A)).join =
      (((R.1.map (incl (thinDiagram A))).join).map (incl A)).join
    rw [map_map, ← join_map_map]
    have same : thinMult A ≫ incl A =
        incl (thinDiagram A) ≫ FutureEvidence.map (incl A) ≫ multiplication A := rfl
    rw [same, ← map_map, ← map_map, join_assoc_apply]
  left_unit A := by
    ext c R
    apply Subtype.ext
    change ((Behavior.pure (B := thinDiagram A) R).map (incl A)).join = R.1
    rw [Behavior.map_pure]
    exact join_pure_apply R.1
  right_unit A := by
    ext c R
    apply Subtype.ext
    change ((R.1.map (thinUnit A)).map (incl A)).join = R.1
    rw [map_map]
    exact join_map_unit_apply R.1

/-- The inclusion as a natural transformation of functors. -/
def inclNat : (thinFunctor : (C ⥤ Type u) ⥤ _) ⟶ FutureEvidence.functor where
  app := incl
  naturality _ _ _ := rfl

/-- The inclusion is a monad morphism into the profile monad. -/
noncomputable def toProfileMonad : MonadHom (thinMonad (C := C)) FutureEvidence.monad where
  toNatTrans := inclNat
  app_η _ := by
    ext c a
    rfl
  app_μ _ := by
    ext c R
    rfl

/-- The monad morphism is the inclusion at every component. -/
theorem toProfileMonad_app (A : C ⥤ Type u) (c : C) (R : (thinDiagram A).obj c) :
    (toProfileMonad.app A).app c R = R.1 := rfl

/-! ## Partial elements over cosieves -/

/-- A partial element: a cosieve of arrows and a compatible family of values on it. -/
structure PartialElement (A : C ⥤ Type u) (c : C) where
  support : Cosieve c
  value : ∀ {d : C} (f : c ⟶ d), support.arrows f → A.obj d
  compatible : ∀ {d e : C} (f : c ⟶ d) (g : d ⟶ e) (h : support.arrows f),
    A.map g (value f h) = value (f ≫ g) (support.closed g h)

namespace PartialElement

variable {c : C}

/-- The value of a partial element depends only on the arrow. -/
theorem value_congr (P : PartialElement A c) {d : C} {f f' : c ⟶ d} (same : f = f')
    (h : P.support.arrows f) (h' : P.support.arrows f') : P.value f h = P.value f' h' := by
  subst same
  rfl

/-- Two partial elements with the same support and the same values are equal. -/
theorem ext {P Q : PartialElement A c}
    (support : ∀ (d : C) (f : c ⟶ d), P.support.arrows f ↔ Q.support.arrows f)
    (value : ∀ (d : C) (f : c ⟶ d) (h : P.support.arrows f) (h' : Q.support.arrows f),
      P.value f h = Q.value f h') : P = Q := by
  obtain ⟨S, v, cv⟩ := P
  obtain ⟨T, w, cw⟩ := Q
  obtain rfl : S = T := Cosieve.ext support
  obtain rfl : @v = @w := by
    funext d f h
    exact value d f h h
  rfl

/-- Restriction of a partial element along an arrow. -/
def restrict (P : PartialElement A c) {d : C} (f : c ⟶ d) : PartialElement A d where
  support := P.support.restrict f
  value g h := P.value (f ≫ g) h
  compatible g k h := (P.compatible (f ≫ g) k h).trans
    (P.value_congr (Category.assoc f g k) _ _)

/-- Two partial elements are compatible when they agree on their common support. -/
def Compatible (P Q : PartialElement A c) : Prop :=
  ∀ {d : C} (f : c ⟶ d) (hP : P.support.arrows f) (hQ : Q.support.arrows f),
    P.value f hP = Q.value f hQ

end PartialElement

/-- The partial elements of a value diagram, with restriction. -/
def partialDiagram (A : C ⥤ Type u) : C ⥤ Type u where
  obj := PartialElement A
  map f := ↾fun P => P.restrict f
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro P
    change P.restrict (𝟙 c) = P
    apply PartialElement.ext
    · intro d g
      change P.support.arrows (𝟙 c ≫ g) ↔ _
      rw [Category.id_comp]
    · intro d g h h'
      exact P.value_congr (Category.id_comp g) h h'
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro P
    change P.restrict (f ≫ g) = (P.restrict f).restrict g
    apply PartialElement.ext
    · intro e k
      change P.support.arrows ((f ≫ g) ≫ k) ↔ P.support.arrows (f ≫ g ≫ k)
      rw [Category.assoc]
    · intro e k h h'
      exact P.value_congr (Category.assoc f g k) h h'

/-! ## Thin profiles are partial elements -/

/-- The support of a profile: the arrows with a value. -/
def support {c : C} (R : Behavior A c) : Cosieve c where
  arrows f := (R.app f).Nonempty
  closed g := by
    rintro ⟨a, ha⟩
    exact ⟨_, R.transport _ g ha⟩

/-- The support of a profile is the value cosieve of the identity display. -/
theorem support_eq_valueCosieve {c : C} (R : Behavior A c) :
    support R = valueCosieve (𝟙 A) R :=
  Cosieve.ext fun _ _ => Iff.rfl

/-- Two values of a thin profile at one arrow are equal. -/
theorem thin_unique {c d : C} {R : Behavior A c} (thin : Thin R) {f : c ⟶ d} {a b : A.obj d}
    (ha : a ∈ R.app f) (hb : b ∈ R.app f) : a = b :=
  Finset.card_le_one.mp (thin d f) a ha b hb

/-- The partial element of a thin profile. -/
noncomputable def toPartial {c : C} (R : (thinDiagram A).obj c) : PartialElement A c where
  support := support R.1
  value _ h := h.choose
  compatible f g h := thin_unique R.2 (R.1.transport f g h.choose_spec)
    ((support R.1).closed g h).choose_spec

/-- The value of the partial element is the value of the profile. -/
theorem toPartial_value_mem {c d : C} (R : (thinDiagram A).obj c) (f : c ⟶ d)
    (h : (toPartial R).support.arrows f) : (toPartial R).value f h ∈ R.1.app f :=
  h.choose_spec

/-- Any value of the profile at an arrow is the value of the partial element. -/
theorem toPartial_value_eq {c d : C} (R : (thinDiagram A).obj c) {f : c ⟶ d} {a : A.obj d}
    (member : a ∈ R.1.app f) : (toPartial R).value f ⟨a, member⟩ = a :=
  thin_unique R.2 (toPartial_value_mem R f _) member

open Classical in
/-- The profile of a partial element: its value inside the support, nothing outside. -/
noncomputable def ofPartial {c : C} (P : PartialElement A c) : Behavior A c where
  app f := if h : P.support.arrows f then {P.value f h} else ∅
  transport := by
    intro d e f g b member
    by_cases inside : P.support.arrows f
    · rw [dif_pos inside, Finset.mem_singleton] at member
      rw [dif_pos (P.support.closed g inside), Finset.mem_singleton, member]
      exact P.compatible f g inside
    · rw [dif_neg inside] at member
      exact absurd member (Finset.notMem_empty b)

/-- Membership in the profile of a partial element. -/
theorem mem_ofPartial {c d : C} (P : PartialElement A c) (f : c ⟶ d) (b : A.obj d) :
    b ∈ (ofPartial P).app f ↔ ∃ h : P.support.arrows f, P.value f h = b := by
  classical
  change b ∈ (if h : P.support.arrows f then {P.value f h} else ∅) ↔ _
  by_cases inside : P.support.arrows f
  · rw [dif_pos inside, Finset.mem_singleton]
    exact ⟨fun same => ⟨inside, same.symm⟩, fun ⟨_, same⟩ => same.symm⟩
  · rw [dif_neg inside]
    exact ⟨fun member => absurd member (Finset.notMem_empty b),
      fun ⟨h, _⟩ => absurd h inside⟩

/-- The profile of a partial element is thin. -/
theorem ofPartial_thin {c : C} (P : PartialElement A c) : Thin (ofPartial P) := by
  intro d f
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨h, rfl⟩ := (mem_ofPartial P f a).mp ha
  obtain ⟨h', rfl⟩ := (mem_ofPartial P f b).mp hb
  rfl

/-- Restriction commutes with the partial element of a thin profile. -/
theorem toPartial_restrict {c d : C} (R : (thinDiagram A).obj c) (f : c ⟶ d) :
    toPartial ((thinDiagram A).map f R) = (toPartial R).restrict f := by
  apply PartialElement.ext
  · intro e g
    exact Iff.rfl
  · intro e g h h'
    exact thin_unique R.2 (toPartial_value_mem ((thinDiagram A).map f R) g h)
      (toPartial_value_mem R (f ≫ g) h')

/-- Restriction commutes with the profile of a partial element. -/
theorem ofPartial_restrict {c d : C} (P : PartialElement A c) (f : c ⟶ d) :
    ofPartial (P.restrict f) = (ofPartial P).restrict f := by
  apply Behavior.ext_mem
  intro e g b
  change b ∈ (ofPartial (P.restrict f)).app g ↔ b ∈ (ofPartial P).app (f ≫ g)
  rw [mem_ofPartial, mem_ofPartial]
  exact Iff.rfl

/-- The profile of the partial element of a thin profile is the profile. -/
theorem ofPartial_toPartial {c : C} (R : (thinDiagram A).obj c) : ofPartial (toPartial R) = R.1 := by
  apply Behavior.ext_mem
  intro d f b
  rw [mem_ofPartial]
  constructor
  · rintro ⟨h, rfl⟩
    exact toPartial_value_mem R f h
  · intro member
    exact ⟨⟨b, member⟩, toPartial_value_eq R member⟩

/-- The partial element of the profile of a partial element is the partial element. -/
theorem toPartial_ofPartial {c : C} (P : PartialElement A c) :
    toPartial ⟨ofPartial P, ofPartial_thin P⟩ = P := by
  apply PartialElement.ext
  · intro d f
    constructor
    · rintro ⟨b, hb⟩
      exact ((mem_ofPartial P f b).mp hb).1
    · intro h
      exact ⟨P.value f h, (mem_ofPartial P f _).mpr ⟨h, rfl⟩⟩
  · intro d f h h'
    obtain ⟨h'', same⟩ := (mem_ofPartial P f _).mp (toPartial_value_mem ⟨ofPartial P, _⟩ f h)
    exact same.symm.trans (P.value_congr rfl h'' h')

/-- Thin profiles are partial elements over cosieves, naturally in the world. -/
noncomputable def thinIsoPartial (A : C ⥤ Type u) : thinDiagram A ≅ partialDiagram A where
  hom := {
    app _ := ↾toPartial
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext
      intro R
      exact toPartial_restrict R f }
  inv := {
    app _ := ↾fun P => ⟨ofPartial P, ofPartial_thin P⟩
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext
      intro P
      exact Subtype.ext (ofPartial_restrict P f) }
  hom_inv_id := by
    ext c R
    exact Subtype.ext (ofPartial_toPartial R)
  inv_hom_id := by
    ext c P
    exact toPartial_ofPartial P

/-! ## Returns, the empty profile, and delayed singletons -/

/-- The partial element of a return has the full cosieve. -/
theorem pure_support {c : C} (a : A.obj c) :
    (toPartial ((thinUnit A).app c a)).support = Cosieve.top c := by
  ext d f
  exact ⟨fun _ => trivial, fun _ => ⟨A.map f a, Finset.mem_singleton_self _⟩⟩

/-- The partial element of the empty profile has the empty cosieve. -/
theorem empty_support {c : C} :
    (toPartial (⟨Behavior.empty, Behavior.empty_sub⟩ : (thinDiagram A).obj c)).support =
      Cosieve.bot c := by
  ext d f
  exact ⟨fun ⟨b, hb⟩ => Finset.notMem_empty b hb, fun h => h.elim⟩

/-- A thin profile is a return exactly when its support holds the identity arrow. -/
theorem thin_return_iff_support_id {c : C} (R : (thinDiagram A).obj c) :
    (∃ a, R.1 = Behavior.pure a) ↔ (toPartial R).support.arrows (𝟙 c) := by
  constructor
  · rintro ⟨a, same⟩
    refine ⟨a, ?_⟩
    rw [same, Behavior.pure_current]
    exact Finset.mem_singleton_self a
  · rintro ⟨a, member⟩
    exact ⟨a, thin_current_eq_pure R.1 R.2 a member⟩

/-- The principal cosieve of an arrow: the arrows that factor through it. -/
def principal {c d : C} (fe : c ⟶ d) : Cosieve c where
  arrows f := ∃ k, fe ≫ k = f
  closed g := by
    rintro ⟨k, rfl⟩
    exact ⟨k ≫ g, (Category.assoc _ _ _).symm⟩

/-- The principal partial element of a value born along an epimorphism. -/
noncomputable def principalElement {c d : C} (fe : c ⟶ d) [Epi fe] (v : B.obj d) :
    PartialElement B c where
  support := principal fe
  value _ h := B.map h.choose v
  compatible f g h := by
    have factor := ((principal fe).closed g h).choose_spec
    have first := h.choose_spec
    have same : h.choose ≫ g = ((principal fe).closed g h).choose :=
      (cancel_epi fe).mp (by rw [factor, ← Category.assoc, first])
    rw [← B.map_comp_apply, same]

/-- The thin profile of a delayed singleton. -/
noncomputable def delayedThin {c d : C} (fe : c ⟶ d) [Epi fe] (v : B.obj d) :
    (thinDiagram B).obj c :=
  ⟨delayed fe v, delayed_sub fe v⟩

/-- The support of a delayed singleton is the principal cosieve of its birth arrow. -/
theorem delayed_support {c d : C} (fe : c ⟶ d) [Epi fe] (v : B.obj d) :
    (toPartial (delayedThin fe v)).support = principal fe := by
  ext e f
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨k, fac, -⟩ := (mem_delayed fe v f b).mp hb
    exact ⟨k, fac⟩
  · rintro ⟨k, fac⟩
    exact ⟨B.map k v, (mem_delayed fe v f _).mpr ⟨k, fac, rfl⟩⟩

/-- The delayed singleton is the principal partial element of its birth arrow. -/
theorem delayed_eq_principal {c d : C} (fe : c ⟶ d) [Epi fe] (v : B.obj d) :
    toPartial (delayedThin fe v) = principalElement fe v := by
  apply PartialElement.ext
  · intro e f
    rw [delayed_support]
    exact Iff.rfl
  · intro e f h h'
    apply thin_unique (delayed_sub fe v) (toPartial_value_mem (delayedThin fe v) f h)
    exact (mem_delayed fe v f _).mpr ⟨h'.choose, h'.choose_spec, rfl⟩

/-! ## Compatibility -/

/-- The union of two thin profiles is thin exactly when their partial elements are
compatible. -/
theorem union_thin_iff_compatible {c : C} (R S : (thinDiagram A).obj c) :
    Thin (R.1.union S.1) ↔ (toPartial R).Compatible (toPartial S) := by
  constructor
  · intro thin d f hR hS
    exact thin_unique thin
      ((CurrentGenerated.mem_union_iff _ _ _ _).mpr (Or.inl (toPartial_value_mem R f hR)))
      ((CurrentGenerated.mem_union_iff _ _ _ _).mpr (Or.inr (toPartial_value_mem S f hS)))
  · intro compatible d f
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rcases (CurrentGenerated.mem_union_iff _ _ _ _).mp ha with ha | ha <;>
      rcases (CurrentGenerated.mem_union_iff _ _ _ _).mp hb with hb | hb
    · exact thin_unique R.2 ha hb
    · rw [← toPartial_value_eq R ha, ← toPartial_value_eq S hb]
      exact compatible f _ _
    · rw [← toPartial_value_eq S ha, ← toPartial_value_eq R hb]
      exact (compatible f _ _).symm
    · exact thin_unique S.2 ha hb

/-- Two births agree on every common future exactly when their partial elements are
compatible. -/
theorem birthsAgree_iff_compatible {c d₁ d₂ : C} (f₁ : c ⟶ d₁) [Epi f₁] (f₂ : c ⟶ d₂)
    [Epi f₂] (v₁ : B.obj d₁) (v₂ : B.obj d₂) :
    BirthsAgree f₁ f₂ v₁ v₂ ↔
      (toPartial (delayedThin f₁ v₁)).Compatible (toPartial (delayedThin f₂ v₂)) :=
  (union_delayed_sub_iff f₁ f₂ v₁ v₂).symm.trans
    (union_thin_iff_compatible (delayedThin f₁ v₁) (delayedThin f₂ v₂))

/-! ## Pins on the injection diagram -/

open RestrictedEvidence.Examples (World step)

/-- P1 as a thin profile. -/
noncomputable def thinP1 : (thinDiagram injection).obj 0 := ⟨p1, p1_thin⟩

/-- P3 as a thin profile. -/
noncomputable def thinP3 : (thinDiagram injection).obj 0 := ⟨p3, p3_thin⟩

/-- P1 has the full cosieve. -/
theorem p1_support : (toPartial thinP1).support = Cosieve.top 0 :=
  pure_support (A := injection) (c := 0) ()

/-- P3 has the principal cosieve of the arrow `0 ⟶ 1`. -/
theorem p3_support : (toPartial thinP3).support = principal step := by
  ext d f
  constructor
  · rintro ⟨b, hb⟩
    change b ∈ (late true).app f at hb
    simp only [late] at hb
    split_ifs at hb with le
    · exact ⟨homOfLE le, Subsingleton.elim _ _⟩
    · exact absurd hb (Finset.notMem_empty b)
  · rintro ⟨k, rfl⟩
    refine ⟨injection.map k true, ?_⟩
    change _ ∈ (late true).app (step ≫ k)
    have member := (late true).transport step k (b := true) (by
      rw [late_step]
      exact Finset.mem_singleton_self _)
    exact member

/-- P3 is not a return: its support misses the identity arrow. -/
theorem p3_support_not_id : ¬ (toPartial thinP3).support.arrows (𝟙 0) :=
  fun h => p3_not_return ((thin_return_iff_support_id thinP3).mpr h)

/-- The partial elements of P1 and P3 are not compatible: their union is P2. -/
theorem p1_p3_not_compatible : ¬ (toPartial thinP1).Compatible (toPartial thinP3) :=
  fun compatible => p2_not_thin ((union_thin_iff_compatible thinP1 thinP3).mpr compatible)

end MinervaOrder.FutureEvidence.ThinMonad

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinDiagram

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.incl

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.incl_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.incl_injective

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinMap

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinFunctor

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinUnit

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.inner_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.inner_thin

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinMult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinMult

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinUnitNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinUnitNat

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinMultNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinMultNat

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinMonad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinMonad

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.inclNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.inclNat

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.toProfileMonad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.toProfileMonad

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.toProfileMonad_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.toProfileMonad_app

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.PartialElement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.PartialElement

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.PartialElement.value_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.PartialElement.value_congr

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.PartialElement.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.PartialElement.ext

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.PartialElement.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.PartialElement.restrict

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.PartialElement.Compatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.PartialElement.Compatible

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.partialDiagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.partialDiagram

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.support

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.support_eq_valueCosieve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.support_eq_valueCosieve

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thin_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thin_unique

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.toPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.toPartial

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.toPartial_value_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.toPartial_value_mem

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.toPartial_value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.toPartial_value_eq

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.ofPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.ofPartial

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.mem_ofPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.mem_ofPartial

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.ofPartial_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.ofPartial_thin

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.toPartial_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.toPartial_restrict

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.ofPartial_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.ofPartial_restrict

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.ofPartial_toPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.ofPartial_toPartial

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.toPartial_ofPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.toPartial_ofPartial

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinIsoPartial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinIsoPartial

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.pure_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.pure_support

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.empty_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.empty_support

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thin_return_iff_support_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thin_return_iff_support_id

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.principal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.principal

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.principalElement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.principalElement

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.delayedThin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.delayedThin

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.delayed_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.delayed_support

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.delayed_eq_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.delayed_eq_principal

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.union_thin_iff_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.union_thin_iff_compatible

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.birthsAgree_iff_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.birthsAgree_iff_compatible

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinP1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinP1

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.thinP3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.thinP3

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.p1_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.p1_support

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.p3_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.p3_support

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.p3_support_not_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.p3_support_not_id

/-- info: 'MinervaOrder.FutureEvidence.ThinMonad.p1_p3_not_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThinMonad.p1_p3_not_compatible
