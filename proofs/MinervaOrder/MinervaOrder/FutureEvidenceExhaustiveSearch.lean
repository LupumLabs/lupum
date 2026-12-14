import MinervaOrder.FutureEvidenceAlgebraOrder

/-!
# Exhaustive search is the ordered Kleisli right adjoint of a pure display

A strict program is a natural map into the profile diagram. Programs between two
value diagrams are ordered by inclusion of profiles at every input. Kleisli
composition is monotone in both arguments for this order.

A pure display `p : E ⟶ A` is enumerable when every component fiber is a finite
set. Exhaustive search `p†` returns, at the future arrow `f`, the whole fiber
over the transported input. The search is a strict program with no further
hypothesis, because every arrow of the base is a world arrow here: a witness
that is absent now and present later is legal, and no surjectivity of transport
is used.

The pure program of `p` and the search are adjoint in the ordered Kleisli
category. Composition `⋆` is written in diagrammatic order. The equivalent
residual form says that `k ⋆ p†` is the greatest
program whose projection is below `k`. The converse holds: a program that is an
ordered right adjoint of the pure program of `p` has the fibers of `p` as its
current components. It is then equal to the search, and the fibers are finite.

Search composes contravariantly, `(q ≫ p)† = p† ⋆ q†`. The counit is an equality
exactly when `p` is surjective at every world. That is branch coverage, and it
is separate from typedness.

Boundary: the base category has world arrows only. The refinement direction of
the signed indexing category, and its fiber-surjectivity condition, are not
modeled in this module.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A B D E G : C ⥤ Type u}

/-- Membership in a component of a transported profile. -/
theorem Behavior.mem_map (θ : B ⟶ D) {c d : C} (R : Behavior B c) (f : c ⟶ d) (y : D.obj d) :
    y ∈ (R.map θ).app f ↔ ∃ b ∈ R.app f, θ.app d b = y := by
  classical
  change y ∈ (R.app f).image (θ.app d) ↔ _
  rw [Finset.mem_image]

/-- Membership in a component of a multiplied profile. -/
theorem Behavior.mem_join {c d : C} (R : Behavior (diagram B) c) (f : c ⟶ d) (b : B.obj d) :
    b ∈ R.join.app f ↔ ∃ r ∈ R.app f, b ∈ r.app (𝟙 d) := by
  classical
  change b ∈ (R.app f).biUnion (fun r => r.app (𝟙 d)) ↔ _
  rw [Finset.mem_biUnion]

/-- A strict program: a natural map into the profile diagram. -/
abbrev Program (D A : C ⥤ Type u) := D ⟶ diagram A

namespace Program

/-- The hom order of the Kleisli category: inclusion of profiles at every input. -/
def Le (k l : Program D A) : Prop :=
  ∀ (c : C) (x : D.obj c), (k.app c x).Included (l.app c x)

theorem Le.refl (k : Program D A) : Le k k := fun c x => Behavior.Included.refl (k.app c x)

theorem Le.trans {k l m : Program D A} (left : Le k l) (right : Le l m) : Le k m :=
  fun c x => (left c x).trans (right c x)

theorem Le.antisymm {k l : Program D A} (left : Le k l) (right : Le l k) : k = l := by
  ext c x
  exact (left c x).antisymm (right c x)

/-- Programs with the same results at every input and every future arrow are equal. -/
theorem ext_mem {k l : Program D A}
    (same : ∀ (c d : C) (x : D.obj c) (f : c ⟶ d) (a : A.obj d),
      a ∈ (k.app c x).app f ↔ a ∈ (l.app c x).app f) : k = l :=
  Le.antisymm (fun c x d f a member => (same c d x f a).mp member)
    (fun c x d f a member => (same c d x f a).mpr member)

/-- The pure program of a value map. -/
def pure (p : D ⟶ A) : Program D A := p ≫ unit A

/-- Kleisli composition in diagrammatic order: run `k`, then run `l` on every result. -/
noncomputable def star (k : Program D A) (l : Program A B) : Program D B :=
  k ≫ map l ≫ multiplication B

@[inherit_doc] scoped infixl:70 " ⋆ " => Program.star

/-- A result of a composite at a future arrow comes from an intermediate result at that
arrow, and from the current component of the second program there. -/
theorem mem_star (k : Program D A) (l : Program A B) {c d : C} (x : D.obj c) (f : c ⟶ d)
    (b : B.obj d) :
    b ∈ ((k ⋆ l).app c x).app f ↔ ∃ a ∈ (k.app c x).app f, b ∈ (l.app d a).app (𝟙 d) := by
  change b ∈ ((k.app c x).map l).join.app f ↔ _
  rw [Behavior.mem_join]
  constructor
  · rintro ⟨r, hr, hb⟩
    obtain ⟨a, ha, rfl⟩ := (Behavior.mem_map l (k.app c x) f r).mp hr
    exact ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨l.app d a, (Behavior.mem_map l (k.app c x) f _).mpr ⟨a, ha, rfl⟩, hb⟩

/-- A result of a pure program is the transported image of the input. -/
theorem mem_pure (p : D ⟶ A) {c d : C} (x : D.obj c) (f : c ⟶ d) (a : A.obj d) :
    a ∈ ((pure p).app c x).app f ↔ a = A.map f (p.app c x) :=
  Behavior.pure_app_mem (p.app c x) f a

/-- A result of a projected program. -/
theorem mem_map (k : Program D E) (p : E ⟶ A) {c d : C} (x : D.obj c) (f : c ⟶ d)
    (a : A.obj d) :
    a ∈ ((k ≫ map p).app c x).app f ↔ ∃ e ∈ (k.app c x).app f, p.app d e = a :=
  Behavior.mem_map p (k.app c x) f a

/-- Strictness read at one component: the current component at the transported input is the
component at the arrow. -/
theorem app_current (k : Program D A) {c d : C} (x : D.obj c) (f : c ⟶ d) :
    (k.app d (D.map f x)).app (𝟙 d) = (k.app c x).app f := by
  have natural := congrArg (fun R : Behavior A d => R.app (𝟙 d)) (k.naturality_apply f x)
  change (k.app d (D.map f x)).app (𝟙 d) = (k.app c x).app (f ≫ 𝟙 d) at natural
  rwa [Category.comp_id] at natural

/-- Post-composition with a pure program is projection of the results. -/
theorem star_pure (k : Program D E) (p : E ⟶ A) : k ⋆ pure p = k ≫ map p := by
  apply ext_mem
  intro c d x f a
  rw [mem_star, mem_map]
  constructor
  · rintro ⟨e, he, ha⟩
    rw [mem_pure, A.map_id_apply] at ha
    exact ⟨e, he, ha.symm⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨e, he, ?_⟩
    rw [mem_pure, A.map_id_apply]

/-- Pre-composition with a pure program is substitution of the input. -/
theorem pure_star (p : D ⟶ A) (l : Program A B) : pure p ⋆ l = p ≫ l := by
  apply ext_mem
  intro c d x f b
  rw [mem_star]
  change _ ↔ b ∈ (l.app c (p.app c x)).app f
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [mem_pure] at ha
    subst ha
    rwa [app_current] at hb
  · intro hb
    refine ⟨A.map f (p.app c x), (mem_pure p x f _).mpr rfl, ?_⟩
    rwa [app_current]

/-- Kleisli composition is associative. -/
theorem star_assoc (k : Program D A) (l : Program A B) (m : Program B G) :
    (k ⋆ l) ⋆ m = k ⋆ (l ⋆ m) := by
  apply ext_mem
  intro c d x f g
  rw [mem_star, mem_star]
  simp only [mem_star]
  constructor
  · rintro ⟨b, ⟨a, ha, hb⟩, hg⟩
    exact ⟨a, ha, b, hb, hg⟩
  · rintro ⟨a, ha, b, hb, hg⟩
    exact ⟨b, ⟨a, ha, hb⟩, hg⟩

/-- Kleisli composition is monotone in both arguments. -/
theorem star_mono {k k' : Program D A} {l l' : Program A B} (first : Le k k')
    (second : Le l l') : Le (k ⋆ l) (k' ⋆ l') := by
  intro c x d f b member
  rw [mem_star] at member ⊢
  obtain ⟨a, ha, hb⟩ := member
  exact ⟨a, first c x d f ha, second d a d (𝟙 d) hb⟩

/-- Substitution of the input is monotone. -/
theorem comp_mono (σ : G ⟶ D) {k l : Program D A} (below : Le k l) : Le (σ ≫ k) (σ ≫ l) :=
  fun c x => below c (σ.app c x)

end Program

/-- An enumeration of a pure display: a finite fiber over every value, at every world. No
condition relates the fibers of different worlds. -/
structure Enumeration (p : E ⟶ A) where
  fiber : ∀ (c : C), A.obj c → Finset (E.obj c)
  mem_fiber : ∀ (c : C) (a : A.obj c) (e : E.obj c), e ∈ fiber c a ↔ p.app c e = a

namespace Enumeration

open Program

variable {p : E ⟶ A} (enum : Enumeration p)

/-- Two enumerations of one display are equal: the fibers are determined. -/
theorem unique (other : Enumeration p) : enum = other := by
  cases enum with
  | mk fiber mem =>
    cases other with
    | mk fiber' mem' =>
      congr
      funext c a
      ext e
      rw [mem, mem']

/-- Exhaustive search: at a future arrow, the whole fiber over the transported input. -/
def search : Program A E where
  app c := ↾fun a => {
    app := fun {d} f => enum.fiber d (A.map f a)
    transport := by
      intro d e f g w member
      rw [enum.mem_fiber] at member ⊢
      rw [p.naturality_apply, member, A.map_comp_apply]
  }
  naturality c d f := by
    ext a
    apply Behavior.ext
    intro e g
    change enum.fiber e (A.map g (A.map f a)) = enum.fiber e (A.map (f ≫ g) a)
    rw [A.map_comp_apply]

theorem mem_search {c d : C} (a : A.obj c) (f : c ⟶ d) (e : E.obj d) :
    e ∈ (enum.search.app c a).app f ↔ p.app d e = A.map f a :=
  enum.mem_fiber d (A.map f a) e

/-- The unit of the adjunction: every witness is found by the search over its own image. -/
theorem unit_le : Le (pure (𝟙 E)) (pure p ⋆ enum.search) := by
  intro c e d f w member
  rw [mem_pure] at member
  subst member
  rw [pure_star]
  change E.map f ((𝟙 E : E ⟶ E).app c e) ∈ (enum.search.app c (p.app c e)).app f
  rw [mem_search]
  exact p.naturality_apply f e

/-- The counit of the adjunction: every found witness projects to the input. The inequality
is strict at an input with an empty fiber. -/
theorem counit_le : Le (enum.search ⋆ pure p) (pure (𝟙 A)) := by
  intro c a d f b member
  rw [star_pure, mem_map] at member
  obtain ⟨e, he, rfl⟩ := member
  rw [mem_search] at he
  rw [mem_pure]
  exact he

/-- The greatest safe typed lifting of a program along the display. -/
noncomputable def lift (k : Program D A) : Program D E := k ⋆ enum.search

/-- A result of the lifting: a witness whose projection is a result of the program. -/
theorem mem_lift (k : Program D A) {c d : C} (x : D.obj c) (f : c ⟶ d) (e : E.obj d) :
    e ∈ ((enum.lift k).app c x).app f ↔ p.app d e ∈ (k.app c x).app f := by
  change e ∈ ((k ⋆ enum.search).app c x).app f ↔ _
  rw [mem_star]
  constructor
  · rintro ⟨a, ha, he⟩
    rw [mem_search, A.map_id_apply] at he
    rwa [he]
  · intro member
    refine ⟨p.app d e, member, ?_⟩
    rw [mem_search, A.map_id_apply]

/-- The residual form of the adjunction. The projection of `l` is below `k` exactly when `l`
is below the lifting of `k`. The lifting is therefore the greatest safe program. -/
theorem map_le_iff_le_lift (l : Program D E) (k : Program D A) :
    Le (l ⋆ pure p) k ↔ Le l (enum.lift k) := by
  rw [star_pure]
  constructor
  · intro below c x d f e member
    rw [mem_lift]
    exact below c x d f ((mem_map l p x f _).mpr ⟨e, member, rfl⟩)
  · intro below c x d f a member
    obtain ⟨e, he, rfl⟩ := (mem_map l p x f a).mp member
    exact (enum.mem_lift k x f e).mp (below c x d f he)

/-- The lifting is safe: its projection is below the program. -/
theorem lift_safe (k : Program D A) : Le (enum.lift k ⋆ pure p) k :=
  (enum.map_le_iff_le_lift (enum.lift k) k).mpr (Le.refl _)

/-- The lifting is monotone. -/
theorem lift_mono {k k' : Program D A} (below : Le k k') : Le (enum.lift k) (enum.lift k') :=
  star_mono below (Le.refl _)

/-- The lifting commutes with substitution of the input, as an equality. -/
theorem lift_comp (σ : G ⟶ D) (k : Program D A) : enum.lift (σ ≫ k) = σ ≫ enum.lift k := rfl

/-- Branch coverage: the projection of the lifting returns the program exactly when every
result of the program has an inhabited fiber. -/
theorem lift_covering_iff (k : Program D A) :
    enum.lift k ⋆ pure p = k ↔
      ∀ (c d : C) (x : D.obj c) (f : c ⟶ d), ∀ a ∈ (k.app c x).app f, ∃ e, p.app d e = a := by
  constructor
  · intro same c d x f a member
    rw [← same, star_pure, mem_map] at member
    obtain ⟨e, -, he⟩ := member
    exact ⟨e, he⟩
  · intro covered
    apply Le.antisymm (enum.lift_safe k)
    intro c x d f a member
    obtain ⟨e, rfl⟩ := covered c d x f a member
    rw [star_pure, mem_map]
    exact ⟨e, (enum.mem_lift k x f e).mpr member, rfl⟩

/-- The counit is an equality exactly when the display is surjective at every world. -/
theorem counit_eq_iff : enum.search ⋆ pure p = pure (𝟙 A) ↔
    ∀ (c : C) (a : A.obj c), ∃ e, p.app c e = a := by
  have covering := enum.lift_covering_iff (pure (𝟙 A))
  change enum.search ⋆ pure p = pure (𝟙 A) ↔ _
  have same : enum.lift (pure (𝟙 A)) = enum.search := by
    change pure (𝟙 A) ⋆ enum.search = enum.search
    rw [pure_star]
    rfl
  rw [same] at covering
  rw [covering]
  constructor
  · intro covered c a
    have step := covered c c a (𝟙 c) (A.map (𝟙 c) a) ((mem_pure (𝟙 A) a (𝟙 c) _).mpr rfl)
    rwa [A.map_id_apply] at step
  · intro surjective c d x f a _
    exact surjective d a

end Enumeration

namespace Program

/-- An ordered Kleisli right adjoint of the pure program of a display, given by its unit and
counit inequalities. -/
structure RightAdjoint (p : E ⟶ A) (r : Program A E) : Prop where
  unit_le : Le (pure (𝟙 E)) (pure p ⋆ r)
  counit_le : Le (r ⋆ pure p) (pure (𝟙 A))

variable {p : E ⟶ A} {r : Program A E}

/-- The current component of a right adjoint is the fiber. -/
theorem RightAdjoint.mem_current (adjoint : RightAdjoint p r) (c : C) (a : A.obj c)
    (e : E.obj c) : e ∈ (r.app c a).app (𝟙 c) ↔ p.app c e = a := by
  constructor
  · intro member
    have projected : p.app c e ∈ ((r ⋆ pure p).app c a).app (𝟙 c) := by
      rw [star_pure, mem_map]
      exact ⟨e, member, rfl⟩
    have step := adjoint.counit_le c a c (𝟙 c) projected
    rwa [mem_pure, A.map_id_apply] at step
  · intro same
    have found : e ∈ ((pure (𝟙 E)).app c e).app (𝟙 c) := by
      rw [mem_pure, E.map_id_apply]
      rfl
    have step := adjoint.unit_le c e c (𝟙 c) found
    rw [pure_star] at step
    change e ∈ (r.app c (p.app c e)).app (𝟙 c) at step
    rwa [same] at step

/-- A right adjoint forces finite fibers: its current components enumerate them. -/
def RightAdjoint.enumeration (adjoint : RightAdjoint p r) : Enumeration p where
  fiber c a := (r.app c a).app (𝟙 c)
  mem_fiber := adjoint.mem_current

/-- A right adjoint is the exhaustive search. -/
theorem RightAdjoint.eq_search (adjoint : RightAdjoint p r) :
    r = adjoint.enumeration.search := by
  ext c a
  apply Behavior.ext
  intro d f
  exact (app_current r a f).symm

/-- A right adjoint is the search of every enumeration. -/
theorem RightAdjoint.eq_search_of (adjoint : RightAdjoint p r) (enum : Enumeration p) :
    r = enum.search := by
  rw [adjoint.eq_search, adjoint.enumeration.unique enum]

end Program

namespace Enumeration

open Program

/-- The search is a right adjoint. -/
theorem rightAdjoint {p : E ⟶ A} (enum : Enumeration p) : RightAdjoint p enum.search :=
  ⟨enum.unit_le, enum.counit_le⟩

/-- Exact classification: a display has an ordered Kleisli right adjoint exactly when it has
an enumeration. -/
theorem nonempty_iff_exists_rightAdjoint (p : E ⟶ A) :
    Nonempty (Enumeration p) ↔ ∃ r : Program A E, RightAdjoint p r :=
  ⟨fun ⟨enum⟩ => ⟨enum.search, enum.rightAdjoint⟩, fun ⟨_, adjoint⟩ => ⟨adjoint.enumeration⟩⟩

/-- A display out of a diagram with finite components is enumerable. The collapse of two
values onto one has exhaustive search, although it has no ordinary Kleisli self-pullback. -/
noncomputable def ofFinite (p : E ⟶ A) [∀ c, Finite (E.obj c)] : Enumeration p := by
  classical
  exact {
    fiber := fun c a =>
      (@Finset.univ _ (Fintype.ofFinite (E.obj c))).filter (fun e => p.app c e = a)
    mem_fiber := by
      intro c a e
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨@Finset.mem_univ _ (Fintype.ofFinite (E.obj c)) e, h⟩⟩ }

/-- The identity display is enumerable. -/
def id (A : C ⥤ Type u) : Enumeration (𝟙 A) where
  fiber _ a := {a}
  mem_fiber _ a e := by
    rw [Finset.mem_singleton]
    rfl

/-- The search of the identity display is the unit. -/
theorem id_search (A : C ⥤ Type u) : (id A).search = pure (𝟙 A) :=
  ext_mem fun c d a f b => by
    rw [mem_search, mem_pure]
    change b = A.map f a ↔ b = A.map f a
    rfl

/-- Enumerable displays compose: search the outer fiber, then every inner fiber. -/
noncomputable def comp {p : E ⟶ A} {q : G ⟶ E} (first : Enumeration q) (second : Enumeration p) :
    Enumeration (q ≫ p) := by
  classical
  exact {
    fiber := fun c a => (second.fiber c a).biUnion (first.fiber c)
    mem_fiber := by
      intro c a g
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨e, he, hg⟩
        rw [second.mem_fiber] at he
        rw [first.mem_fiber] at hg
        change p.app c (q.app c g) = a
        rw [hg, he]
      · intro same
        exact ⟨q.app c g, (second.mem_fiber c a _).mpr same, (first.mem_fiber c _ g).mpr rfl⟩ }

/-- Search is contravariant: the search of a composite display is the Kleisli composite of
the searches, outer fiber first. -/
theorem comp_search {p : E ⟶ A} {q : G ⟶ E} (first : Enumeration q) (second : Enumeration p) :
    (first.comp second).search = second.search ⋆ first.search := by
  apply ext_mem
  intro c d a f g
  rw [mem_search, mem_star]
  constructor
  · intro same
    refine ⟨q.app d g, (second.mem_search a f _).mpr same, ?_⟩
    rw [mem_search, E.map_id_apply]
  · rintro ⟨e, he, hg⟩
    rw [mem_search] at he
    rw [mem_search, E.map_id_apply] at hg
    change p.app d (q.app d g) = A.map f a
    rw [hg, he]

/-- An enumeration restricts along any functor into the base: the fibers are read at the
image worlds. This covers pure contextual substitution. -/
def precompose {C' : Type u} [Category.{u} C'] (J : C' ⥤ C) {p : E ⟶ A}
    (enum : Enumeration p) : Enumeration (Functor.whiskerLeft J p) where
  fiber c a := enum.fiber (J.obj c) a
  mem_fiber c a e := enum.mem_fiber (J.obj c) a e

/-- Search commutes with restriction of the base, through the profile comparison. The
equation is an equality of components. -/
theorem precompose_search {C' : Type u} [Category.{u} C'] (J : C' ⥤ C) {p : E ⟶ A}
    (enum : Enumeration p) (c : C') (a : A.obj (J.obj c)) :
    ((enum.precompose J).search.app c a) = (enum.search.app (J.obj c) a).precompose J := rfl

end Enumeration

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mem_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mem_map

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mem_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mem_join

/-- info: 'MinervaOrder.FutureEvidence.Program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program

/-- info: 'MinervaOrder.FutureEvidence.Program.Le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.Le

/-- info: 'MinervaOrder.FutureEvidence.Program.Le.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.Le.refl

/-- info: 'MinervaOrder.FutureEvidence.Program.Le.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.Le.trans

/-- info: 'MinervaOrder.FutureEvidence.Program.Le.antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.Le.antisymm

/-- info: 'MinervaOrder.FutureEvidence.Program.ext_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.ext_mem

/-- info: 'MinervaOrder.FutureEvidence.Program.pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.pure

/-- info: 'MinervaOrder.FutureEvidence.Program.star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.star

/-- info: 'MinervaOrder.FutureEvidence.Program.mem_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.mem_star

/-- info: 'MinervaOrder.FutureEvidence.Program.mem_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.mem_pure

/-- info: 'MinervaOrder.FutureEvidence.Program.mem_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.mem_map

/-- info: 'MinervaOrder.FutureEvidence.Program.app_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.app_current

/-- info: 'MinervaOrder.FutureEvidence.Program.star_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.star_pure

/-- info: 'MinervaOrder.FutureEvidence.Program.pure_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.pure_star

/-- info: 'MinervaOrder.FutureEvidence.Program.star_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.star_assoc

/-- info: 'MinervaOrder.FutureEvidence.Program.star_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.star_mono

/-- info: 'MinervaOrder.FutureEvidence.Program.comp_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.comp_mono

/-- info: 'MinervaOrder.FutureEvidence.Enumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.unique

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.search

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.mem_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.mem_search

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.unit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.unit_le

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.counit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.counit_le

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.lift

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.mem_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.mem_lift

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.map_le_iff_le_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.map_le_iff_le_lift

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.lift_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.lift_safe

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.lift_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.lift_mono

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.lift_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.lift_comp

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.lift_covering_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.lift_covering_iff

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.counit_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.counit_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Program.RightAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.RightAdjoint

/-- info: 'MinervaOrder.FutureEvidence.Program.RightAdjoint.mem_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.RightAdjoint.mem_current

/-- info: 'MinervaOrder.FutureEvidence.Program.RightAdjoint.enumeration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.RightAdjoint.enumeration

/-- info: 'MinervaOrder.FutureEvidence.Program.RightAdjoint.eq_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.RightAdjoint.eq_search

/-- info: 'MinervaOrder.FutureEvidence.Program.RightAdjoint.eq_search_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.RightAdjoint.eq_search_of

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.rightAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.rightAdjoint

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.nonempty_iff_exists_rightAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.nonempty_iff_exists_rightAdjoint

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.ofFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.ofFinite

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.id

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.id_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.id_search

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.comp

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.comp_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.comp_search

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.precompose

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.precompose_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.precompose_search
