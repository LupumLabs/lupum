import MinervaOrder.FutureEvidenceExhaustiveSearch
import MinervaOrder.FunctorToTypesSlice

/-!
# Retained-pair sequencing and full algebra handling

A strict program `k : D ⟶ T A` and a strict dependent continuation `n`, a section
of the profile diagram of a family `B` over the elements of `A`, compose to a
strict program into the profiles of the total diagram `Σ A B`. The continuation
runs where the returned `a` is a value, and its witness is tagged with `a`
before branches are combined. No expression `B[k/a]` is formed, and no fiber of
`B` is assumed finite.

Typedness has no side condition. The projection of the paired program is below
`k`, and it is equal to `k` exactly when the continuation has a current result
at every branch that `k` produces. Branch coverage is that separate contract.
The paired program is monotone in both arguments and commutes with substitution
of the input as an equality.

A paired output, like any program, is eliminated into an arbitrary full algebra
`P` by a value map `g : E ⟶ U P`: transport the profile along `g` and apply the
action. Only the source is free. The handler returns `g` on a pure program,
turns Kleisli composition into nested handling, is monotone for the algebra
order, and commutes with every full algebra map.

Boundary: the base category has world arrows only. Dependent associativity and
base change along a functor of world categories are not in this module.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A D E G : C ⥤ Type u}

namespace Program

/-- Strictness read at one component: a component at the transported input is the component
at the composite arrow. -/
theorem app_map (k : Program D A) {c d e : C} (x : D.obj c) (f : c ⟶ d) (g : d ⟶ e) :
    (k.app d (D.map f x)).app g = (k.app c x).app (f ≫ g) :=
  congrArg (fun R : Behavior A d => R.app g) (k.naturality_apply f x)

end Program

/-- Value transport is functorial on profiles. -/
theorem Behavior.map_map {B' D' E' : C ⥤ Type u}
    (θ : B' ⟶ D') (ρ : D' ⟶ E') {c : C} (R : Behavior B' c) :
    (R.map θ).map ρ = R.map (θ ≫ ρ) :=
  (congrArg (fun α => α.app c R) (functor.map_comp θ ρ)).symm

/-- Multiplication commutes with value transport. -/
theorem Behavior.join_map {B' D' : C ⥤ Type u}
    (θ : B' ⟶ D') {c : C} (R : Behavior (diagram B') c) :
    R.join.map θ = (R.map (FutureEvidence.map θ)).join :=
  (congrArg (fun α => α.app c R) (multiplication_natural θ)).symm

/-- A strict dependent continuation: a section of the profile diagram of the family. -/
abbrev Continuation (B : A.Elements ⥤ Type u) := Section (diagram B)

namespace Continuation

variable {B : A.Elements ⥤ Type u}

/-- The profile of the continuation at a value. -/
def at' (n : Continuation B) (x : A.Elements) : Behavior B x := n.app x PUnit.unit

/-- Strictness of the continuation. -/
theorem restrict (n : Continuation B) {x y : A.Elements} (φ : x ⟶ y) :
    (n.at' x).restrict φ = n.at' y :=
  (n.naturality_apply φ PUnit.unit).symm

/-- The current results of the continuation transport to current results. -/
theorem current_transport (n : Continuation B) {x y : A.Elements} (φ : x ⟶ y) {b : B.obj x}
    (member : b ∈ (n.at' x).app (𝟙 x)) : B.map φ b ∈ (n.at' y).app (𝟙 y) := by
  rw [← n.restrict φ]
  change B.map φ b ∈ (n.at' x).app (φ ≫ 𝟙 y)
  rw [Category.comp_id]
  have step := (n.at' x).transport (𝟙 x) φ member
  rwa [Category.id_comp] at step

/-- The current results of the continuation at a value of a world. -/
def current (n : Continuation B) (e : C) (a : A.obj e) : Finset (B.obj ⟨e, a⟩) :=
  let x : A.Elements := ⟨e, a⟩
  (n.at' x).app (𝟙 x)

/-- The order of continuations: inclusion of profiles at every value. -/
def Le (n m : Continuation B) : Prop := ∀ x : A.Elements, (n.at' x).Included (m.at' x)

end Continuation

namespace Program

variable {B : A.Elements ⥤ Type u}

/-- Retained-pair sequencing: every result of the program, paired with every current result
of the continuation at that result. -/
noncomputable def pairseq (k : Program D A) (n : Continuation B) : Program D (totalFunctor B) where
  app c := ↾fun x => {
    app := fun {e} f =>
      Finset.sigma ((k.app c x).app f) (fun a => n.current e a)
    transport := by
      intro e e' f g w member
      obtain ⟨a, b⟩ := w
      have parts := Finset.mem_sigma.mp member
      refine Finset.mem_sigma.mpr ⟨(k.app c x).transport f g parts.1, ?_⟩
      exact n.current_transport (CategoryOfElements.homMk ⟨e, a⟩ ⟨e', A.map g a⟩ g rfl)
        parts.2 }
  naturality c c' f := by
    ext x
    apply Behavior.ext
    intro e g
    change Finset.sigma ((k.app c' (D.map f x)).app g) _ =
      Finset.sigma ((k.app c x).app (f ≫ g)) _
    rw [app_map]

/-- A result of the paired program: a result of the program and a current result of the
continuation there. -/
theorem mem_pairseq (k : Program D A) (n : Continuation B) {c e : C} (x : D.obj c) (f : c ⟶ e)
    (a : A.obj e) (b : B.obj ⟨e, a⟩) :
    (⟨a, b⟩ : (totalFunctor B).obj e) ∈ ((pairseq k n).app c x).app f ↔
      a ∈ (k.app c x).app f ∧ b ∈ n.current e a :=
  Finset.mem_sigma

/-- Safety: the projection of the paired program is below the program. -/
theorem pairseq_safe (k : Program D A) (n : Continuation B) :
    Le (pairseq k n ⋆ pure (totalProjection B)) k := by
  intro c x e f a member
  rw [star_pure, mem_map] at member
  obtain ⟨⟨a', b⟩, inner, rfl⟩ := member
  exact ((mem_pairseq k n x f a' b).mp inner).1

/-- Branch coverage: the projection returns the program exactly when the continuation has a
current result at every produced branch. -/
theorem pairseq_covering_iff (k : Program D A) (n : Continuation B) :
    pairseq k n ⋆ pure (totalProjection B) = k ↔
      ∀ (c e : C) (x : D.obj c) (f : c ⟶ e), ∀ a ∈ (k.app c x).app f,
        (n.current e a).Nonempty := by
  constructor
  · intro same c e x f a member
    rw [← same, star_pure, mem_map] at member
    obtain ⟨⟨a', b⟩, inner, rfl⟩ := member
    exact ⟨b, ((mem_pairseq k n x f a' b).mp inner).2⟩
  · intro covered
    apply Le.antisymm (pairseq_safe k n)
    intro c x e f a member
    obtain ⟨b, hb⟩ := covered c e x f a member
    rw [star_pure, mem_map]
    exact ⟨⟨a, b⟩, (mem_pairseq k n x f a b).mpr ⟨member, hb⟩, rfl⟩

/-- The paired program is monotone in both arguments. -/
theorem pairseq_mono {k k' : Program D A} {n n' : Continuation B} (first : Le k k')
    (second : Continuation.Le n n') : Le (pairseq k n) (pairseq k' n') := by
  intro c x e f w member
  obtain ⟨a, b⟩ := w
  have parts := (mem_pairseq k n x f a b).mp member
  refine (mem_pairseq k' n' x f a b).mpr ⟨first c x e f parts.1, ?_⟩
  exact second ⟨e, a⟩ _ _ parts.2

/-- The paired program commutes with substitution of the input, as an equality. -/
theorem pairseq_comp (σ : G ⟶ D) (k : Program D A) (n : Continuation B) :
    σ ≫ pairseq k n = pairseq (σ ≫ k) n := rfl

/-- The left unit law: on a pure program the paired program returns the transported value
with the current results of the continuation there. -/
theorem mem_pairseq_pure (p : D ⟶ A) (n : Continuation B) {c e : C} (x : D.obj c) (f : c ⟶ e)
    (a : A.obj e) (b : B.obj ⟨e, a⟩) :
    (⟨a, b⟩ : (totalFunctor B).obj e) ∈ ((pairseq (pure p) n).app c x).app f ↔
      a = A.map f (p.app c x) ∧ b ∈ n.current e a := by
  constructor
  · intro member
    have parts := (mem_pairseq (pure p) n x f a b).mp member
    exact ⟨(mem_pure p x f a).mp parts.1, parts.2⟩
  · intro parts
    exact (mem_pairseq (pure p) n x f a b).mpr ⟨(mem_pure p x f a).mpr parts.1, parts.2⟩

/-- Full algebra elimination of a program: transport the profile along the value map and
apply the action. The target algebra is arbitrary. -/
noncomputable def handle (P : Algebra C) (g : E ⟶ P.A) (r : Program D E) : D ⟶ P.A :=
  r ≫ map g ≫ P.a

theorem handle_apply (P : Algebra C) (g : E ⟶ P.A) (r : Program D E) (c : C) (x : D.obj c) :
    (handle P g r).app c x = P.a.app c ((r.app c x).map g) := rfl

/-- Handling a pure program returns the value map. -/
theorem handle_pure (P : Algebra C) (g : E ⟶ P.A) (p : D ⟶ E) :
    handle P g (pure p) = p ≫ g := by
  ext c x
  change P.a.app c ((Behavior.pure (p.app c x)).map g) = g.app c (p.app c x)
  rw [Behavior.map_pure, Algebra.action_pure]

/-- Handling a Kleisli composite is nested handling. -/
theorem handle_star (P : Algebra C) (g : E ⟶ P.A) (r : Program D G) (l : Program G E) :
    handle P g (r ⋆ l) = handle P (handle P g l) r := by
  ext c x
  change P.a.app c ((((r.app c x).map l).join).map g) =
    P.a.app c ((r.app c x).map (l ≫ map g ≫ P.a))
  rw [Behavior.join_map, Algebra.action_join, Behavior.map_map]
  have fused := Behavior.map_map (l ≫ map g) P.a (r.app c x)
  rw [Category.assoc] at fused
  exact congrArg (fun R => P.a.app c R) fused

/-- Handling commutes with every full algebra map. -/
theorem handle_hom {P Q : Algebra C} (h : P ⟶ Q) (g : E ⟶ P.A) (r : Program D E) :
    handle P g r ≫ h.f = handle Q (g ≫ h.f) r := by
  ext c x
  change h.f.app c (P.a.app c ((r.app c x).map g)) = Q.a.app c ((r.app c x).map (g ≫ h.f))
  rw [Algebra.hom_action, Behavior.map_map]

/-- Handling is monotone for the algebra order. -/
theorem handle_mono (P : Algebra C) (g : E ⟶ P.A) {r r' : Program D E} (below : Le r r')
    (c : C) (x : D.obj c) :
    AlgebraOrder.Le P ((handle P g r).app c x) ((handle P g r').app c x) := by
  apply AlgebraOrder.action_mono
  intro e f y member
  obtain ⟨w, hw, rfl⟩ := (Behavior.mem_map g (r.app c x) f y).mp member
  exact (Behavior.mem_map g (r'.app c x) f _).mpr ⟨w, below c x e f hw, rfl⟩

/-- Handling a program into the free algebra along the unit returns the program. -/
theorem handle_free (r : Program D E) : handle (monad.free.obj E) (unit E) r = r := by
  ext c x
  change ((r.app c x).map (unit E)).join = r.app c x
  exact join_map_unit (r.app c x)

end Program

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Program.app_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.app_map

/-- info: 'MinervaOrder.FutureEvidence.Continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Continuation

/-- info: 'MinervaOrder.FutureEvidence.Continuation.at'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Continuation.at'

/-- info: 'MinervaOrder.FutureEvidence.Continuation.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Continuation.restrict

/-- info: 'MinervaOrder.FutureEvidence.Continuation.current_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Continuation.current_transport

/-- info: 'MinervaOrder.FutureEvidence.Continuation.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Continuation.current

/-- info: 'MinervaOrder.FutureEvidence.Continuation.Le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Continuation.Le

/-- info: 'MinervaOrder.FutureEvidence.Program.pairseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.pairseq

/-- info: 'MinervaOrder.FutureEvidence.Program.mem_pairseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.mem_pairseq

/-- info: 'MinervaOrder.FutureEvidence.Program.pairseq_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.pairseq_safe

/-- info: 'MinervaOrder.FutureEvidence.Program.pairseq_covering_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.pairseq_covering_iff

/-- info: 'MinervaOrder.FutureEvidence.Program.pairseq_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.pairseq_mono

/-- info: 'MinervaOrder.FutureEvidence.Program.pairseq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.pairseq_comp

/-- info: 'MinervaOrder.FutureEvidence.Program.mem_pairseq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.mem_pairseq_pure

/-- info: 'MinervaOrder.FutureEvidence.Program.handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle

/-- info: 'MinervaOrder.FutureEvidence.Program.handle_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle_apply

/-- info: 'MinervaOrder.FutureEvidence.Program.handle_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle_pure

/-- info: 'MinervaOrder.FutureEvidence.Behavior.map_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.map_map

/-- info: 'MinervaOrder.FutureEvidence.Behavior.join_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.join_map

/-- info: 'MinervaOrder.FutureEvidence.Program.handle_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle_star

/-- info: 'MinervaOrder.FutureEvidence.Program.handle_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle_hom

/-- info: 'MinervaOrder.FutureEvidence.Program.handle_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle_mono

/-- info: 'MinervaOrder.FutureEvidence.Program.handle_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.handle_free
