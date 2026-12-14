import MinervaOrder.FutureEvidenceRefinement
import MinervaOrder.FutureEvidenceTransportObstruction
import MinervaOrder.FutureEvidenceFullActionPin

/-!
# The algebra order and the future least upper bound

An Eilenberg-Moore algebra for the profile monad carries a binary join: the
action on the union of the two unit profiles. The multiplication law at the
outer profile that pairs two restricted profiles turns the action of a union of
profiles into that binary join. The order is `x ≤ y` when `join x y = y`.

The order is a plain `Prop`, in the manner of `Behavior.Included`. No order
instance is registered, so instance search never meets a carrier that already
carries structure.

World transport preserves the join, and so does every full algebra map. Binary
join preservation alone already gives monotonicity, so the bottom law is a
separate requirement. On a free algebra the order is inclusion of profiles.

The action of a profile is its least upper bound over the whole future cone.
Every witness `p` at a future arrow `f` sits below the transport of the action
along `f`, and every value with that property sits above the action. The
leastness proof runs through the outer profile
`B(f) = {η p ∪ η y_f : p ∈ V(f)} ∪ {η y_f}`. Its second term is load bearing:
without it the multiplication reading fails at every arrow whose component of
`V` is empty. No current witness is used, so the theorem holds when the current
component is empty and a later component is not.

`FutureEvidenceFullActionPin` is imported for one closing remark.
`strictTrue_monotone` records that the carrier map refused there is monotone for
this order. What the refusal costs is the bottom law, not monotonicity.

Boundary: four declarations set `backward.isDefEq.respectTransparency` to false.
The action `X.a.app c` takes an argument in `(diagram X.A).obj c`, and a profile
reaches that position only through the definition of `diagram`. Rewriting inside
such an application needs the same relaxation that `FutureEvidenceAlgebra` uses
for its reindexing isomorphisms.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {B D : C ⥤ Type u}

/-- Union of profiles is commutative. -/
theorem Behavior.union_comm {c : C} (R S : Behavior B c) : R.union S = S.union R := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.union_comm _ _

/-- Union of profiles is associative. -/
theorem Behavior.union_assoc {c : C} (R S T : Behavior B c) :
    (R.union S).union T = R.union (S.union T) := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.union_assoc _ _ _

/-- Union of a profile with itself returns that profile. -/
theorem Behavior.union_self {c : C} (R : Behavior B c) : R.union R = R := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.union_self _

/-- The empty profile is a right unit for union. -/
theorem Behavior.union_empty {c : C} (R : Behavior B c) :
    R.union (Behavior.empty : Behavior B c) = R := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.union_empty _

/-- Union absorbs the first profile exactly under inclusion. -/
theorem Behavior.union_eq_right_iff {c : C} (R S : Behavior B c) :
    R.union S = S ↔ R.Included S := by
  classical
  constructor
  · intro same d f b member
    have component := congrArg (fun T : Behavior B c => T.app f) same
    change R.app f ∪ S.app f = S.app f at component
    rw [← component]
    exact Finset.mem_union_left _ member
  · intro included
    apply Behavior.ext
    intro d f
    ext b
    change b ∈ R.app f ∪ S.app f ↔ b ∈ S.app f
    rw [Finset.mem_union]
    constructor
    · rintro (inner | inner)
      · exact included d f inner
      · exact inner
    · exact Or.inr

/-- Restriction distributes over union. -/
theorem Behavior.restrict_union {c d : C} (R S : Behavior B c) (f : c ⟶ d) :
    (R.union S).restrict f = (R.restrict f).union (S.restrict f) := by
  classical
  apply Behavior.ext
  intro e g
  rfl

/-- Restriction of a unit profile is the unit profile of the transported value. -/
theorem Behavior.restrict_pure {c d : C} (b : B.obj c) (f : c ⟶ d) :
    (Behavior.pure b).restrict f = Behavior.pure (B.map f b) := by
  apply Behavior.ext
  intro e g
  change ({B.map (f ≫ g) b} : Finset _) = {B.map g (B.map f b)}
  rw [B.map_comp_apply]

/-- Membership in a component of a unit profile is equality with the transported value. -/
theorem Behavior.pure_app_mem {c d : C} (x : B.obj c) (f : c ⟶ d) (b : B.obj d) :
    b ∈ (Behavior.pure x).app f ↔ b = B.map f x := Finset.mem_singleton

/-- The current component of a unit profile is the singleton of its value. -/
theorem Behavior.pure_current {c : C} (b : B.obj c) : (Behavior.pure b).app (𝟙 c) = {b} := by
  change ({B.map (𝟙 c) b} : Finset _) = {b}
  rw [B.map_id_apply]

/-- Value transport distributes over union. -/
theorem Behavior.map_union (θ : B ⟶ D) {c : C} (R S : Behavior B c) :
    (R.union S).map θ = (R.map θ).union (S.map θ) := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.image_union ..

/-- Value transport carries a unit profile to a unit profile. -/
theorem Behavior.map_pure (θ : B ⟶ D) {c : C} (b : B.obj c) :
    (Behavior.pure b).map θ = Behavior.pure (θ.app c b) := by
  classical
  apply Behavior.ext
  intro d f
  change ({B.map f b} : Finset _).image (θ.app d) = {D.map f (θ.app c b)}
  rw [Finset.image_singleton, θ.naturality_apply]

/-- Multiplication distributes over union of outer profiles. -/
theorem Behavior.join_union {c : C} (R S : Behavior (diagram B) c) :
    (R.union S).join = R.join.union S.join := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.union_biUnion

namespace AlgebraOrder

/-- The binary join of two carrier values is the action on their two unit profiles. -/
noncomputable def join (X : Algebra C) {c : C} (x y : X.A.obj c) : X.A.obj c :=
  X.a.app c ((Behavior.pure (B := X.A) x).union (Behavior.pure (B := X.A) y))

/-- The defining equation of the binary join. -/
theorem join_def (X : Algebra C) {c : C} (x y : X.A.obj c) :
    join X x y =
      X.a.app c ((Behavior.pure (B := X.A) x).union (Behavior.pure (B := X.A) y)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The action of a union of profiles is the binary join of the two actions. The proof is
the multiplication law at the outer profile that pairs the two profiles. -/
theorem action_union (X : Algebra C) (c : C) (V W : Behavior X.A c) :
    X.a.app c (V.union W) = join X (X.a.app c V) (X.a.app c W) := by
  classical
  have law := Algebra.action_join X c
    ((Behavior.pure (B := diagram X.A) V).union (Behavior.pure (B := diagram X.A) W))
  have left : ((Behavior.pure (B := diagram X.A) V).union
      (Behavior.pure (B := diagram X.A) W)).join = V.union W := by
    rw [Behavior.join_union, join_pure, join_pure]
  have right : ((Behavior.pure (B := diagram X.A) V).union
        (Behavior.pure (B := diagram X.A) W)).map X.a =
      (Behavior.pure (B := X.A) (X.a.app c V)).union
        (Behavior.pure (B := X.A) (X.a.app c W)) := by
    rw [Behavior.map_union, Behavior.map_pure, Behavior.map_pure]
  exact (congrArg (fun R : Behavior X.A c => X.a.app c R) left).symm.trans
    (law.trans (congrArg (fun R : Behavior X.A c => X.a.app c R) right))

/-- The binary join of two actions is the action on the union. -/
theorem join_action (X : Algebra C) {c : C} (V W : Behavior X.A c) :
    join X (X.a.app c V) (X.a.app c W) = X.a.app c (V.union W) :=
  (action_union X c V W).symm

/-- The join is commutative. -/
theorem join_comm (X : Algebra C) {c : C} (x y : X.A.obj c) : join X x y = join X y x := by
  rw [join_def, join_def, Behavior.union_comm]

/-- The join is idempotent. -/
theorem join_self (X : Algebra C) {c : C} (x : X.A.obj c) : join X x x = x := by
  rw [join_def, Behavior.union_self]
  exact Algebra.action_pure X c x

/-- The join is associative. -/
theorem join_assoc (X : Algebra C) {c : C} (x y z : X.A.obj c) :
    join X (join X x y) z = join X x (join X y z) := by
  classical
  rw [← Algebra.action_pure X c x, ← Algebra.action_pure X c y, ← Algebra.action_pure X c z]
  simp only [join_action]
  rw [Behavior.union_assoc]

/-- The bottom of the algebra is a right unit for the join. -/
theorem join_bottom (X : Algebra C) {c : C} (x : X.A.obj c) :
    join X x (Algebra.bottom X c) = x := by
  classical
  have law := action_union X c (Behavior.pure (B := X.A) x) Behavior.empty
  rw [Behavior.union_empty, Algebra.action_pure X c x] at law
  exact law.symm

/-- The bottom of the algebra is a left unit for the join. -/
theorem bottom_join (X : Algebra C) {c : C} (x : X.A.obj c) :
    join X (Algebra.bottom X c) x = x := by
  rw [join_comm]
  exact join_bottom X x

/-- The order on an algebra carrier. It is a plain `Prop`; no order instance is declared. -/
def Le (X : Algebra C) {c : C} (x y : X.A.obj c) : Prop := join X x y = y

/-- The order is reflexive. -/
theorem Le.refl (X : Algebra C) {c : C} (x : X.A.obj c) : Le X x x := join_self X x

/-- The order is transitive. -/
theorem Le.trans {X : Algebra C} {c : C} {x y z : X.A.obj c} (left : Le X x y)
    (right : Le X y z) : Le X x z := by
  change join X x z = z
  rw [← right, ← join_assoc, left]

/-- The order is antisymmetric. -/
theorem Le.antisymm {X : Algebra C} {c : C} {x y : X.A.obj c} (left : Le X x y)
    (right : Le X y x) : x = y := by
  rw [← right, join_comm]
  exact left

/-- The bottom of the algebra is below every value. -/
theorem bottom_le (X : Algebra C) {c : C} (x : X.A.obj c) : Le X (Algebra.bottom X c) x :=
  bottom_join X x

/-- A carrier map that preserves the binary join is monotone. The bottom law is not used,
so a map that fails the bottom law is still monotone. -/
theorem le_of_join_map {X Y : Algebra C} {c d : C} (k : X.A.obj c → Y.A.obj d)
    (preserves : ∀ x y : X.A.obj c, k (join X x y) = join Y (k x) (k y))
    {x y : X.A.obj c} (below : Le X x y) : Le Y (k x) (k y) := by
  change join Y (k x) (k y) = k y
  rw [← preserves, below]

/-- A full algebra map preserves the binary join. -/
theorem hom_join {X Y : Algebra C} (h : X ⟶ Y) (c : C) (x y : X.A.obj c) :
    h.f.app c (join X x y) = join Y (h.f.app c x) (h.f.app c y) := by
  classical
  rw [join_def, Algebra.hom_action, Behavior.map_union, Behavior.map_pure, Behavior.map_pure,
    join_def]

/-- A full algebra map is monotone. -/
theorem hom_monotone {X Y : Algebra C} (h : X ⟶ Y) {c : C} {x y : X.A.obj c}
    (below : Le X x y) : Le Y (h.f.app c x) (h.f.app c y) :=
  le_of_join_map (fun w => h.f.app c w) (hom_join h c) below

/-- World transport preserves the binary join, by naturality of the action. -/
theorem map_join (X : Algebra C) {c d : C} (f : c ⟶ d) (x y : X.A.obj c) :
    X.A.map f (join X x y) = join X (X.A.map f x) (X.A.map f y) := by
  classical
  have natural := X.a.naturality_apply f
    ((Behavior.pure (B := X.A) x).union (Behavior.pure (B := X.A) y))
  change X.a.app d
      (((Behavior.pure (B := X.A) x).union (Behavior.pure (B := X.A) y)).restrict f) =
    X.A.map f (join X x y) at natural
  rw [Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure] at natural
  exact natural.symm

/-- World transport is monotone. -/
theorem map_monotone (X : Algebra C) {c d : C} (f : c ⟶ d) {x y : X.A.obj c}
    (below : Le X x y) : Le X (X.A.map f x) (X.A.map f y) :=
  le_of_join_map (fun w => X.A.map f w) (map_join X f) below

/-- On a free algebra the binary join is the union of the two profiles. -/
theorem free_join (E : C ⥤ Type u) {c : C} (R S : Behavior E c) :
    join (monad.free.obj E) R S = R.union S := by
  classical
  change ((Behavior.pure (B := diagram E) R).union (Behavior.pure (B := diagram E) S)).join =
    R.union S
  rw [Behavior.join_union, join_pure, join_pure]

/-- On a free algebra the order is inclusion of profiles. -/
theorem free_le_iff (E : C ⥤ Type u) {c : C} (R S : Behavior E c) :
    Le (monad.free.obj E) R S ↔ R.Included S := by
  change join (monad.free.obj E) R S = S ↔ R.Included S
  rw [free_join]
  exact Behavior.union_eq_right_iff R S

/-- The action is monotone for inclusion of profiles. -/
theorem action_mono (X : Algebra C) {c : C} {V W : Behavior X.A c} (included : V.Included W) :
    Le X (X.a.app c V) (X.a.app c W) := by
  change join X (X.a.app c V) (X.a.app c W) = X.a.app c W
  rw [join_action, (Behavior.union_eq_right_iff V W).mpr included]

/-- Every witness at a future arrow is below the transported action. -/
theorem action_upper_bound (X : Algebra C) {c : C} (V : Behavior X.A c) {d : C} (f : c ⟶ d)
    (p : X.A.obj d) (member : p ∈ V.app f) : Le X p (X.A.map f (X.a.app c V)) := by
  classical
  have natural := X.a.naturality_apply f V
  change X.a.app d (V.restrict f) = X.A.map f (X.a.app c V) at natural
  rw [← natural]
  have included : (Behavior.pure (B := X.A) p).Included (V.restrict f) := by
    intro e g b inner
    rw [Behavior.pure_app_mem] at inner
    subst inner
    exact V.transport f g member
  have step := action_mono X included
  rwa [Algebra.action_pure] at step

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- The auxiliary outer profile of the leastness proof. At a future arrow it pairs every
witness with the transported candidate, and it always carries the transported candidate on
its own. That second term is what covers an empty component. -/
noncomputable def outerBound (X : Algebra C) {c : C} (V : Behavior X.A c) (y : X.A.obj c) :
    Behavior (diagram X.A) c where
  app := fun {d} (f : c ⟶ d) =>
    (((V.app f).image (fun p =>
          (Behavior.pure (B := X.A) p).union (Behavior.pure (B := X.A) (X.A.map f y))) ∪
        {Behavior.pure (B := X.A) (X.A.map f y)}) : Finset ((diagram X.A).obj d))
  transport := by
    intro d e f g r member
    change r.restrict g ∈ _
    rcases Finset.mem_union.mp member with member | member
    · obtain ⟨p, hp, same⟩ := Finset.mem_image.mp member
      refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨X.A.map g p, V.transport f g hp, ?_⟩)
      rw [← same, Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure,
        X.A.map_comp_apply]
    · rw [Finset.mem_singleton] at member
      subst member
      refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
      rw [Behavior.restrict_pure, X.A.map_comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication of the auxiliary profile returns the profile together with the unit
profile of the candidate. -/
theorem outerBound_join (X : Algebra C) {c : C} (V : Behavior X.A c) (y : X.A.obj c) :
    (outerBound X V y).join = V.union (Behavior.pure (B := X.A) y) := by
  classical
  apply Behavior.ext
  intro d f
  ext b
  constructor
  · intro member
    obtain ⟨r, hr, inner⟩ := Finset.mem_biUnion.mp member
    refine Finset.mem_union.mpr ?_
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨p, hp, same⟩ := Finset.mem_image.mp hr
      rw [← same] at inner
      change b ∈ (Behavior.pure (B := X.A) p).app (𝟙 d) ∪
        (Behavior.pure (B := X.A) (X.A.map f y)).app (𝟙 d) at inner
      rw [Behavior.pure_current, Behavior.pure_current, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_singleton] at inner
      rcases inner with inner | inner
      · exact Or.inl (inner ▸ hp)
      · exact Or.inr (Finset.mem_singleton.mpr inner)
    · rw [Finset.mem_singleton] at hr
      subst hr
      rw [Behavior.pure_current, Finset.mem_singleton] at inner
      exact Or.inr (Finset.mem_singleton.mpr inner)
  · intro member
    refine Finset.mem_biUnion.mpr ?_
    rcases Finset.mem_union.mp member with member | member
    · refine ⟨(Behavior.pure (B := X.A) b).union (Behavior.pure (B := X.A) (X.A.map f y)),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, member, rfl⟩), ?_⟩
      change b ∈ (Behavior.pure (B := X.A) b).app (𝟙 d) ∪
        (Behavior.pure (B := X.A) (X.A.map f y)).app (𝟙 d)
      rw [Behavior.pure_current]
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · rw [Behavior.pure_app_mem] at member
      subst member
      refine ⟨Behavior.pure (B := X.A) (X.A.map f y),
        Finset.mem_union_right _ (Finset.mem_singleton_self _), ?_⟩
      rw [Behavior.pure_current]
      exact Finset.mem_singleton_self _

set_option backward.isDefEq.respectTransparency false in
/-- Under the bound hypothesis every member of the auxiliary profile has the transported
candidate as its action, so value transport returns the unit profile of the candidate. -/
theorem outerBound_action (X : Algebra C) {c : C} (V : Behavior X.A c) (y : X.A.obj c)
    (above : ∀ (d : C) (f : c ⟶ d), ∀ p ∈ V.app f, Le X p (X.A.map f y)) :
    (outerBound X V y).map X.a = Behavior.pure (B := X.A) y := by
  classical
  apply Behavior.ext
  intro d f
  ext b
  rw [Behavior.pure_app_mem]
  constructor
  · intro member
    obtain ⟨r, hr, same⟩ := Finset.mem_image.mp member
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨p, hp, chosen⟩ := Finset.mem_image.mp hr
      rw [← chosen] at same
      have value : X.a.app d ((Behavior.pure (B := X.A) p).union
          (Behavior.pure (B := X.A) (X.A.map f y))) = X.A.map f y := above d f p hp
      exact same.symm.trans value
    · rw [Finset.mem_singleton] at hr
      subst hr
      exact same.symm.trans (Algebra.action_pure X d (X.A.map f y))
  · intro same
    subst same
    exact Finset.mem_image.mpr ⟨Behavior.pure (B := X.A) (X.A.map f y),
      Finset.mem_union_right _ (Finset.mem_singleton_self _),
      Algebra.action_pure X d (X.A.map f y)⟩

/-- The action of a profile is its least upper bound over the whole future cone. No current
witness is required, so the theorem holds at an empty current component. -/
theorem action_least (X : Algebra C) {c : C} (V : Behavior X.A c) (y : X.A.obj c)
    (above : ∀ (d : C) (f : c ⟶ d), ∀ p ∈ V.app f, Le X p (X.A.map f y)) :
    Le X (X.a.app c V) y := by
  classical
  have law := Algebra.action_join X c (outerBound X V y)
  rw [outerBound_join, outerBound_action X V y above, Algebra.action_pure, action_union,
    Algebra.action_pure] at law
  exact law

/-- The strict-true carrier map of `FutureEvidenceFullActionPin` is monotone. It is refused
as a positive transport because it fails the bottom law, not because it fails the order. -/
theorem strictTrue_monotone (c : TransportChoice.World)
    (p : Refinement TransportChoice.Values c) {q r : FullActionPin.Carrier c}
    (below : Le (monad.free.obj TransportChoice.Booleans) q r) :
    Le (monad.free.obj TransportChoice.Booleans)
      (FullActionPin.strictTrue c p q) (FullActionPin.strictTrue c p r) := by
  classical
  rw [free_le_iff, ← Behavior.union_eq_right_iff] at below
  rw [free_le_iff, ← Behavior.union_eq_right_iff, ← FullActionPin.strictTrue_union, below]

end AlgebraOrder

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.union_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.union_comm

/-- info: 'MinervaOrder.FutureEvidence.Behavior.union_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.union_assoc

/-- info: 'MinervaOrder.FutureEvidence.Behavior.union_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.union_self

/-- info: 'MinervaOrder.FutureEvidence.Behavior.union_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.union_empty

/-- info: 'MinervaOrder.FutureEvidence.Behavior.union_eq_right_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.union_eq_right_iff

/-- info: 'MinervaOrder.FutureEvidence.Behavior.restrict_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.restrict_union

/-- info: 'MinervaOrder.FutureEvidence.Behavior.restrict_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.restrict_pure

/-- info: 'MinervaOrder.FutureEvidence.Behavior.pure_app_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.pure_app_mem

/-- info: 'MinervaOrder.FutureEvidence.Behavior.pure_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.pure_current

/-- info: 'MinervaOrder.FutureEvidence.Behavior.map_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.map_union

/-- info: 'MinervaOrder.FutureEvidence.Behavior.map_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.map_pure

/-- info: 'MinervaOrder.FutureEvidence.Behavior.join_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.join_union

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_def

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.action_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.action_union

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_action

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_comm

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_self

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_assoc

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_bottom

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.bottom_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.bottom_join

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.Le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.Le

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.Le.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.Le.refl

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.Le.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.Le.trans

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.Le.antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.Le.antisymm

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.bottom_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.bottom_le

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.le_of_join_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.le_of_join_map

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.hom_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.hom_join

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.hom_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.hom_monotone

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.map_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.map_join

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.map_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.map_monotone

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.free_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.free_join

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.free_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.free_le_iff

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.action_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.action_mono

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.action_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.action_upper_bound

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.outerBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.outerBound

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.outerBound_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.outerBound_join

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.outerBound_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.outerBound_action

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.action_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.action_least

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.strictTrue_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.strictTrue_monotone
