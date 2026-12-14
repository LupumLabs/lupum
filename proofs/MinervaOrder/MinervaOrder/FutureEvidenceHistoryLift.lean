import MinervaOrder.FutureEvidenceUniqueFutureLift
import MinervaOrder.FutureEvidenceDelayedBirth

/-!
# Delayed profiles along a history projection

Let `J : D ⥤ C` be a projection, for example from histories to worlds, and `fe : r ⟶ d` an
epi birth arrow in `D` whose image `J.map fe` is also epi. The landed `Behavior.precompose`
reads a profile on `C` along `J`. Precomposition keeps unions (`WorldLift.precompose_union`)
and subsingleton support (`Behavior.Sub.precompose`).

`FactorizationLift J fe` is the premise (`R:1209-1215`): every factorization of a
projected arrow through `J.map fe` lifts to a factorization through `fe` with the given
projected continuation. The delayed singleton of `v` born along `J.map fe`, read along `J`, is
the delayed singleton born along `fe` exactly when the premise holds
(`delayed_precompose_eq_iff_lift`). The direction used is `delayed_precompose_eq_of_lift`.

The landed `UniqueFutureLift` gives the premise (`factorizationLift_of_uniqueFutureLift`):
surjectivity of `futureMap J d` lifts the continuation, and injectivity of `futureMap J r`
gives `fe ≫ l = f`. It also makes `J.map fe` epi (`epi_map_of_uniqueFutureLift`). Hence
`delayed_precompose_eq_of_uniqueFutureLift`. `UniqueFutureLift` is sufficient, not necessary:
every identity birth has the premise (`factorizationLift_id`), also along a projection without
unique lifts.

Pin. The C2 history projection sends the prefix tree `∅ < {0} < {0, 1}`, `∅ < {2} < {2, 3}`
onto the C2 diamond of subsets of `Fin 2`. It fails the premise at the left birth
(`c2_not_factorizationLift`), so the read-back delayed singleton differs from the history
one (`c2_delayed_precompose_ne`). It has no unique lifts (`c2_not_uniqueFutureLift`).

Boundary: no second pullback layer. `Behavior.precompose`, `WorldLift.precomposeCosieve` and
`WorldLift.precompose_mask` are the landed precomposition; this module adds no `pullback`
names. No provenance reconstruction and no criterion on adapter quotients (Q64) is stated.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceUniqueFutureLift` and
`FutureEvidenceDelayedBirth`.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

/-- Precomposition keeps subsingleton support. -/
theorem Behavior.Sub.precompose {B : C ⥤ Type u} {d : D} {R : Behavior B (J.obj d)}
    (sub : R.Sub) : (R.precompose J).Sub :=
  fun _ f => sub _ (J.map f)

namespace WorldLift

/-- Precomposition keeps unions. -/
theorem precompose_union {B : C ⥤ Type u} {d : D} (R T : Behavior B (J.obj d)) :
    (R.union T).precompose J = (R.precompose J).union (T.precompose J) := rfl

/-- Every factorization of a projected arrow through `J.map fe` lifts through `fe`, with the
given projected continuation. -/
def FactorizationLift {r d : D} (fe : r ⟶ d) : Prop :=
  ∀ (z : D) (f : r ⟶ z) (k : J.obj d ⟶ J.obj z), J.map fe ≫ k = J.map f →
    ∃ l : d ⟶ z, fe ≫ l = f ∧ J.map l = k

/-- An identity birth has the premise along every projection. -/
theorem factorizationLift_id (r : D) : FactorizationLift J (𝟙 r) := by
  intro z f k fac
  refine ⟨f, Category.id_comp f, ?_⟩
  rw [J.map_id, Category.id_comp] at fac
  exact fac.symm

/-- Unique future lifts give the premise for every birth arrow. -/
theorem factorizationLift_of_uniqueFutureLift (lifts : UniqueFutureLift J) {r d : D}
    (fe : r ⟶ d) : FactorizationLift J fe := by
  intro z f k fac
  obtain ⟨⟨e, l⟩, lifted⟩ := (lifts d).surjective ⟨J.obj z, k⟩
  have mapped : futureMap J r ⟨e, fe ≫ l⟩ = futureMap J r ⟨z, f⟩ := by
    change (⟨J.obj e, J.map (fe ≫ l)⟩ : Σ c, J.obj r ⟶ c) = ⟨J.obj z, J.map f⟩
    rw [J.map_comp, ← fac]
    exact congrArg (fun p : Σ c, J.obj d ⟶ c => (⟨p.1, J.map fe ≫ p.2⟩ : Σ c, J.obj r ⟶ c))
      lifted
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp ((lifts r).injective mapped)
  exact ⟨l, eq_of_heq same, eq_of_heq (Sigma.mk.inj_iff.mp lifted).2⟩

/-- Unique future lifts make the image of an epi birth arrow epi. -/
theorem epi_map_of_uniqueFutureLift (lifts : UniqueFutureLift J) {r d : D} (fe : r ⟶ d)
    [Epi fe] : Epi (J.map fe) := by
  constructor
  intro c g h fac
  obtain ⟨⟨e₁, g'⟩, liftG⟩ := (lifts d).surjective ⟨c, g⟩
  obtain ⟨⟨e₂, h'⟩, liftH⟩ := (lifts d).surjective ⟨c, h⟩
  let after : (Σ c, J.obj d ⟶ c) → Σ c, J.obj r ⟶ c := fun p => ⟨p.1, J.map fe ≫ p.2⟩
  have mapped : futureMap J r ⟨e₁, fe ≫ g'⟩ = futureMap J r ⟨e₂, fe ≫ h'⟩ := by
    change (⟨J.obj e₁, J.map (fe ≫ g')⟩ : Σ c, J.obj r ⟶ c) = ⟨J.obj e₂, J.map (fe ≫ h')⟩
    rw [J.map_comp, J.map_comp]
    have first : after (futureMap J d ⟨e₁, g'⟩) = after ⟨c, g⟩ := congrArg after liftG
    have second : after (futureMap J d ⟨e₂, h'⟩) = after ⟨c, h⟩ := congrArg after liftH
    change (⟨J.obj e₁, J.map fe ≫ J.map g'⟩ : Σ c, J.obj r ⟶ c) = ⟨c, J.map fe ≫ g⟩ at first
    change (⟨J.obj e₂, J.map fe ≫ J.map h'⟩ : Σ c, J.obj r ⟶ c) = ⟨c, J.map fe ≫ h⟩ at second
    rw [first, second, fac]
  obtain ⟨rfl, same⟩ := Sigma.mk.inj_iff.mp ((lifts r).injective mapped)
  have arrows : g' = h' := (cancel_epi fe).mp (eq_of_heq same)
  subst arrows
  exact eq_of_heq (Sigma.mk.inj_iff.mp (liftG.symm.trans liftH)).2

variable {B : C ⥤ Type u} {r d : D} (fe : r ⟶ d) [Epi fe] [Epi (J.map fe)]

/-- The delayed singleton born along `J.map fe`, read along `J`, is the delayed singleton born
along `fe` exactly when the factorization premise holds. -/
theorem delayed_precompose_eq_iff_lift (v : B.obj (J.obj d)) :
    (delayed (J.map fe) v).precompose J = delayed (B := J ⋙ B) fe v ↔
      FactorizationLift J fe := by
  constructor
  · intro same z f k fac
    have member : B.map k v ∈ ((delayed (J.map fe) v).precompose J).app f :=
      (mem_delayed (J.map fe) v (J.map f) _).mpr ⟨k, fac, rfl⟩
    rw [same] at member
    obtain ⟨l, fl, -⟩ := (mem_delayed (B := J ⋙ B) fe v f _).mp member
    refine ⟨l, fl, (cancel_epi (J.map fe)).mp ?_⟩
    rw [← J.map_comp, fl, fac]
  · intro lift
    apply Behavior.ext_mem
    intro z f b
    change b ∈ (delayed (J.map fe) v).app (J.map f) ↔ _
    constructor
    · intro member
      obtain ⟨k, fac, rfl⟩ := (mem_delayed (J.map fe) v (J.map f) b).mp member
      obtain ⟨l, fl, rfl⟩ := lift z f k fac
      exact (mem_delayed (B := J ⋙ B) fe v f _).mpr ⟨l, fl, rfl⟩
    · intro member
      obtain ⟨l, fl, rfl⟩ := (mem_delayed (B := J ⋙ B) fe v f b).mp member
      exact (mem_delayed (J.map fe) v (J.map f) _).mpr ⟨J.map l, by rw [← J.map_comp, fl], rfl⟩

/-- Under the factorization premise, the read-back delayed singleton is the delayed singleton
born along `fe`. -/
theorem delayed_precompose_eq_of_lift (lift : FactorizationLift J fe) (v : B.obj (J.obj d)) :
    (delayed (J.map fe) v).precompose J = delayed (B := J ⋙ B) fe v :=
  (delayed_precompose_eq_iff_lift J fe v).mpr lift

/-- Under unique future lifts, the read-back delayed singleton is the delayed singleton born
along `fe`. -/
theorem delayed_precompose_eq_of_uniqueFutureLift (lifts : UniqueFutureLift J)
    (v : B.obj (J.obj d)) :
    (delayed (J.map fe) v).precompose J = delayed (B := J ⋙ B) fe v :=
  delayed_precompose_eq_of_lift J fe (factorizationLift_of_uniqueFutureLift J lifts fe) v

/-! ## The C2 history projection -/

/-- The histories of C2: the root, the left branch `{0}` and its merge `{0, 1}`, the right
branch `{2}` and its merge `{2, 3}`. -/
def c2Histories : Finset (Finset (Fin 4)) := {∅, {0}, {0, 1}, {2}, {2, 3}}

/-- The C2 history tree, ordered by inclusion. -/
abbrev C2History := { s : Finset (Fin 4) // s ∈ c2Histories }

/-- The world coordinate of each history coordinate: `0` and `3` go to `0`, `1` and `2` go to
`1`. -/
def c2Edge : Fin 4 → Fin 2 := ![0, 1, 1, 0]

/-- The projection of a history to its endpoint in the C2 diamond. -/
def c2Projection : C2History ⥤ Finset (Fin 2) :=
  Monotone.functor (f := fun s : C2History => s.1.image c2Edge)
    fun _ _ le => Finset.image_subset_image le

/-- The root history. -/
def c2Root : C2History := ⟨∅, by decide⟩

/-- The left branch. -/
def c2Left : C2History := ⟨{0}, by decide⟩

/-- The right merge. -/
def c2RightTop : C2History := ⟨{2, 3}, by decide⟩

/-- The left merge. -/
def c2LeftTop : C2History := ⟨{0, 1}, by decide⟩

/-- The birth of the left branch. -/
def c2Birth : c2Root ⟶ c2Left := homOfLE (show c2Root.1 ⊆ c2Left.1 by decide)

instance c2Birth_epi : Epi c2Birth := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

instance c2Birth_map_epi : Epi (c2Projection.map c2Birth) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- The right merge factors through the left birth only after projection. -/
theorem c2_not_factorizationLift : ¬ FactorizationLift c2Projection c2Birth := by
  intro lift
  obtain ⟨l, -, -⟩ := lift c2RightTop (homOfLE (show c2Root.1 ⊆ c2RightTop.1 by decide))
    (homOfLE (show c2Left.1.image c2Edge ⊆ c2RightTop.1.image c2Edge by decide))
    (Subsingleton.elim _ _)
  exact absurd (leOfHom l : c2Left.1 ⊆ c2RightTop.1) (by decide)

/-- Without the premise the read-back delayed singleton differs from the history one. -/
theorem c2_delayed_precompose_ne :
    (delayed (c2Projection.map c2Birth) (B := (Functor.const (Finset (Fin 2))).obj Bool)
        true).precompose c2Projection ≠
      delayed (B := c2Projection ⋙ (Functor.const (Finset (Fin 2))).obj Bool) c2Birth true :=
  fun same => c2_not_factorizationLift
    ((delayed_precompose_eq_iff_lift (B := (Functor.const (Finset (Fin 2))).obj Bool)
      c2Projection c2Birth true).mp same)

/-- Arrows into equal targets of the thin world poset are heterogeneously equal. -/
theorem c2_heq_of_eq {A X Y : Finset (Fin 2)} (same : X = Y) (f : A ⟶ X) (g : A ⟶ Y) :
    HEq f g := by
  subst same
  exact heq_of_eq (Subsingleton.elim f g)

/-- The two merges project to one world, so future lifts are not unique. -/
theorem c2_not_uniqueFutureLift : ¬ UniqueFutureLift c2Projection := by
  intro lifts
  let left : c2Root ⟶ c2LeftTop := homOfLE (show c2Root.1 ⊆ c2LeftTop.1 by decide)
  let right : c2Root ⟶ c2RightTop := homOfLE (show c2Root.1 ⊆ c2RightTop.1 by decide)
  have mapped : futureMap c2Projection c2Root ⟨c2LeftTop, left⟩ =
      futureMap c2Projection c2Root ⟨c2RightTop, right⟩ :=
    Sigma.ext (show c2LeftTop.1.image c2Edge = c2RightTop.1.image c2Edge by decide)
      (c2_heq_of_eq (show c2LeftTop.1.image c2Edge = c2RightTop.1.image c2Edge by decide) _ _)
  have same := congrArg Subtype.val (Sigma.mk.inj_iff.mp ((lifts c2Root).injective mapped)).1
  exact absurd same (by decide)

end WorldLift

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.Sub.precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.Sub.precompose

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.precompose_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.precompose_union

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.FactorizationLift' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.FactorizationLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.factorizationLift_id' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.factorizationLift_id

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.factorizationLift_of_uniqueFutureLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.factorizationLift_of_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.epi_map_of_uniqueFutureLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.epi_map_of_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.delayed_precompose_eq_iff_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.delayed_precompose_eq_iff_lift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.delayed_precompose_eq_of_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.delayed_precompose_eq_of_lift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.delayed_precompose_eq_of_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.delayed_precompose_eq_of_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Histories' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Histories

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.C2History' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.C2History

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Edge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Edge

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Projection

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Root

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Left

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2RightTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2RightTop

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2LeftTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2LeftTop

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Birth

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Birth_epi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Birth_epi

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2Birth_map_epi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2Birth_map_epi

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2_not_factorizationLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2_not_factorizationLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2_delayed_precompose_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2_delayed_precompose_ne

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2_heq_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2_heq_of_eq

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.c2_not_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.c2_not_uniqueFutureLift
