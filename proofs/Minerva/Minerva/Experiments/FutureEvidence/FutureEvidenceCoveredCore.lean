import MinervaOrder.FutureEvidenceCoreRestriction
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Core restriction along a functor with covered future arrows

The question. Restriction along `J : D ⥤ C` preserves the hereditary transparent core
when `J` has unique future lifts (`core_mem_restrict_iff`), and more generally when
precomposition with `J` is a bijection of profiles and future arrows are covered
(`core_mem_restrict_iff_of_profileBijective`). `FutureEvidenceCoreRestrictionCollapse`
showed that unique future lifts are not necessary, by an equivalence of categories. Is
every functor that preserves the core a discrete opfibration up to equivalence, and is
preservation the same as invertible profile restriction with covered future arrows
(register Q418)?

Placement. The module is research on the future-evidence model with no consumer, so it
lives under `Minerva.Experiments.FutureEvidence`, beside `FutureEvidenceCoveredProfiles`.
It imports the landed restriction theorems from `MinervaOrder`.

Sufficiency. `core_mem_restrict_iff_of_covered`: covered future arrows and exact hulls
suffice. Coverage makes precomposition injective (`precompose_injective_of_covered`); the
hull of a precomposed profile precomposes to that profile for every functor with finite
hulls (`precompose_hullProfile_precompose`); so the hull of a precomposed profile is that
profile (`hullProfile_precompose_of_injective`), which is the one use of invertibility in
the proof of `restrict_cut`. Surjectivity of precomposition is not used.
`coreRestrictionIsoOfCovered` is the full algebra isomorphism between the restriction of
the core and the core of the restriction under the same two premises; it commutes with
the inclusions (`coreRestrictionIsoOfCovered_incl`), is the only map over the inclusion
(`coreRestrictionOfCovered_unique`), and is natural in full maps
(`coreRestrictionOfCovered_natural`), as `coreRestrictionIso` is under unique future
lifts.

Necessity. `retract_of_core_mem`: if restriction sends the restricted core into the core,
for every algebra and display, then every world `c` in the future of `J.obj d` is a retract
of `J.obj e` for some future world `e` of `d`. The display `witness J d c` holds, at each
world `o`, the sets of arrows `c ⟶ o` that do not factor through such a `J.obj e`. It is
a point at `J.obj e` for every future world `e` of `d`, so every element is in the
restricted core; on the free algebra
on one generator, the unit profile at `c` is in the core only if the identity of `c`
factors.

A partial order of worlds. A retract in a partial order is an equality, so there the
necessary condition is coverage. `core_preserved_iff_covered`: for a functor with exact
hulls into a partial order, restriction preserves the core, for every algebra and display,
exactly when every future arrow of `J.obj d` is the image of a future arrow of `d`.

The chain. `Chain.chain` sends the two-element chain to the point. Its future arrows are
covered and its hulls are exact, so it preserves the core
(`Chain.core_mem_restrict_iff_chain`). Precomposition with it is not surjective: a profile
over the chain may grow along the arrow (`Chain.not_profileBijective`). And `chain` is not
a discrete opfibration up to equivalence on either side: no functor with unique future
lifts goes from a category equivalent to the chain to a category equivalent to the point.
In such a codomain every arrow is invertible, a functor with unique future lifts then
lifts an arrow back, and the chain has an arrow with no arrow back
(`Chain.not_equivalent_to_opfibration`).
`Chain.preservation_not_opfibration` joins the three. Both questions of Q418 have the
answer no.

Non-claims. For a general category of worlds this module proves that covered future
arrows suffice and that retracts are necessary; the exact condition is in
`FutureEvidenceCoreCriterion`. Whether
coverage is necessary in general is not settled here; a paper argument, not checked in
Lean, says that an equivalence that misses an object preserves the core without covering
its arrows. `Exact J` is a premise throughout, because
restriction is defined from it. In the necessity statements preservation is the membership
equivalence, and the proof uses only the direction from the restricted core into the core.
The transport of couplings and sections stays stated under `UniqueFutureLift`. The chain
example lives in universe zero.
-/

namespace Minerva.Experiments.FutureEvidence.CoveredCore

open CategoryTheory MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.WorldLift

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

/-- Covered future arrows make precomposition injective: a profile at `J.obj d` is read
from its components along the arrows `J.map g`. -/
theorem precompose_injective_of_covered
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (B : C ⥤ Type u) (d : D) :
    Function.Injective (fun Q : Behavior B (J.obj d) => Q.precompose J) := by
  intro Q Q' same
  apply Behavior.ext
  intro c f
  obtain ⟨⟨e, g⟩, hfg⟩ := coverage d ⟨c, f⟩
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hfg
  exact congrArg (fun P : Behavior (J ⋙ B) d => P.app g) same

/-- The hull of a precomposed profile precomposes to that profile, for every functor with
finite hulls. -/
theorem precompose_hullProfile_precompose (finite : HullFinite J) {B : C ⥤ Type u} {d : D}
    (Q : Behavior B (J.obj d)) :
    (hullProfile J finite (Q.precompose J)).precompose J = Q.precompose J := by
  apply Behavior.ext_mem
  intro e h x
  constructor
  · intro member
    have hx : x ∈ hull J (Q.precompose J) (J.map h) := (Set.Finite.mem_toFinset _).mp member
    obtain ⟨k, h', g, factor, y, hy, rfl⟩ := hx
    have moved := Q.transport (J.map h') g hy
    rwa [factor] at moved
  · intro member
    exact (Set.Finite.mem_toFinset _).mpr (hull_intro J (Q.precompose J) h member)

/-- With injective precomposition, the hull of a precomposed profile is that profile. -/
theorem hullProfile_precompose_of_injective
    (injective : ∀ (B : C ⥤ Type u) (d : D),
      Function.Injective (fun Q : Behavior B (J.obj d) => Q.precompose J))
    (finite : HullFinite J) {B : C ⥤ Type u} {d : D} (Q : Behavior B (J.obj d)) :
    hullProfile J finite (Q.precompose J) = Q :=
  injective B d (precompose_hullProfile_precompose J finite Q)

/-- With injective precomposition, restriction preserves cuts. -/
theorem restrict_cut_of_injective
    (injective : ∀ (B : C ⥤ Type u) (d : D),
      Function.Injective (fun Q : Behavior B (J.obj d) => Q.precompose J))
    (exact : Exact J) (X : Algebra C) {d : D} (S : Cosieve (J.obj d))
    (x : X.A.obj (J.obj d)) :
    cut (restrictObj J exact X) (precomposeCosieve J S) x = cut X S x := by
  change X.a.app _ (hullProfile J exact.finite
    ((Behavior.pure (B := J ⋙ X.A) x).mask (precomposeCosieve J S))) = X.a.app _ _
  have pure : (Behavior.pure (B := X.A) x).precompose J =
      Behavior.pure (B := J ⋙ X.A) x := rfl
  rw [← pure, ← precompose_mask, hullProfile_precompose_of_injective J injective]

/-- **Covered future arrows suffice.** Restriction along a functor with covered future
arrows and exact hulls preserves the hereditary transparent core. Invertible profile
restriction is not a premise. -/
theorem core_mem_restrict_iff_of_covered
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) {d : D} (x : X.A.obj (J.obj d)) :
    (core (restrictObj J exact X) (J ⋙ H)).mem d x ↔ (core X H).mem (J.obj d) x := by
  have cuts : ∀ {e : D} (h h' : H.obj (J.obj e)) (y : X.A.obj (J.obj e)),
      mergeCut (restrictObj J exact X) (J ⋙ H) h h' y = mergeCut X H h h' y :=
    fun h h' y => restrict_cut_of_injective J (precompose_injective_of_covered J coverage)
      exact X (merge H h h') y
  constructor
  · intro member c f h h'
    obtain ⟨⟨e, g⟩, same⟩ := coverage d ⟨c, f⟩
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp same
    exact (cuts h h' _).symm.trans (member e g h h')
  · intro member e g h h'
    exact (cuts h h' _).trans (member (J.obj e) (J.map g) h h')

/-! ## The isomorphism under covered future arrows -/

/-- The carrier isomorphism between the restriction of the core and the core of the
restriction, under covered future arrows. -/
noncomputable def coreRestrictionCarrierOfCovered
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) :
    (restrictObj J exact (core X H).algebra).A ≅
      (core (restrictObj J exact X) (J ⋙ H)).algebra.A :=
  NatIso.ofComponents (fun d => Equiv.toIso {
    toFun x := ⟨x.1, (core_mem_restrict_iff_of_covered J coverage exact X H x.1).mpr x.2⟩
    invFun x := ⟨x.1, (core_mem_restrict_iff_of_covered J coverage exact X H x.1).mp x.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }) (by intros; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Under covered future arrows and exact hulls, the restriction of the core is the core
of the restriction, as full algebras. -/
noncomputable def coreRestrictionIsoOfCovered
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) :
    restrictObj J exact (core X H).algebra ≅
      (core (restrictObj J exact X) (J ⋙ H)).algebra :=
  Monad.Algebra.isoMk (coreRestrictionCarrierOfCovered J coverage exact X H) (by
    ext d R
    apply Subtype.ext
    change X.a.app _ (hullProfile J exact.finite
      ((R.map (coreRestrictionCarrierOfCovered J coverage exact X H).hom).map
        (core (restrictObj J exact X) (J ⋙ H)).inclusion)) =
      X.a.app _ ((hullProfile J exact.finite R).map (core X H).inclusion)
    rw [Behavior.map_map, ← hullProfile_map]
    rfl)

/-- The isomorphism commutes with the inclusions of the cores. -/
theorem coreRestrictionIsoOfCovered_incl
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) :
    (coreRestrictionIsoOfCovered J coverage exact X H).hom ≫
      (core (restrictObj J exact X) (J ⋙ H)).incl =
      (restriction J exact).map (core X H).incl := by
  apply Monad.Algebra.Hom.ext
  rfl

/-- The isomorphism is the only map over the inclusion of the core. -/
theorem coreRestrictionOfCovered_unique
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u)
    (m : restrictObj J exact (core X H).algebra ⟶
      (core (restrictObj J exact X) (J ⋙ H)).algebra)
    (over : m ≫ (core (restrictObj J exact X) (J ⋙ H)).incl =
      (restriction J exact).map (core X H).incl) :
    m = (coreRestrictionIsoOfCovered J coverage exact X H).hom :=
  (core (restrictObj J exact X) (J ⋙ H)).hom_ext
    (over.trans (coreRestrictionIsoOfCovered_incl J coverage exact X H).symm)

/-- The isomorphism is natural in full maps. -/
theorem coreRestrictionOfCovered_natural
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (exact : Exact J)
    {X Y : Algebra C} (H : C ⥤ Type u) (f : X ⟶ Y) :
    (restriction J exact).map (Core.map X H f) ≫
        (coreRestrictionIsoOfCovered J coverage exact Y H).hom =
      (coreRestrictionIsoOfCovered J coverage exact X H).hom ≫
        Core.map (restrictObj J exact X) (J ⋙ H) ((restriction J exact).map f) := by
  apply Monad.Algebra.Hom.ext
  rfl

/-! ## Necessity of retracts, and of coverage over a partial order -/

/-- The arrow `v` factors through the image of a future world of `d`. -/
def Factors (d : D) {c o : C} (v : c ⟶ o) : Prop :=
  ∃ (e : D) (_ : d ⟶ e) (a : c ⟶ J.obj e) (b : J.obj e ⟶ o), a ≫ b = v

variable {J} in
theorem Factors.comp {d : D} {c o o' : C} {v : c ⟶ o} (h : Factors J d v) (w : o ⟶ o') :
    Factors J d (v ≫ w) := by
  obtain ⟨e, g, a, b, rfl⟩ := h
  exact ⟨e, g, a, b ≫ w, (Category.assoc _ _ _).symm⟩

/-- The display of the necessity argument: at `o`, the sets of arrows `c ⟶ o` that do not
factor through the image of a future world of `d`, transported by composition. -/
def witness (d : D) (c : C) : C ⥤ Type u where
  obj o := Set {v : c ⟶ o // ¬Factors J d v}
  map w := ↾fun S => {v' | ∃ v ∈ S, v.1 ≫ w = v'.1}
  map_id o := by
    ext S v'
    constructor
    · rintro ⟨v, hv, same⟩
      have : v = v' := Subtype.ext (by simpa using same)
      exact this ▸ hv
    · intro hv
      exact ⟨v', hv, Category.comp_id _⟩
  map_comp w w' := by
    ext S v''
    constructor
    · rintro ⟨v, hv, same⟩
      have hnot : ¬Factors J d (v.1 ≫ w) := fun h =>
        v''.2 (by rw [← same, ← Category.assoc]; exact h.comp w')
      exact ⟨⟨v.1 ≫ w, hnot⟩, ⟨v, hv, rfl⟩, by rw [Category.assoc]; exact same⟩
    · rintro ⟨v', ⟨v, hv, same⟩, same'⟩
      exact ⟨v, hv, by rw [← Category.assoc, same]; exact same'⟩

/-- **Retracts are necessary.** If restriction along `J` sends the restricted core into the
core, for every algebra and display, then every world `c` in the future of `J.obj d` is a
retract of the image of a future world of `d`. -/
theorem retract_of_core_mem (exact : Exact J)
    (preserves : ∀ (X : Algebra C) (H : C ⥤ Type u) (d : D) (x : X.A.obj (J.obj d)),
      (core (restrictObj J exact X) (J ⋙ H)).mem d x → (core X H).mem (J.obj d) x)
    {d : D} {c : C} (f : J.obj d ⟶ c) : Factors J d (𝟙 c) := by
  by_contra hid
  let E : C ⥤ Type u := (Functor.const C).obj PUnit
  let x : Behavior E (J.obj d) := Behavior.pure (B := E) PUnit.unit
  have hres : (core (restrictObj J exact (monad.free.obj E)) (J ⋙ witness J d c)).mem d x := by
    intro e g k k'
    have same : k = k' :=
      Set.ext fun v => (v.2 ⟨e, g, v.1, 𝟙 _, Category.comp_id _⟩).elim
    subst same
    exact MergeCut.self _ _ _ _
  let h : Set {v : c ⟶ c // ¬Factors J d v} := {⟨𝟙 c, hid⟩}
  let h' : Set {v : c ⟶ c // ¬Factors J d v} := ∅
  have hcore := preserves (monad.free.obj E) (witness J d c) d x hres c f h h'
  have hmap : (monad.free.obj E).A.map f x = Behavior.pure (B := E) (PUnit.unit : E.obj c) := by
    show x.restrict f = _
    rw [Behavior.restrict_pure]
    rfl
  rw [hmap] at hcore
  change cut (monad.free.obj E) _ (Behavior.pure (B := E) (PUnit.unit : E.obj c)) =
    Behavior.pure (B := E) (PUnit.unit : E.obj c) at hcore
  rw [Cut.free] at hcore
  have member : (PUnit.unit : E.obj c) ∈
      ((Behavior.pure (B := E) (PUnit.unit : E.obj c)).mask
        (merge (witness J d c) h h')).app (𝟙 c) := by
    rw [hcore, Behavior.pure_current]
    exact Finset.mem_singleton_self _
  have inside := ((Behavior.mem_mask (Behavior.pure (B := E) (PUnit.unit : E.obj c))
    (merge (witness J d c) h h') (𝟙 c) _).mp member).1
  exact Set.singleton_ne_empty _ ((Merge.id_iff (witness J d c) h h').mp inside)

end Minerva.Experiments.FutureEvidence.CoveredCore

namespace Minerva.Experiments.FutureEvidence.CoveredCore

open CategoryTheory MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.WorldLift

universe u

variable {P : Type u} [PartialOrder P] {D : Type u} [Category.{u} D] (J : D ⥤ P)

/-- Over a partial order of worlds, a functor whose restriction sends the restricted core
into the core has covered future arrows: a retract in a partial order is an equality. -/
theorem covered_of_core_mem (exact : Exact J)
    (preserves : ∀ (X : Algebra P) (H : P ⥤ Type u) (d : D) (x : X.A.obj (J.obj d)),
      (core (restrictObj J exact X) (J ⋙ H)).mem d x → (core X H).mem (J.obj d) x) (d : D) :
    Function.Surjective (futureMap J d) := by
  rintro ⟨c, f⟩
  obtain ⟨e, g, a, b, -⟩ := retract_of_core_mem J exact preserves f
  have hc : J.obj e = c := le_antisymm (leOfHom b) (leOfHom a)
  subst hc
  exact ⟨⟨e, g⟩, Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩

/-- **Over a partial order of worlds, preservation is coverage.** For a functor with exact
hulls into a partial order, restriction preserves the hereditary transparent core, for
every algebra and display, exactly when every future arrow of `J.obj d` is the image of a
future arrow of `d`. -/
theorem core_preserved_iff_covered (exact : Exact J) :
    (∀ (X : Algebra P) (H : P ⥤ Type u) (d : D) (x : X.A.obj (J.obj d)),
        (core (restrictObj J exact X) (J ⋙ H)).mem d x ↔ (core X H).mem (J.obj d) x) ↔
      ∀ d, Function.Surjective (futureMap J d) :=
  ⟨fun preserves => covered_of_core_mem J exact fun X H d x => (preserves X H d x).mp,
    fun coverage X H _ x => core_mem_restrict_iff_of_covered J coverage exact X H x⟩

end Minerva.Experiments.FutureEvidence.CoveredCore

/-! ## The chain over the point -/

namespace Minerva.Experiments.FutureEvidence.CoveredCore.Chain

open CategoryTheory MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.WorldLift

/-- The two-element chain, sent to the point. -/
def chain : Fin 2 ⥤ Discrete PUnit.{1} :=
  (Functor.const (Fin 2)).obj ⟨PUnit.unit⟩

/-- Every future arrow of the point is the image of a future arrow. -/
theorem coverage (d : Fin 2) : Function.Surjective (futureMap chain d) := by
  rintro ⟨⟨⟨⟩⟩, f⟩
  refine ⟨⟨d, 𝟙 d⟩, ?_⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Subsingleton.elim _ _

private theorem map_eq {B : Discrete PUnit.{1} ⥤ Type} {k l : Fin 2} (g : k ⟶ l)
    (b : (chain ⋙ B).obj k) : (chain ⋙ B).map g b = b := by
  show (ConcreteCategory.hom (B.map (𝟙 _))) b = b
  rw [B.map_id]
  rfl

private theorem point_map {B : Discrete PUnit.{1} ⥤ Type}
    (g : (⟨PUnit.unit⟩ : Discrete PUnit.{1}) ⟶ ⟨PUnit.unit⟩) (b : B.obj ⟨PUnit.unit⟩) :
    B.map g b = b := by
  have hg : g = 𝟙 _ := Subsingleton.elim _ _
  subst hg
  show (ConcreteCategory.hom (B.map (𝟙 _))) b = b
  rw [B.map_id]
  rfl

/-- The arrow to the top of the chain. -/
private def top (d : Fin 2) : d ⟶ Fin.last 1 := homOfLE (Fin.le_last d)

/-- A profile over the chain is included in its component at the top. -/
private theorem app_subset_top {B : Discrete PUnit.{1} ⥤ Type} {d e : Fin 2}
    (R : Behavior (chain ⋙ B) d) (h : d ⟶ e) {x : (chain ⋙ B).obj e} (member : x ∈ R.app h) :
    x ∈ R.app (top d) := by
  have moved := R.transport h (top e) member
  rw [map_eq] at moved
  have hcomp : h ≫ top e = top d := Subsingleton.elim _ _
  rwa [hcomp] at moved

/-- The hull along `chain` is finite and stable. -/
theorem exact : Exact chain where
  finite := by
    rintro B d R ⟨⟨⟩⟩ f
    refine (Finset.finite_toSet (R.app (top d))).subset ?_
    rintro y ⟨k, h, g, -, x, member, rfl⟩
    rw [point_map g x]
    exact app_subset_top R h member
  stable := by
    rintro B d e R a ⟨⟨⟩⟩ f
    apply Set.Subset.antisymm (hull_restrict_subset chain R a f)
    rintro y ⟨k, h, g, -, x, member, rfl⟩
    refine ⟨Fin.last 1, top e, g, Subsingleton.elim _ _, x, ?_, rfl⟩
    have hcomp : a ≫ top e = top d := Subsingleton.elim _ _
    show x ∈ R.app (a ≫ top e)
    rw [hcomp]
    exact app_subset_top R h member

/-- Restriction along `chain` preserves the hereditary transparent core. -/
theorem core_mem_restrict_iff_chain (X : Algebra (Discrete PUnit.{1}))
    (H : Discrete PUnit.{1} ⥤ Type) {d : Fin 2} (x : X.A.obj (chain.obj d)) :
    (core (restrictObj chain exact X) (chain ⋙ H)).mem d x ↔
      (core X H).mem (chain.obj d) x :=
  core_mem_restrict_iff_of_covered chain coverage exact X H x

/-- Precomposition with `chain` is not surjective: a profile over the chain may grow along
its arrow, and a precomposed profile is constant. -/
theorem not_profileBijective : ¬ProfileBijective chain := by
  intro bijective
  let B : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj PUnit
  let R : Behavior (chain ⋙ B) (0 : Fin 2) :=
    { app := fun {e} _ => if e = Fin.last 1 then {PUnit.unit} else ∅
      transport := by
        intro d e f g b member
        by_cases hd : d = Fin.last 1
        · have he : e = Fin.last 1 := le_antisymm (Fin.le_last e) (hd ▸ leOfHom g)
          rw [if_pos he]
          exact Finset.mem_singleton.mpr rfl
        · rw [if_neg hd] at member
          exact absurd member (Finset.notMem_empty b) }
  obtain ⟨Q, hQ⟩ := (bijective B 0).surjective R
  have h0 : R.app (𝟙 (0 : Fin 2)) = Q.app (𝟙 _) :=
    congrArg (fun P : Behavior (chain ⋙ B) (0 : Fin 2) => P.app (𝟙 (0 : Fin 2))) hQ.symm
  have h1 : R.app (top 0) = Q.app (𝟙 _) :=
    congrArg (fun P : Behavior (chain ⋙ B) (0 : Fin 2) => P.app (top 0)) hQ.symm
  have hne : R.app (𝟙 (0 : Fin 2)) ≠ R.app (top 0) := by
    have e0 : R.app (𝟙 (0 : Fin 2)) = ∅ := by simp [R, Fin.last]
    have e1 : R.app (top 0) = {PUnit.unit} := by simp [R]
    rw [e0, e1]
    exact (Finset.singleton_ne_empty _).symm
  exact hne (h0.trans h1.symm)

/-- `chain` does not have unique future lifts. -/
theorem not_uniqueFutureLift : ¬UniqueFutureLift chain :=
  fun lifts => not_profileBijective (profileBijective_of_uniqueFutureLift chain lifts)

/-- The chain is not a discrete opfibration up to equivalence, on either side: no functor
with unique future lifts goes from a category equivalent to the chain to a category
equivalent to the point. In the codomain every arrow is invertible. The lift of the
inverse of the image of the arrow of the chain composes with that image to a lift of an
identity, so it is an arrow back, and the chain has none. -/
theorem not_equivalent_to_opfibration :
    ¬∃ (D' C' : Type) (_ : Category.{0} D') (_ : Category.{0} C') (_ : Fin 2 ≌ D')
      (_ : C' ≌ Discrete PUnit.{1}) (F : D' ⥤ C'), UniqueFutureLift F := by
  rintro ⟨D', C', instD, instC, E, E', F, lifts⟩
  let a : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  haveI hiso : IsIso (F.map (E.functor.map a)) := isIso_of_reflects_iso _ E'.functor
  obtain ⟨⟨e, b⟩, hb⟩ := (lifts (E.functor.obj 1)).surjective
    ⟨F.obj (E.functor.obj 0), inv (F.map (E.functor.map a))⟩
  have key : ∀ p : (Σ c : C', F.obj (E.functor.obj 1) ⟶ c),
      p = ⟨F.obj (E.functor.obj 0), inv (F.map (E.functor.map a))⟩ →
      (⟨p.1, F.map (E.functor.map a) ≫ p.2⟩ : Σ c : C', F.obj (E.functor.obj 0) ⟶ c) =
        ⟨F.obj (E.functor.obj 0), 𝟙 _⟩ := by
    rintro _ rfl
    simp
  have hsame : (⟨e, E.functor.map a ≫ b⟩ : Σ e, E.functor.obj 0 ⟶ e) =
      ⟨E.functor.obj 0, 𝟙 _⟩ := by
    apply (lifts (E.functor.obj 0)).injective
    have h1 := key _ hb
    simp only [futureMap] at h1 ⊢
    rw [F.map_comp, F.map_id]
    exact h1
  have he : e = E.functor.obj 0 := congrArg Sigma.fst hsame
  have back : (1 : Fin 2) ⟶ 0 := E.functor.preimage (b ≫ eqToHom he)
  exact absurd (leOfHom back) (by decide)

/-- **Preservation is not a discrete opfibration up to equivalence, and it does not need
invertible profile restriction** (register Q418). Restriction along `chain` preserves the
hereditary transparent core for every algebra and display; precomposition with `chain` is
not a bijection of profiles; and no functor with unique future lifts goes from a category
equivalent to the chain to a category equivalent to the point. -/
theorem preservation_not_opfibration :
    (∀ (X : Algebra (Discrete PUnit.{1})) (H : Discrete PUnit.{1} ⥤ Type) (d : Fin 2)
        (x : X.A.obj (chain.obj d)),
        (core (restrictObj chain exact X) (chain ⋙ H)).mem d x ↔
          (core X H).mem (chain.obj d) x) ∧
      ¬ProfileBijective chain ∧
      ¬∃ (D' C' : Type) (_ : Category.{0} D') (_ : Category.{0} C') (_ : Fin 2 ≌ D')
        (_ : C' ≌ Discrete PUnit.{1}) (F : D' ⥤ C'), UniqueFutureLift F :=
  ⟨fun X H _ x => core_mem_restrict_iff_chain X H x, not_profileBijective,
    not_equivalent_to_opfibration⟩

end Minerva.Experiments.FutureEvidence.CoveredCore.Chain

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.precompose_injective_of_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.precompose_injective_of_covered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.precompose_hullProfile_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.precompose_hullProfile_precompose

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.hullProfile_precompose_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.hullProfile_precompose_of_injective

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.restrict_cut_of_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.restrict_cut_of_injective

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.core_mem_restrict_iff_of_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.core_mem_restrict_iff_of_covered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionIsoOfCovered_incl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionIsoOfCovered_incl

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionOfCovered_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionOfCovered_unique

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionOfCovered_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionOfCovered_natural

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Factors.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Factors.comp

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.retract_of_core_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.retract_of_core_mem

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.covered_of_core_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.covered_of_core_mem

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.core_preserved_iff_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.core_preserved_iff_covered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.coverage

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.exact

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.core_mem_restrict_iff_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.core_mem_restrict_iff_chain

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.not_profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.not_profileBijective

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.not_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.not_uniqueFutureLift

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.not_equivalent_to_opfibration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.not_equivalent_to_opfibration

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.preservation_not_opfibration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.preservation_not_opfibration

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionCarrierOfCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionCarrierOfCovered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionIsoOfCovered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.coreRestrictionIsoOfCovered

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Factors' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Factors

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.witness

/-- info: 'Minerva.Experiments.FutureEvidence.CoveredCore.Chain.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CoveredCore.Chain.chain
