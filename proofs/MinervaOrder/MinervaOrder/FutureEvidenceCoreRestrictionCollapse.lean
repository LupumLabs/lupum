import MinervaOrder.FutureEvidenceCoreRestriction
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Core restriction along a functor that is not a discrete opfibration

The question. Restriction along `J : D ⥤ C` preserves the hereditary transparent
core when `J` has unique future lifts, the discrete-opfibration condition
(`core_mem_restrict_iff`). Does preservation force unique future lifts (register
Q360)?

The answer is no. `collapse` sends the category on two objects with exactly one
arrow between any two objects to the one-object category with only the identity.
From either object there are two future arrows over the one arrow of the point,
so lifts are not unique (`not_uniqueFutureLift`). Every future arrow is covered
(`coverage`). A behaviour over the two objects takes the same finite set at both,
because the arrows are mutually inverse, so precomposition is a bijection of
behaviours (`profileBijective`), and the hull is finite and stable (`exact`).
`core_mem_restrict_iff_of_profileBijective` then gives preservation
(`core_mem_restrict_iff_collapse`, `preservation_without_unique_lifts`).

Non-claims. This refutes necessity of unique future lifts only, and for a weak
reason: `collapse` is an equivalence of categories, since a codiscrete category on
an inhabited type is equivalent to the point. `UniqueFutureLift` counts the targets
of lifts and is not invariant under equivalence; the example shows that, and no
more. It gives no functor that preserves the core and is not an equivalence.
`Minerva.Experiments.FutureEvidence.FutureEvidenceCoveredCore` answers the two questions that this left
open: a functor that preserves the core need not have unique future lifts after
equivalences of its domain and codomain, and preservation does not need
invertible profile restriction. Preservation here is the membership
equivalence; the isomorphism `coreRestrictionIso` is stated under `UniqueFutureLift`
only and is not restated for `collapse`. Over the point the core is elementary: an element is in it
iff the display has at most one element or the element is the bottom of the
algebra. The example lives in universe zero.
-/

namespace MinervaOrder.FutureEvidence.WorldLift.Collapse

open CategoryTheory

/-- The two-object category with one arrow between any two objects, sent to the point. -/
def collapse : Codiscrete Bool ⥤ Discrete PUnit.{1} :=
  (Functor.const (Codiscrete Bool)).obj ⟨PUnit.unit⟩

/-- Two future arrows lie over the one arrow of the point. -/
theorem not_uniqueFutureLift : ¬UniqueFutureLift collapse := by
  intro lifts
  have same : futureMap collapse ⟨false⟩ ⟨⟨false⟩, ⟨⟩⟩ =
      futureMap collapse ⟨false⟩ ⟨⟨true⟩, ⟨⟩⟩ := rfl
  have := (lifts ⟨false⟩).injective same
  simp at this

/-- Every future arrow of the point is the image of a future arrow. -/
theorem coverage (d : Codiscrete Bool) : Function.Surjective (futureMap collapse d) := by
  rintro ⟨⟨⟨⟩⟩, f⟩
  refine ⟨⟨d, ⟨⟩⟩, ?_⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Subsingleton.elim _ _

/-- A behaviour over the two objects takes one finite set. -/
theorem app_eq {B : Discrete PUnit.{1} ⥤ Type} {d e : Codiscrete Bool}
    (R : Behavior (collapse ⋙ B) d) (h : d ⟶ e) : R.app h = R.app (𝟙 d) := by
  have hid : ∀ {k l : Codiscrete Bool} (g : k ⟶ l) (b : (collapse ⋙ B).obj k),
      (collapse ⋙ B).map g b = b := by
    intro k l g b
    show (ConcreteCategory.hom (B.map (𝟙 _))) b = b
    rw [B.map_id]
    rfl
  ext b
  constructor
  · intro member
    have moved := R.transport (d := e) (e := d) h ⟨⟩ member
    rwa [hid] at moved
  · intro member
    have moved := R.transport (𝟙 d) h member
    rwa [hid, Category.id_comp] at moved

/-- Precomposition with `collapse` is a bijection of behaviours. -/
theorem profileBijective : ProfileBijective collapse := by
  intro B d
  constructor
  · intro Q Q' same
    apply Behavior.ext
    rintro ⟨⟨⟩⟩ f
    have hf : f = collapse.map (𝟙 d) := Subsingleton.elim _ _
    rw [hf]
    exact congrArg (fun P : Behavior (collapse ⋙ B) d => P.app (𝟙 d)) same
  · intro R
    refine ⟨{ app := fun {c} _ => match c with | ⟨⟨⟩⟩ => R.app (𝟙 d), transport := ?_ }, ?_⟩
    · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f g b member
      have hg : g = 𝟙 _ := Subsingleton.elim _ _
      subst hg
      simpa using member
    · apply Behavior.ext
      intro e h
      exact (app_eq R h).symm

/-- The hull along `collapse` is finite and stable. -/
theorem exact : Exact collapse where
  finite := hullFinite_of_profileBijective collapse profileBijective
  stable := by
    intro B d e R a c f
    apply Set.Subset.antisymm (hull_restrict_subset collapse R a f)
    rintro y ⟨k, h, g, -, x, member, rfl⟩
    exact ⟨k, ⟨⟩, g, Subsingleton.elim _ _, x, member, rfl⟩

/-- Restriction along `collapse` preserves the hereditary transparent core. -/
theorem core_mem_restrict_iff_collapse (X : Algebra (Discrete PUnit.{1}))
    (H : Discrete PUnit.{1} ⥤ Type) {d : Codiscrete Bool} (x : X.A.obj (collapse.obj d)) :
    (core (restrictObj collapse exact X) (collapse ⋙ H)).mem d x ↔
      (core X H).mem (collapse.obj d) x :=
  core_mem_restrict_iff_of_profileBijective collapse profileBijective coverage exact X H x

/-- **Preservation does not force unique future lifts** (register Q360). -/
theorem preservation_without_unique_lifts :
    ¬UniqueFutureLift collapse ∧
      ∀ (X : Algebra (Discrete PUnit.{1})) (H : Discrete PUnit.{1} ⥤ Type)
        (d : Codiscrete Bool) (x : X.A.obj (collapse.obj d)),
        (core (restrictObj collapse exact X) (collapse ⋙ H)).mem d x ↔
          (core X H).mem (collapse.obj d) x :=
  ⟨not_uniqueFutureLift, fun X H _ x => core_mem_restrict_iff_collapse X H x⟩

end MinervaOrder.FutureEvidence.WorldLift.Collapse

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Collapse.not_uniqueFutureLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Collapse.not_uniqueFutureLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Collapse.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Collapse.coverage

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Collapse.app_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Collapse.app_eq

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Collapse.profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Collapse.profileBijective

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Collapse.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Collapse.exact

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Collapse.core_mem_restrict_iff_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Collapse.core_mem_restrict_iff_collapse

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Collapse.preservation_without_unique_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Collapse.preservation_without_unique_lifts
