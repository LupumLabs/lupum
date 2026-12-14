import Minerva.Experiments.FutureEvidence.ProfilePartialElements
import MinervaOrder.FutureEvidenceDelayedBirth

/-!
# Birth tuples as partial values

A family of births is a family of arrows `f i : c ⟶ d i` with values `v i` at their targets.
The family is compatible when every two births, `i = j` included, agree on every common future
(`BirthsCompatible`, by the landed `BirthsAgree`). The birth cosieve holds the arrows that factor
through some birth arrow (`birthCosieve`).

`birthEquiv` is a bijection between compatible birth tuples and the partial values of
`ProfilePartialElements` whose domain is the birth cosieve. It needs no epimorphism. When every
birth arrow is an epimorphism and the index type is finite, the profile of the glued value is the
union of the delayed singletons (`birthEquiv_toProfile`), and that union has subsingleton support
exactly when the family is compatible (`unionDelayed_sub_iff`). This is the finite-family form of
`union_delayed_sub_iff`.

A specification is a predicate on sections, not a section. A predicate on an arbitrary type of
assignments descends along an observation into sections exactly when it is saturated; this is
Mathlib's `Function.FactorsThrough` (`spec_factors_iff`), and the factor is unique on the image
(`spec_factor_unique`).

Boundary: no merge coherence, no infinite run and no consumer event is modeled.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileBirthSections

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfilePartialElements

universe u w

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u} {c : C} {I : Type w} {d : I → C}

/-- Every two births agree on every common future of their arrows; `i = j` is included. -/
def BirthsCompatible (f : ∀ i, c ⟶ d i) (v : ∀ i, B.obj (d i)) : Prop :=
  ∀ i j, BirthsAgree (f i) (f j) (v i) (v j)

/-- The arrows that factor through some birth arrow. -/
def birthCosieve (f : ∀ i, c ⟶ d i) : Cosieve c where
  arrows {e} g := ∃ i, ∃ k : d i ⟶ e, f i ≫ k = g
  closed g := by
    rintro ⟨i, k, rfl⟩
    exact ⟨i, k ≫ g, (Category.assoc _ _ _).symm⟩

theorem birth_mem (f : ∀ i, c ⟶ d i) (i : I) : (birthCosieve f).arrows (f i) :=
  ⟨i, 𝟙 _, Category.comp_id _⟩

open Classical in
/-- The union of the delayed singletons of a finite family of epi births. -/
noncomputable def unionDelayed [Fintype I] (f : ∀ i, c ⟶ d i) [∀ i, Epi (f i)]
    (v : ∀ i, B.obj (d i)) : Behavior B c where
  app g := Finset.univ.biUnion fun i => (delayed (f i) (v i)).app g
  transport := by
    intro e e' g h b member
    obtain ⟨i, -, inner⟩ := Finset.mem_biUnion.mp member
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (delayed (f i) (v i)).transport g h inner⟩

theorem mem_unionDelayed [Fintype I] (f : ∀ i, c ⟶ d i) [∀ i, Epi (f i)]
    (v : ∀ i, B.obj (d i)) {e : C} (g : c ⟶ e) (b : B.obj e) :
    b ∈ (unionDelayed f v).app g ↔ ∃ i, ∃ k : d i ⟶ e, f i ≫ k = g ∧ B.map k (v i) = b := by
  classical
  change b ∈ Finset.univ.biUnion (fun i => (delayed (f i) (v i)).app g) ↔ _
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i, -, member⟩
    exact ⟨i, (mem_delayed (f i) (v i) g b).mp member⟩
  · rintro ⟨i, found⟩
    exact ⟨i, Finset.mem_univ _, (mem_delayed (f i) (v i) g b).mpr found⟩

/-- The finite-family union criterion: the union of the delayed singletons has subsingleton
support exactly when the birth tuple is compatible. -/
theorem unionDelayed_sub_iff [Fintype I] (f : ∀ i, c ⟶ d i) [∀ i, Epi (f i)]
    (v : ∀ i, B.obj (d i)) : (unionDelayed f v).Sub ↔ BirthsCompatible f v := by
  unfold BirthsCompatible BirthsAgree
  constructor
  · intro sub i j e k₁ k₂ same
    have first : B.map k₁ (v i) ∈ (unionDelayed f v).app (f i ≫ k₁) :=
      (mem_unionDelayed f v _ _).mpr ⟨i, k₁, rfl, rfl⟩
    have second : B.map k₂ (v j) ∈ (unionDelayed f v).app (f i ≫ k₁) :=
      (mem_unionDelayed f v _ _).mpr ⟨j, k₂, same.symm, rfl⟩
    exact Finset.card_le_one.mp (sub e (f i ≫ k₁)) _ first _ second
  · intro compatible e g
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨i, k₁, fac₁, rfl⟩ := (mem_unionDelayed f v g a).mp ha
    obtain ⟨j, k₂, fac₂, rfl⟩ := (mem_unionDelayed f v g b).mp hb
    exact compatible i j e k₁ k₂ (fac₁.trans fac₂.symm)

/-- A partial value reads equal values at equal arrows. -/
theorem value_congr {p : PartialValue B c} {e : C} {g g' : c ⟶ e} (same : g = g')
    (h : p.domain.arrows g) (h' : p.domain.arrows g') : p.value g h = p.value g' h' := by
  subst same
  rfl

/-- The partial value glued from a compatible tuple: at an arrow `f i ≫ k` it reads
`B.map k (v i)`. -/
noncomputable def glue (f : ∀ i, c ⟶ d i) (v : ∀ i, B.obj (d i))
    (compatible : BirthsCompatible f v) : PartialValue B c where
  domain := birthCosieve f
  value _ h := B.map h.choose_spec.choose (v h.choose)
  naturality g g' h := by
    have fac := h.choose_spec.choose_spec
    have fac' := ((birthCosieve f).closed g' h).choose_spec.choose_spec
    rw [← Functor.map_comp_apply]
    apply compatible _ _
    rw [fac', ← Category.assoc, fac]

theorem glue_value (f : ∀ i, c ⟶ d i) (v : ∀ i, B.obj (d i))
    (compatible : BirthsCompatible f v) {e : C} (i : I) (k : d i ⟶ e)
    (h : (birthCosieve f).arrows (f i ≫ k)) : (glue f v compatible).value (f i ≫ k) h = B.map k (v i) :=
  compatible _ _ _ _ _ (h.choose_spec.choose_spec)

/-- Sections of the diagram on the birth cosieve. -/
abbrev BirthSection (B : C ⥤ Type u) (f : ∀ i, c ⟶ d i) :=
  { p : PartialValue B c // p.domain = birthCosieve f }

/-- The value of a section at a birth arrow. -/
def BirthSection.eval {f : ∀ i, c ⟶ d i} (s : BirthSection B f) (i : I) : B.obj (d i) :=
  s.1.value (f i) (by rw [s.2]; exact birth_mem f i)

theorem BirthSection.eval_compatible {f : ∀ i, c ⟶ d i} (s : BirthSection B f) :
    BirthsCompatible f s.eval := by
  unfold BirthsCompatible BirthsAgree
  intro i j e k₁ k₂ same
  unfold BirthSection.eval
  rw [s.1.naturality, s.1.naturality]
  exact value_congr same _ _

/-- D1: compatible birth tuples are exactly the partial values on the birth cosieve. No birth
arrow needs to be an epimorphism. -/
noncomputable def birthEquiv (f : ∀ i, c ⟶ d i) :
    { v : ∀ i, B.obj (d i) // BirthsCompatible f v } ≃ BirthSection B f where
  toFun v := ⟨glue f v.1 v.2, rfl⟩
  invFun s := ⟨s.eval, s.eval_compatible⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    change (glue f v.1 v.2).value (f i) _ = v.1 i
    have value := glue_value f v.1 v.2 i (𝟙 _) (by rw [Category.comp_id]; exact birth_mem f i)
    rw [Functor.map_id_apply] at value
    rw [← value]
    exact value_congr (Category.comp_id _).symm _ _
  right_inv s := by
    apply Subtype.ext
    apply PartialValue.ext
    · exact s.2.symm
    · intro e g hp hq
      obtain ⟨i, k, rfl⟩ := hp
      rw [glue_value]
      unfold BirthSection.eval
      rw [s.1.naturality]

theorem birthEquiv_eval (f : ∀ i, c ⟶ d i) (v : { v : ∀ i, B.obj (d i) // BirthsCompatible f v })
    (i : I) : (birthEquiv f v).eval i = v.1 i :=
  congrArg (fun w : { v : ∀ i, B.obj (d i) // BirthsCompatible f v } => w.1 i)
    ((birthEquiv f).left_inv v)

/-- The profile of the glued section is the union of the delayed singletons. -/
theorem birthEquiv_toProfile [Fintype I] (f : ∀ i, c ⟶ d i) [∀ i, Epi (f i)]
    (v : { v : ∀ i, B.obj (d i) // BirthsCompatible f v }) :
    ((birthEquiv f v).1.toProfile).1 = unionDelayed f v.1 := by
  apply Behavior.ext_mem
  intro e g b
  rw [PartialValue.mem_toProfile, mem_unionDelayed]
  constructor
  · rintro ⟨⟨i, k, rfl⟩, same⟩
    refine ⟨i, k, rfl, ?_⟩
    rw [← same]
    exact (glue_value f v.1 v.2 i k _).symm
  · rintro ⟨i, k, rfl, rfl⟩
    exact ⟨⟨i, k, rfl⟩, glue_value f v.1 v.2 i k _⟩

/-- D3: a predicate on assignments descends to a predicate on sections exactly when it is
saturated for the observation. -/
theorem spec_factors_iff {f : ∀ i, c ⟶ d i} {α : Sort*} (q : α → BirthSection B f)
    (Φ : α → Prop) : (∃ Ψ : BirthSection B f → Prop, Φ = Ψ ∘ q) ↔ Function.FactorsThrough Φ q :=
  (Function.factorsThrough_iff Φ).symm

/-- The descended predicate is unique on the image of the observation. -/
theorem spec_factor_unique {f : ∀ i, c ⟶ d i} {α : Sort*} (q : α → BirthSection B f)
    {Ψ Ψ' : BirthSection B f → Prop} (same : Ψ ∘ q = Ψ' ∘ q) (s : BirthSection B f)
    (image : s ∈ Set.range q) : Ψ s = Ψ' s := by
  obtain ⟨a, rfl⟩ := image
  exact congrFun same a

end Minerva.Experiments.FutureEvidence.ProfileBirthSections

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthsCompatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthsCompatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthCosieve' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthCosieve

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.birth_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.birth_mem

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.unionDelayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.unionDelayed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.mem_unionDelayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.mem_unionDelayed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.unionDelayed_sub_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.unionDelayed_sub_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.value_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.value_congr

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.glue

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.glue_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.glue_value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthSection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthSection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthSection.eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthSection.eval

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthSection.eval_compatible' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.BirthSection.eval_compatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthEquiv_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthEquiv_eval

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthEquiv_toProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.birthEquiv_toProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.spec_factors_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.spec_factors_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileBirthSections.spec_factor_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileBirthSections.spec_factor_unique
