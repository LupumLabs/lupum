import Minerva.Experiments.FutureEvidence.ProfileBirthSections
import MinervaOrder.FutureEvidenceHistoryLift

/-!
# Cosieve reflection for compatible seeds (Q94 H2)

`J : T ⥤ C` is a quotient of histories, `b i : r ⟶ p i` a finite birth family in `T` with seeds
`v i` at `J (p i)`. `Compare J b v` is the landed comparison: the image profile read along `J` is
the history profile. `Reflect J b` says that the preimage under `J` of the image birth cosieve is
in the history birth cosieve.

Results.
* `compare_iff_reflect`: under `BirthsCompatible` on the quotient, `Compare ↔ Reflect`.
* `reflect_of_compare`: `Compare → Reflect` for every seed family, with no compatibility.
* `supportC_eq_iff_reflect`: the same equivalence for set supports, with no epimorphism.
* `reflect_of_lift`, `compare_of_lift`: `FactorizationLift` at every birth gives both.

Pins.
* `collapsed_reflect`, `collapsed_not_lift`: the collapsed chain has `Reflect`, not FL.
* `collapsed_incompatible`: `Reflect` and not `Compare`; quotient compatibility cannot be
  dropped from the sufficiency direction.
* `merged_history_compatible`: control (M) has `Reflect` and history compatibility, not
  `Compare`; history compatibility does not replace quotient compatibility.
* `c2_not_reflect`: the conflicting-birth diamond fails `Reflect`.
* `c2_empty_seeds`: with no seeds, `Compare` for every family does not give `Reflect`.
* `compatibility_not_necessary`: `Compare` holds for an incompatible family under FL.
-/

namespace Minerva.Experiments.FutureEvidence.ProfileCosieveReflection

open CategoryTheory
open MinervaOrder.FutureEvidence MinervaOrder.FutureEvidence.WorldLift
open ProfileBirthSections

universe u w

section General

variable {T C : Type u} [Category.{u} T] [Category.{u} C] (J : T ⥤ C)
  {B : C ⥤ Type u} {I : Type w} {r : T} {p : I → T}

/-- The preimage under `J` of the image birth cosieve is in the history birth cosieve. -/
def Reflect (b : ∀ i, r ⟶ p i) : Prop :=
  ∀ (z : T) (f : r ⟶ z), (birthCosieve fun i => J.map (b i)).arrows (J.map f) →
    (birthCosieve b).arrows f

/-- The landed comparison: the image profile read along `J` is the history profile. -/
def Compare [Fintype I] (b : ∀ i, r ⟶ p i) [∀ i, Epi (b i)] [∀ i, Epi (J.map (b i))]
    (v : ∀ i, B.obj (J.obj (p i))) : Prop :=
  (unionDelayed (B := B) (fun i => J.map (b i)) v).precompose J = unionDelayed (B := J ⋙ B) b v

/-- The history support at `f`, as a set. No epimorphism. -/
def supportT (b : ∀ i, r ⟶ p i) (v : ∀ i, B.obj (J.obj (p i))) {z : T} (f : r ⟶ z) :
    Set (B.obj (J.obj z)) :=
  {x | ∃ j, ∃ l : p j ⟶ z, b j ≫ l = f ∧ B.map (J.map l) (v j) = x}

/-- The image support at `J f`, as a set. No epimorphism. -/
def supportC (b : ∀ i, r ⟶ p i) (v : ∀ i, B.obj (J.obj (p i))) {z : T} (f : r ⟶ z) :
    Set (B.obj (J.obj z)) :=
  {x | ∃ i, ∃ u : J.obj (p i) ⟶ J.obj z, J.map (b i) ≫ u = J.map f ∧ B.map u (v i) = x}

variable {J}

/-- The history support is always in the image support. -/
theorem supportT_subset (b : ∀ i, r ⟶ p i) (v : ∀ i, B.obj (J.obj (p i))) {z : T}
    (f : r ⟶ z) : supportT J b v f ⊆ supportC J b v f := by
  rintro x ⟨j, l, fac, rfl⟩
  exact ⟨j, J.map l, by rw [← J.map_comp, fac], rfl⟩

/-- Equal supports give `Reflect`, for every seed family. -/
theorem reflect_of_supports (b : ∀ i, r ⟶ p i) (v : ∀ i, B.obj (J.obj (p i)))
    (same : ∀ (z : T) (f : r ⟶ z), supportC J b v f = supportT J b v f) : Reflect J b := by
  rintro z f ⟨i, u, fac⟩
  have member : B.map u (v i) ∈ supportT J b v f := same z f ▸ ⟨i, u, fac, rfl⟩
  obtain ⟨j, l, fl, -⟩ := member
  exact ⟨j, l, fl⟩

/-- Under quotient compatibility, set supports are equal exactly under `Reflect`. -/
theorem supportC_eq_iff_reflect (b : ∀ i, r ⟶ p i) (v : ∀ i, B.obj (J.obj (p i)))
    (compatible : BirthsCompatible (B := B) (fun i => J.map (b i)) v) :
    (∀ (z : T) (f : r ⟶ z), supportC J b v f = supportT J b v f) ↔ Reflect J b := by
  refine ⟨reflect_of_supports b v, fun reflect z f => ?_⟩
  refine Set.Subset.antisymm ?_ (supportT_subset b v f)
  rintro x ⟨i, u, fac, rfl⟩
  obtain ⟨j, l, fl⟩ := reflect z f ⟨i, u, fac⟩
  exact ⟨j, l, fl, (compatible i j _ u (J.map l) (by rw [fac, ← fl, J.map_comp])).symm⟩

variable [Fintype I] (b : ∀ i, r ⟶ p i) [∀ i, Epi (b i)] [∀ i, Epi (J.map (b i))]

/-- `Compare` is equality of the set supports at every history arrow. -/
theorem compare_iff_supports (v : ∀ i, B.obj (J.obj (p i))) :
    Compare J b v ↔ ∀ (z : T) (f : r ⟶ z), supportC J b v f = supportT J b v f := by
  have memC : ∀ (z : T) (f : r ⟶ z) x, x ∈ ((unionDelayed (B := B) (fun i => J.map (b i))
      v).precompose J).app f ↔ x ∈ supportC J b v f :=
    fun _ f x => mem_unionDelayed (B := B) _ v (J.map f) x
  have memT : ∀ (z : T) (f : r ⟶ z) x, x ∈ (unionDelayed (B := J ⋙ B) b v).app f ↔
      x ∈ supportT J b v f :=
    fun _ f x => mem_unionDelayed (B := J ⋙ B) b v f x
  constructor
  · intro same z f
    ext x
    have member := memC z f x
    unfold Compare at same
    rw [same] at member
    exact member.symm.trans (memT z f x)
  · intro same
    apply Behavior.ext_mem
    intro z f x
    rw [memC, memT, same]

/-- `Compare` gives `Reflect` for every seed family. -/
theorem reflect_of_compare (v : ∀ i, B.obj (J.obj (p i))) (same : Compare J b v) :
    Reflect J b :=
  reflect_of_supports b v ((compare_iff_supports b v).mp same)

/-- H2: under quotient compatibility, `Compare` holds exactly under `Reflect`. -/
theorem compare_iff_reflect (v : ∀ i, B.obj (J.obj (p i)))
    (compatible : BirthsCompatible (B := B) (fun i => J.map (b i)) v) :
    Compare J b v ↔ Reflect J b :=
  (compare_iff_supports b v).trans (supportC_eq_iff_reflect b v compatible)

omit [Fintype I] [∀ i, Epi (b i)] [∀ i, Epi (J.map (b i))] in
/-- `FactorizationLift` at every birth gives `Reflect`. No epimorphism. -/
theorem reflect_of_lift (lift : ∀ i, FactorizationLift J (b i)) : Reflect J b := by
  rintro z f ⟨i, u, fac⟩
  obtain ⟨l, fl, -⟩ := lift i z f u fac
  exact ⟨i, l, fl⟩

/-- `FactorizationLift` at every birth gives `Compare` for every seed family. -/
theorem compare_of_lift (lift : ∀ i, FactorizationLift J (b i)) (v : ∀ i, B.obj (J.obj (p i))) :
    Compare J b v := by
  refine (compare_iff_supports b v).mpr fun z f => ?_
  refine Set.Subset.antisymm ?_ (supportT_subset b v f)
  rintro x ⟨i, u, fac, rfl⟩
  obtain ⟨l, fl, rfl⟩ := lift i z f u fac
  exact ⟨i, l, fl, rfl⟩

end General

/-! ## The collapsed chain `r → p → q` onto `r → P` -/

/-- The collapse `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 1`. -/
def collapse : Fin 3 → Fin 2 := fun i => ⟨min i.val 1, by omega⟩

theorem collapse_monotone : Monotone collapse := fun _ _ le =>
  Fin.mk_le_mk.mpr (min_le_min_right 1 (Fin.le_def.mp le))

/-- The quotient functor. -/
abbrev quotient : Fin 3 ⥤ Fin 2 := collapse_monotone.functor

instance epiFin3 {x y : Fin 3} (f : x ⟶ y) : Epi f := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

instance epiFin2 {x y : Fin 2} (f : x ⟶ y) : Epi f := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- The birth targets `p` and `q`. -/
def target (i : Fin 2) : Fin 3 := ⟨i.val + 1, by omega⟩

/-- The births from `r`. -/
def birthAt (i : Fin 2) : (⟨0, by decide⟩ : Fin 3) ⟶ target i :=
  homOfLE (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- The constant Boolean diagram. -/
abbrev bits : Fin 2 ⥤ Type := (Functor.const _).obj Bool

/-- The collapsed chain has `Reflect`: the birth at `p` covers every image member. -/
theorem collapsed_reflect : Reflect quotient birthAt := by
  have reach : ∀ (z : Fin 3) (i : Fin 2), collapse (target i) ≤ collapse z →
      target ⟨0, by decide⟩ ≤ z := by
    decide
  rintro z f ⟨i, u, -⟩
  exact ⟨⟨0, by decide⟩, homOfLE (reach z i (leOfHom u)), Subsingleton.elim _ _⟩

/-- FL fails at the birth at `q`: the image factorization at `p` has no lift `q → p`. -/
theorem collapsed_not_lift : ¬ FactorizationLift quotient (birthAt ⟨1, by decide⟩) := by
  intro lift
  obtain ⟨l, -, -⟩ := lift ⟨1, by decide⟩ (homOfLE (by decide)) (homOfLE (by decide))
    (Subsingleton.elim _ _)
  exact absurd (leOfHom l) (by decide)

/-- The seed `false` at `p` and `true` at `q`. -/
def seedsApart (i : Fin 2) : Bool := decide (i = ⟨1, by decide⟩)

/-- `Reflect` holds and `Compare` fails: quotient compatibility cannot be dropped from the
sufficiency direction. -/
theorem collapsed_incompatible :
    Reflect quotient birthAt ∧ ¬ Compare (B := bits) quotient birthAt seedsApart := by
  refine ⟨collapsed_reflect, fun same => ?_⟩
  have equal := (compare_iff_supports (J := quotient) (B := bits) birthAt seedsApart).mp same ⟨1, by decide⟩
    (homOfLE (by decide))
  have member : true ∈ supportC (B := bits) quotient birthAt seedsApart
      (homOfLE (by decide) : (⟨0, by decide⟩ : Fin 3) ⟶ ⟨1, by decide⟩) :=
    ⟨⟨1, by decide⟩, homOfLE (by decide), Subsingleton.elim _ _, rfl⟩
  rw [equal] at member
  obtain ⟨j, l, -, value⟩ := member
  have early : ∀ j : Fin 2, target j ≤ ⟨1, by decide⟩ → seedsApart j = true → False := by
    decide
  exact early j (leOfHom l) value

/-- Identity births with seeds `false` and `true`. -/
def idBirth (_ : Fin 2) : (⟨0, by decide⟩ : Fin 3) ⟶ ⟨0, by decide⟩ := 𝟙 _

/-- Under FL, `Compare` holds for a family that is not compatible on the quotient. -/
theorem compatibility_not_necessary :
    Compare (B := bits) quotient idBirth seedsApart ∧
      ¬ BirthsCompatible (B := bits) (fun i => quotient.map (idBirth i)) seedsApart := by
  refine ⟨compare_of_lift (J := quotient) (B := bits) idBirth (fun _ => factorizationLift_id quotient _) seedsApart,
    fun compatible => ?_⟩
  have equal : seedsApart ⟨0, by decide⟩ = seedsApart ⟨1, by decide⟩ :=
    compatible ⟨0, by decide⟩ ⟨1, by decide⟩ _ (𝟙 _) (𝟙 _) rfl
  exact absurd equal (by decide)

/-! ## The conflicting-birth diamond (D) and control (M) -/

/-- The right branch `{2}`. -/
def c2Right : C2History := ⟨{2}, by decide⟩

instance epiC2 {x y : C2History} (f : x ⟶ y) : Epi f := ⟨fun _ _ _ => Subsingleton.elim _ _⟩

instance epiWorld {x y : Finset (Fin 2)} (f : x ⟶ y) : Epi f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _⟩

/-- (D) fails `Reflect`: the right merge is in the image cosieve only. -/
theorem c2_not_reflect : ¬ Reflect c2Projection fun _ : Fin 1 => c2Birth := by
  intro reflect
  obtain ⟨j, l, -⟩ := reflect c2RightTop (homOfLE (show c2Root.1 ⊆ c2RightTop.1 by decide))
    ⟨0, homOfLE (show c2Left.1.image c2Edge ⊆ c2RightTop.1.image c2Edge by decide),
      Subsingleton.elim _ _⟩
  have below : c2Left ≤ c2RightTop := leOfHom l
  exact absurd (below : c2Left.1 ⊆ c2RightTop.1) (by decide)

/-- With no seeds, `Compare` for every seed family does not give `Reflect` on (D). -/
theorem c2_empty_seeds :
    (∀ v : ∀ _ : Fin 1, Empty,
      Compare (B := (Functor.const _).obj Empty) c2Projection (fun _ => c2Birth) v) ∧
      ¬ Reflect c2Projection fun _ : Fin 1 => c2Birth :=
  ⟨fun v => (v 0).elim, c2_not_reflect⟩

/-- The two birth targets of (M): `{0}` and `{2}`. -/
def mergedTarget : Fin 2 → C2History := ![c2Left, c2Right]

/-- The births of (M). -/
def mergedBirth (i : Fin 2) : c2Root ⟶ mergedTarget i := homOfLE (Finset.empty_subset _)

/-- The constant Boolean diagram on worlds. -/
abbrev worldBits : Finset (Fin 2) ⥤ Type := (Functor.const _).obj Bool

/-- (M): `Reflect` and history compatibility hold, `Compare` fails for seeds `false`, `true`. -/
theorem merged_history_compatible :
    Reflect c2Projection mergedBirth ∧
      BirthsCompatible (B := c2Projection ⋙ worldBits) mergedBirth seedsApart ∧
      ¬ Compare (B := worldBits) c2Projection mergedBirth seedsApart := by
  have cover : ∀ (z : C2History) (i : Fin 2),
      (mergedTarget i).1.image c2Edge ⊆ z.1.image c2Edge →
        (mergedTarget 0).1 ⊆ z.1 ∨ (mergedTarget 1).1 ⊆ z.1 := by
    decide
  have apart : ∀ (i j : Fin 2) (e : C2History), (mergedTarget i).1 ⊆ e.1 →
      (mergedTarget j).1 ⊆ e.1 → seedsApart i = seedsApart j := by
    decide
  refine ⟨?_, fun i j e k₁ k₂ _ => apart i j e (leOfHom k₁) (leOfHom k₂), fun same => ?_⟩
  · rintro z f ⟨i, u, -⟩
    rcases cover z i (leOfHom u) with left | right
    · exact ⟨0, homOfLE left, Subsingleton.elim _ _⟩
    · exact ⟨1, homOfLE right, Subsingleton.elim _ _⟩
  have equal := (compare_iff_supports (J := c2Projection) (B := worldBits) mergedBirth seedsApart).mp same c2RightTop
    (homOfLE (Finset.empty_subset _))
  have member : false ∈ supportC (B := worldBits) c2Projection mergedBirth seedsApart
      (homOfLE (Finset.empty_subset _) : c2Root ⟶ c2RightTop) :=
    ⟨0, homOfLE (show c2Left.1.image c2Edge ⊆ c2RightTop.1.image c2Edge by decide),
      Subsingleton.elim _ _, rfl⟩
  rw [equal] at member
  obtain ⟨j, l, -, value⟩ := member
  have late : ∀ j : Fin 2, (mergedTarget j).1 ⊆ c2RightTop.1 → seedsApart j = false → False := by
    decide
  exact late j (leOfHom l) value

end Minerva.Experiments.FutureEvidence.ProfileCosieveReflection

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.Reflect' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.Reflect

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.Compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.Compare

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportT

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportC

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportT_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportT_subset

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.reflect_of_supports' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.reflect_of_supports

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportC_eq_iff_reflect' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.supportC_eq_iff_reflect

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compare_iff_supports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compare_iff_supports

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.reflect_of_compare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.reflect_of_compare

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compare_iff_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compare_iff_reflect

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.reflect_of_lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.reflect_of_lift

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compare_of_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compare_of_lift

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapse

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapse_monotone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapse_monotone

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.quotient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.quotient

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiFin3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiFin3

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiFin2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiFin2

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.target' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.target

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.birthAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.birthAt

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.bits

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapsed_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapsed_reflect

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapsed_not_lift' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapsed_not_lift

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.seedsApart' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.seedsApart

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapsed_incompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.collapsed_incompatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.idBirth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.idBirth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compatibility_not_necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.compatibility_not_necessary

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.c2Right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.c2Right

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiC2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiC2

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiWorld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.epiWorld

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.c2_not_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.c2_not_reflect

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.c2_empty_seeds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.c2_empty_seeds

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.mergedTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.mergedTarget

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.mergedBirth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.mergedBirth

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.worldBits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.worldBits

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.merged_history_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileCosieveReflection.merged_history_compatible
