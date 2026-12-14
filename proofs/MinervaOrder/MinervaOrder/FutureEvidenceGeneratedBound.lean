import MinervaOrder.FutureEvidenceGeneratedSubalgebra
import MinervaOrder.FutureEvidenceCardinality
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Bounded generation in full algebras

Generation takes place inside an existing algebra. Stages are subdiagrams and
the action is inherited only after closure under complete profiles is proved.
The bound depends on the seed and the world category, not the ambient carrier.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory Cardinal OrdinalApprox

universe u

variable {C : Type u} [Category.{u} C]

namespace Algebra.Sub

variable (X : Algebra C)

private def total (S : Subfunctor X.A) : Set (Σ c, X.A.obj c) :=
  {x | x.2 ∈ S.obj x.1}

private def totalEquiv (S : Subfunctor X.A) : (Σ c, S.toFunctor.obj c) ≃ total X S where
  toFun x := ⟨⟨x.1, x.2.val⟩, x.2.property⟩
  invFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩

private theorem subdiagram_lift (S : Subfunctor X.A) {c : C} (R : Behavior X.A c)
    (supported : ∀ d (f : c ⟶ d), ∀ x ∈ R.app f, x ∈ S.obj d) :
    (R.preimage S.ι (fun _ => Subtype.val_injective)).map S.ι = R := by
  classical
  apply Behavior.ext
  intro d f
  apply Finset.Subset.antisymm (R.map_preimage_subset _ _ f)
  intro x member
  exact (Behavior.mem_map _ _ _ _).mpr
    ⟨⟨x, supported d f x member⟩, (Behavior.mem_preimage _ _ _ _ _).mpr member, rfl⟩

private def step : Subfunctor X.A →o Subfunctor X.A where
  toFun S := {
    obj c := {x | ∃ R : Behavior X.A c,
      (∀ d (f : c ⟶ d), ∀ y ∈ R.app f, y ∈ S.obj d) ∧ X.a.app c R = x}
    map := by
      intro c d f x hx
      obtain ⟨R, supported, rfl⟩ := hx
      refine ⟨R.restrict f, fun e g y member => supported e (f ≫ g) y member, ?_⟩
      exact X.a.naturality_apply f R }
  monotone' := by
    intro S T below c x hx
    obtain ⟨R, supported, rfl⟩ := hx
    exact ⟨R, fun d f y member => below d (supported d f y member), rfl⟩

private theorem step_cardinal (S : Subfunctor X.A) (β ν : Cardinal.{u})
    (infinite : ℵ₀ ≤ ν) (worlds : #C ≤ ν)
    (arrows : ∀ c : C, #(Σ d, c ⟶ d) ≤ β) (values : #(total X S) ≤ ν)
    (closed : ν ^ β ≤ ν) : #(total X (step X S)) ≤ ν := by
  let resolve : (Σ c, Behavior S.toFunctor c) → total X (step X S) :=
    fun ⟨c, R⟩ => ⟨⟨c, X.a.app c (R.map S.ι)⟩, R.map S.ι, by
      intro d f y member
      obtain ⟨x, _, rfl⟩ := (Behavior.mem_map _ _ _ _).mp member
      exact x.property, rfl⟩
  have onto : Function.Surjective resolve := by
    rintro ⟨⟨c, x⟩, hx⟩
    obtain ⟨R, supported, value⟩ := hx
    refine ⟨⟨c, R.preimage S.ι (fun _ => Subtype.val_injective)⟩, ?_⟩
    apply Subtype.ext
    change Sigma.mk c (X.a.app c _) = Sigma.mk c x
    rw [subdiagram_lift X S R supported, value]
  apply (Cardinal.mk_le_of_surjective onto).trans
  apply cardinal_profiles_le S.toFunctor β ν infinite worlds arrows _ closed
  exact (Cardinal.mk_congr (totalEquiv X S)).le.trans values

private def stage (seed : Subfunctor X.A) (a : Ordinal.{u}) : Subfunctor X.A :=
  lfpApprox (step X) seed a

private theorem stage_cardinal (seed : Subfunctor X.A) (β ν : Cardinal.{u})
    (infinite : ℵ₀ ≤ ν) (worlds : #C ≤ ν)
    (arrows : ∀ c : C, #(Σ d, c ⟶ d) ≤ β) (values : #(total X seed) ≤ ν)
    (closed : ν ^ β ≤ ν) (a : Ordinal.{u}) (small : a.card ≤ ν) :
    #(total X (stage X seed a)) ≤ ν := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have sets : total X (stage X seed a) =
        total X seed ∪ ⋃ b < a, total X (step X (stage X seed b)) := by
      conv_lhs => unfold stage; rw [lfpApprox]
      ext x
      simp only [total, stage, Set.mem_setOf_eq, Subfunctor.max_obj,
        Set.mem_union, Subfunctor.iSup_obj, Set.mem_iUnion]
    rw [sets]
    apply (Cardinal.mk_union_le _ _).trans
    apply (add_le_add values ?_).trans (Cardinal.add_eq_self infinite).le
    apply Cardinal.mk_biUnion_le_of_le small infinite
    intro b hb
    exact step_cardinal X _ β ν infinite worlds arrows
      (ih b hb ((Ordinal.card_le_card hb.le).trans small)) closed

private theorem stage_closed (seed : Subfunctor X.A) (β κ : Cardinal.{u})
    (infinite : ℵ₀ ≤ β) (regular : κ.IsRegular) (below : β < κ)
    (arrows : ∀ c : C, #(Σ d, c ⟶ d) ≤ β) :
    step X (stage X seed κ.ord) ≤ stage X seed κ.ord := by
  classical
  intro c x hx
  obtain ⟨R, supported, rfl⟩ := hx
  have at_limit : stage X seed κ.ord = ⨆ a : Set.Iio κ.ord, stage X seed a :=
    lfpApprox_of_isSuccLimit (step X) (Cardinal.isSuccLimit_ord regular.aleph0_le)
  have ranks (i : R.Occurrence) : ∃ a : Ordinal.{u}, a < κ.ord ∧
      i.2.val ∈ (stage X seed a).obj i.1.1 := by
    have member := supported i.1.1 i.1.2 i.2.val i.2.property
    rw [at_limit, Subfunctor.iSup_obj, Set.mem_iUnion] at member
    obtain ⟨a, ha⟩ := member
    exact ⟨a, a.property, ha⟩
  let rank : R.Occurrence → Ordinal.{u} := fun i => (ranks i).choose
  let a : Ordinal.{u} := ⨆ i, rank i
  have bound : a < κ.ord := by
    apply Ordinal.iSup_lt_of_lt_cof
    · rw [regular.cof_ord]
      exact (R.cardinal_occurrence_le β infinite (arrows c)).trans_lt below
    · exact fun i => (ranks i).choose_spec.1
  have earlier : ∀ d (f : c ⟶ d), ∀ y ∈ R.app f, y ∈ (stage X seed a).obj d := by
    intro d f y member
    let i : R.Occurrence := ⟨⟨d, f⟩, ⟨y, member⟩⟩
    exact lfpApprox_mono_right (step X) (Ordinal.le_iSup rank i) d (ranks i).choose_spec.2
  exact apply_lfpApprox_le_lfpApprox_of_lt (step X) bound c ⟨R, earlier, rfl⟩

private def stageAlgebra (seed : Subfunctor X.A) (β κ : Cardinal.{u})
    (infinite : ℵ₀ ≤ β) (regular : κ.IsRegular) (below : β < κ)
    (arrows : ∀ c : C, #(Σ d, c ⟶ d) ≤ β) : Sub X where
  mem := (stage X seed κ.ord).obj
  map_mem := by
    intro c d f x member
    exact (stage X seed κ.ord).map f member
  action_mem R members := stage_closed X seed β κ infinite regular below arrows _ ⟨R, members, rfl⟩

private theorem stage_le_generated (seed : Subfunctor X.A) (a : Ordinal.{u}) :
    ∀ c x, x ∈ (stage X seed a).obj c → (generated X seed.obj).mem c x := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro c x member
    change x ∈ (lfpApprox (step X) seed a).obj c at member
    rw [lfpApprox, Subfunctor.max_obj] at member
    rcases member with from_seed | from_step
    · exact subset_generated X seed.obj from_seed
    · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at from_step
      obtain ⟨b, hb, R, members, rfl⟩ := from_step
      exact (generated X seed.obj).action_mem R fun d f y hy => ih b hb d y (members d f y hy)

/-- The size budget is independent of the full algebra containing the seed. -/
theorem generated_cardinal_le (seed : Subfunctor X.A) (β : Cardinal.{u})
    (infinite : ℵ₀ ≤ β) (worlds : #C ≤ β)
    (arrows : ∀ c : C, #(Σ d, c ⟶ d) ≤ β)
    (values : #(Σ c, seed.toFunctor.obj c) ≤ β) :
    #(Σ c, (generated X seed.obj).carrier.obj c) ≤ 2 ^ β := by
  let κ := Order.succ β
  have regular : κ.IsRegular := Cardinal.isRegular_succ infinite
  have below : β < κ := Order.lt_succ β
  have small : κ ≤ 2 ^ β := Order.succ_le_of_lt (Cardinal.cantor β)
  have seed_in : ∀ c x, x ∈ seed.obj c → (stageAlgebra X seed β κ infinite regular below arrows).mem c x :=
    fun c _ hx => le_lfpApprox (step X) c hx
  have same : ∀ c x, (generated X seed.obj).mem c x ↔ x ∈ (stage X seed κ.ord).obj c := by
    intro c x
    exact ⟨generated_le X seed.obj _ seed_in c x, stage_le_generated X seed κ.ord c x⟩
  let eqv : (Σ c, (generated X seed.obj).carrier.obj c) ≃ total X (stage X seed κ.ord) := {
    toFun := fun ⟨c, x⟩ => ⟨⟨c, x.val⟩, (same c x.val).mp x.property⟩
    invFun := fun ⟨⟨c, x⟩, hx⟩ => ⟨c, ⟨x, (same c x).mpr hx⟩⟩ }
  apply (Cardinal.mk_congr eqv).le.trans
  have grows : β ≤ 2 ^ β := (Cardinal.cantor β).le
  apply stage_cardinal X seed β (2 ^ β) (infinite.trans grows) (worlds.trans grows) arrows
    ?_ ?_ κ.ord (by simpa using small)
  · exact (Cardinal.mk_congr (totalEquiv X seed)).symm.le.trans (values.trans grows)
  · rw [← Cardinal.power_mul, Cardinal.mul_eq_self infinite]

/-- A single small budget works for every full map out of this algebra. -/
noncomputable def generationBudget : Cardinal.{u} :=
  max ℵ₀ (max #(Σ c : C, Σ d : C, c ⟶ d) #(Σ c, X.A.obj c))

private def imageSeed {Y : Algebra C} (f : X ⟶ Y) : Subfunctor Y.A where
  obj c := Set.range (f.f.app c)
  map := by
    intro c d g y member
    obtain ⟨x, rfl⟩ := member
    exact ⟨X.A.map g x, f.f.naturality_apply g x⟩

variable {X}

theorem generatedImage_cardinal_le {Y : Algebra C} (f : X ⟶ Y) (β : Cardinal.{u})
    (infinite : ℵ₀ ≤ β) (worlds : #C ≤ β)
    (arrows : ∀ c : C, #(Σ d, c ⟶ d) ≤ β)
    (values : #(Σ c, X.A.obj c) ≤ β) :
    #(Σ c, (generatedImage f).carrier.obj c) ≤ 2 ^ β := by
  apply generated_cardinal_le Y (imageSeed X f) β infinite worlds arrows
  let onto : (Σ c, X.A.obj c) → (Σ c, (imageSeed X f).toFunctor.obj c) :=
    fun ⟨c, x⟩ => ⟨c, ⟨f.f.app c x, ⟨x, rfl⟩⟩⟩
  have surjective : Function.Surjective onto := by
    rintro ⟨c, y, x, rfl⟩
    exact ⟨⟨c, x⟩, rfl⟩
  exact (Cardinal.mk_le_of_surjective surjective).trans values

theorem generatedImage_cardinal_le_budget {Y : Algebra C} (f : X ⟶ Y) :
    #(Σ c, (generatedImage f).carrier.obj c) ≤ 2 ^ generationBudget X := by
  have arrows : #(Σ c : C, Σ d : C, c ⟶ d) ≤ generationBudget X :=
    (le_max_left _ _).trans (le_max_right _ _)
  apply generatedImage_cardinal_le f (generationBudget X) (le_max_left _ _) ?_ ?_
    ((le_max_right _ _).trans (le_max_right _ _))
  · have injective : Function.Injective (fun c : C => (⟨c, c, 𝟙 c⟩ : Σ c : C, Σ d : C, c ⟶ d)) :=
      fun _ _ same => congrArg Sigma.fst same
    exact (Cardinal.mk_le_of_injective injective).trans arrows
  · intro c
    exact (Cardinal.mk_le_of_injective (sigma_mk_injective (i := c))).trans arrows

end Algebra.Sub
end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generated_cardinal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generated_cardinal_le

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generationBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generationBudget

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage_cardinal_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage_cardinal_le

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage_cardinal_le_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.generatedImage_cardinal_le_budget
