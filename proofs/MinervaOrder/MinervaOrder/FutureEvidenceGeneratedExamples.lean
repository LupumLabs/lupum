import MinervaOrder.FutureEvidenceGeneratedBound
import MinervaOrder.RestrictedEvidenceExamples

/-! Generation can add nonbottom evidence at a world with no seed. -/

namespace MinervaOrder.FutureEvidence.GeneratedExamples

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {d : C}

def lateSeed (W : LateWorld d) (S : Type u) [SemilatticeSup S] [OrderBot S] :
    Subfunctor (W.aggregate S).A where
  obj c := fun _ => Nonempty (d ⟶ c)
  map := by
    intro c e f x member
    obtain ⟨g⟩ := member
    exact ⟨g ≫ f⟩

theorem generated_late (W : LateWorld d) (S : Type u) [SemilatticeSup S] [OrderBot S]
    (c : C) (x : S) :
    (Algebra.Sub.generated (W.aggregate S) (lateSeed W S).obj).mem c x := by
  rw [← W.aggregate_late S c x]
  apply (Algebra.Sub.generated _ _).action_mem
  intro e f y member
  obtain ⟨g, _⟩ := (W.mem_late (LateWorld.constantDiagram C S) c x f y).mp member
  exact Algebra.Sub.subset_generated _ _ ⟨g⟩

open RestrictedEvidence.Examples (World)

noncomputable def exampleAlgebra : Algebra World :=
  (LateWorld.ofOrderTop World).aggregate Bool

def exampleSeed : Subfunctor exampleAlgebra.A :=
  lateSeed (LateWorld.ofOrderTop World) Bool

theorem seed_empty_now (x : exampleAlgebra.A.obj 0) : x ∉ exampleSeed.obj 0 := by
  rintro ⟨f⟩
  have impossible := leOfHom f
  exact (by decide : ¬ ((⊤ : World) ≤ 0)) impossible

theorem generated_nonbottom_now :
    (Algebra.Sub.generated exampleAlgebra exampleSeed.obj).mem 0 true ∧
      (true : Bool) ≠ Algebra.bottom exampleAlgebra 0 := by
  refine ⟨generated_late (LateWorld.ofOrderTop World) Bool 0 true, ?_⟩
  exact fun same => Bool.noConfusion
    (same.trans ((LateWorld.ofOrderTop World).aggregate_bottom Bool 0))

theorem generating_profile_empty_now :
    ((LateWorld.ofOrderTop World).late exampleAlgebra.A 0 true).app (𝟙 0) = ∅ := by
  apply LateWorld.late_current_empty
  exact ⟨fun f => (by decide : ¬ ((⊤ : World) ≤ 0)) (leOfHom f)⟩

end MinervaOrder.FutureEvidence.GeneratedExamples

/-- info: 'MinervaOrder.FutureEvidence.GeneratedExamples.lateSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.GeneratedExamples.lateSeed

/-- info: 'MinervaOrder.FutureEvidence.GeneratedExamples.generated_late' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.GeneratedExamples.generated_late

/-- info: 'MinervaOrder.FutureEvidence.GeneratedExamples.exampleAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.GeneratedExamples.exampleAlgebra

/-- info: 'MinervaOrder.FutureEvidence.GeneratedExamples.exampleSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.GeneratedExamples.exampleSeed

/-- info: 'MinervaOrder.FutureEvidence.GeneratedExamples.seed_empty_now' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.GeneratedExamples.seed_empty_now

/-- info: 'MinervaOrder.FutureEvidence.GeneratedExamples.generated_nonbottom_now' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.GeneratedExamples.generated_nonbottom_now

/-- info: 'MinervaOrder.FutureEvidence.GeneratedExamples.generating_profile_empty_now' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.GeneratedExamples.generating_profile_empty_now
