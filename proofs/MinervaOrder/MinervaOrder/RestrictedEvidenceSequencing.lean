import MinervaOrder.RestrictedEvidenceAggregation
import MinervaOrder.FunctorToTypesTelescope
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Prod

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u v w

variable {C : Type u} [Category.{v} C] {B F : C ⥤ Type w}

/-- Finite choices may grow along transport, while every existing witness survives. -/
structure Computation (B : C ⥤ Type w) where
  app : ∀ c, Finset (B.obj c)
  transport : ∀ {s t} (f : s ⟶ t) {b}, b ∈ app s → B.map f b ∈ app t

@[ext]
theorem Computation.ext {M N : Computation B} (h : ∀ c, M.app c = N.app c) : M = N := by
  cases M
  cases N
  congr
  exact funext h

def Computation.empty : Computation B where
  app _ := ∅
  transport := by
    intro s t f b h
    exact False.elim (Finset.notMem_empty _ h)

noncomputable def Computation.union (M N : Computation B) : Computation B := by
  classical
  exact ⟨fun c => M.app c ∪ N.app c, fun {_ _} f {_} h => by
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (M.transport f h)
    · exact Finset.mem_union_right _ (N.transport f h)⟩

/-- Output mapping does not change the context or grant a substitution. -/
noncomputable def Computation.map (θ : B ⟶ F) (M : Computation B) : Computation F := by
  classical
  refine ⟨fun c => (M.app c).image (θ.app c), ?_⟩
  intro s t f b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_image.mpr ⟨B.map f a, M.transport f ha, θ.naturality_apply f a⟩

def Computation.returnValue {D : C ⥤ Type w} {B : D.Elements ⥤ Type w}
    (value : ReadOnlyValue B) : Computation B where
  app c := {value.app c}
  transport := by
    intro s t f b h
    rw [Finset.mem_singleton] at h ⊢
    rw [h, value.natural f]

def Computation.reindex {D E : C ⥤ Type w} {B : E.Elements ⥤ Type w}
    (θ : D ⟶ E) (M : Computation B) : Computation (reindex θ B) where
  app c := M.app ((CategoryOfElements.map θ).obj c)
  transport := by
    intro s t f b h
    exact M.transport ((CategoryOfElements.map θ).map f) h

/-- The first witness remains available in both the continuation and the result. -/
def Computation.bindSigma (M : Computation B) {F : B.Elements ⥤ Type w}
    (N : Computation F) : Computation (totalFunctor F) where
  app c := (M.app c).sigma (fun b => N.app ⟨c, b⟩)
  transport := by
    intro s t f b h
    obtain ⟨hb, hc⟩ := Finset.mem_sigma.mp h
    exact Finset.mem_sigma.mpr ⟨M.transport f hb,
      N.transport (CategoryOfElements.homMk ⟨s, b.1⟩ ⟨t, B.map f b.1⟩ f rfl) hc⟩

theorem Computation.mem_bindSigma (M : Computation B) {F : B.Elements ⥤ Type w}
    (N : Computation F) (c : C) (b : B.obj c) (x : F.obj ⟨c, b⟩) :
    ⟨b, x⟩ ∈ (M.bindSigma N).app c ↔ b ∈ M.app c ∧ x ∈ N.app ⟨c, b⟩ :=
  Finset.mem_sigma

theorem Computation.card_bindSigma (M : Computation B) {F : B.Elements ⥤ Type w}
    (N : Computation F) (c : C) :
    ((M.bindSigma N).app c).card = ∑ b ∈ M.app c, (N.app ⟨c, b⟩).card :=
  Finset.card_sigma _ _

theorem Computation.card_bindSigma_le (M : Computation B) {F : B.Elements ⥤ Type w}
    (N : Computation F) (c : C) (m n : ℕ) (hm : (M.app c).card ≤ m)
    (hn : ∀ b ∈ M.app c, (N.app ⟨c, b⟩).card ≤ n) :
    ((M.bindSigma N).app c).card ≤ m * n := by
  rw [M.card_bindSigma]
  calc
    ∑ b ∈ M.app c, (N.app ⟨c, b⟩).card ≤ ∑ _b ∈ M.app c, n := Finset.sum_le_sum hn
    _ = (M.app c).card * n := by simp
    _ ≤ m * n := Nat.mul_le_mul_right n hm

def sigmaDisplay {D : C ⥤ Type w} (B : D.Elements ⥤ Type w)
    (F : (totalFunctor B).Elements ⥤ Type w) : D.Elements ⥤ Type w :=
  totalFunctor (flattenElements B ⋙ F)

def Tail.sigma {D : C ⥤ Type w} (B : Tail D.Elements)
    (F : Tail (totalFunctor B.diagram).Elements) : Tail D.Elements where
  diagram := sigmaDisplay B.diagram F.diagram
  finite_transport := finite_total B.finite_transport (flattenElements B.diagram ⋙ F.diagram)
    (fun f y => F.finite_transport ((flattenElements B.diagram).map f) y)

/-- The continuation uses the same extended world as certified context extension. -/
def Computation.bindExtended {D : C ⥤ Type w} {B : D.Elements ⥤ Type w}
    {F : (totalFunctor B).Elements ⥤ Type w} (M : Computation B) (N : Computation F) :
    Computation (sigmaDisplay B F) :=
  M.bindSigma {
    app x := N.app ((flattenElements B).obj x)
    transport := by
      intro s t f b h
      exact N.transport ((flattenElements B).map f) h
  }

theorem Computation.bindExtended_app {D : C ⥤ Type w} {B : D.Elements ⥤ Type w}
    {F : (totalFunctor B).Elements ⥤ Type w} (M : Computation B) (N : Computation F)
    (s : C) (d : D.obj s) :
    (M.bindExtended N).app ⟨s, d⟩ =
      (M.app ⟨s, d⟩).sigma (fun b => N.app ⟨s, ⟨d, b⟩⟩) := rfl

theorem Computation.bindExtended_reindex {D E : C ⥤ Type w}
    {B : E.Elements ⥤ Type w} {F : (totalFunctor B).Elements ⥤ Type w}
    (θ : D ⟶ E) (M : Computation B) (N : Computation F) (s : C) (d : D.obj s) :
    ((M.bindExtended N).reindex θ).app ⟨s, d⟩ =
      ((M.reindex θ).bindExtended (N.reindex (extensionMap θ B))).app ⟨s, d⟩ := rfl

/-- Both associations enumerate the same dependent triples at each endpoint. -/
theorem bindSigma_assoc {A : Type*} {B : A → Type*} {F : ∀ a, B a → Type*}
    (M : Finset A) (N : ∀ a, Finset (B a)) (P : ∀ a b, Finset (F a b)) :
    ((M.sigma N).sigma (fun x => P x.1 x.2)).map (Equiv.sigmaAssoc F).toEmbedding =
      M.sigma (fun a => (N a).sigma (P a)) := by
  ext ⟨a, b, x⟩
  simp [Equiv.sigmaAssoc, and_assoc]

theorem bindSigma_unit_left {A : Type*} (M : Finset A) :
    (({PUnit.unit} : Finset PUnit).sigma (fun _ => M)).map
        (Equiv.uniqueSigma (fun _ : PUnit => A)).toEmbedding = M := by
  ext a
  simp

theorem bindSigma_unit_right {A : Type*} (M : Finset A) :
    (M.sigma (fun _ => ({PUnit.unit} : Finset PUnit))).map
        (Equiv.sigmaPUnit A).toEmbedding = M := by
  ext a
  simp

namespace Worlds

variable {A : Type u} [DecidableEq A] {D : Finset A ⥤ Type w}

noncomputable def aggregateComputation (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (branch : ∀ a, ∀ x : D.obj {a}, Finset (B.obj ⟨{a}, x⟩)) : Computation B where
  app c := aggregate hD B branch c.1 c.2
  transport := by
    intro s t f b h
    exact aggregate_lax hD B branch f b h

end Worlds

end MinervaOrder.RestrictedEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.ext

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.mem_bindSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.mem_bindSigma

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.card_bindSigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.card_bindSigma

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.card_bindSigma_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.card_bindSigma_le

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.bindExtended_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.bindExtended_app

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.bindExtended_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.bindExtended_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.bindSigma_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.bindSigma_assoc

/-- info: 'MinervaOrder.RestrictedEvidence.bindSigma_unit_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.bindSigma_unit_left

/-- info: 'MinervaOrder.RestrictedEvidence.bindSigma_unit_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.bindSigma_unit_right
