import Minerva.Affect.Geometry.Contextual
import Minerva.Affect.Geometry.Gluing

/-!
A Boolean readout is admitted only with its world-transport naturality proof.
Its two fibres are complementary persistent phases. Their existing full cuts
split and reconstruct evidence; faithfulness of a cut additionally needs a
nonbottom value at every context element. These are semantic interfaces, not
an extraction or native execution correspondence.
-/

namespace Minerva.Affect.Geometry.PersistentObservation

open CategoryTheory MinervaOrder.FutureEvidence
open Contextual AlgebraOrder

universe u
variable {C : Type u} [Category.{u} C] {Γ Δ Ξ : C ⥤ Type u}

/-- The canonical natural-map carrier; ULift only aligns the value universe. -/
abbrev Observation (Γ : C ⥤ Type u) := Γ ⟶ (Functor.const C).obj (ULift.{u} Bool)

/-- Admit an evaluation together with its exact transport law. -/
def ofEvaluation (evaluate : ∀ c, Γ.obj c → Bool)
    (stable : ∀ {c d} (f : c ⟶ d) x, evaluate d (Γ.map f x) = evaluate c x) :
    Observation Γ where
  app c := ↾fun x => ⟨evaluate c x⟩
  naturality c d f := by
    ext x
    change ULift.up (evaluate d (Γ.map f x)) = ULift.up (evaluate c x)
    rw [stable f x]

def value (o : Observation Γ) (c : Γ.Elements) : Bool := (o.app c.1 c.2).down

theorem value_map (o : Observation Γ) {c d : Γ.Elements} (f : c ⟶ d) :
    value o d = value o c := by
  have same := congrArg ULift.down (o.naturality_apply f.val c.2)
  change (o.app d.1 (Γ.map f.val c.2)).down = (o.app c.1 c.2).down at same
  rw [f.property] at same
  exact same

/-- Both Boolean fibres persist because the readout is invariant. -/
def phase (o : Observation Γ) (b : Bool) : Phase Γ where
  holds c := value o c = b
  up f member := (value_map o f).trans member

theorem phase_opposite (o : Observation Γ) (b : Bool) (c : Γ.Elements) :
    (phase o (!b)).holds c ↔ ¬ (phase o b).holds c := by
  change value o c = !b ↔ ¬ value o c = b
  cases b <;> cases value o c <;> simp

theorem phase_cover (o : Observation Γ) :
    (phase o false).union (phase o true) = Tope.top Γ.Elements := by
  apply Tope.ext
  intro c
  change (value o c = false ∨ value o c = true) ↔ True
  cases value o c <;> simp

theorem phase_disjoint (o : Observation Γ) :
    (phase o false).inter (phase o true) = Tope.bot Γ.Elements := by
  apply Tope.ext
  intro c
  change (value o c = false ∧ value o c = true) ↔ False
  cases value o c <;> simp

def substitute (σ : Δ ⟶ Γ) (o : Observation Γ) : Observation Δ := σ ≫ o

theorem substitute_id (o : Observation Γ) : substitute (𝟙 Γ) o = o := Category.id_comp o

theorem substitute_comp (σ : Δ ⟶ Γ) (τ : Ξ ⟶ Δ) (o : Observation Γ) :
    substitute (τ ≫ σ) o = substitute τ (substitute σ o) := Category.assoc τ σ o

theorem phase_substitute (σ : Δ ⟶ Γ) (o : Observation Γ) (b : Bool) :
    phase (substitute σ o) b = reindex σ (phase o b) := Tope.ext fun _ => Iff.rfl

/-- Invariance makes each future mask uniformly full or empty. -/
theorem phase_cosieve (o : Observation Γ) (b : Bool) (c : Γ.Elements) :
    (phase o b).cosieve c =
      if value o c = b then Cosieve.top c else Cosieve.bot c := by
  apply Cosieve.ext
  intro d f
  change (value o d = b) ↔ _
  rw [value_map o f]
  split_ifs with same <;> simp [Cosieve.top, Cosieve.bot, same]

theorem cut_eq (o : Observation Γ) (b : Bool) (X : Algebra Γ.Elements)
    (c : Γ.Elements) (x : X.A.obj c) :
    ((phase o b).cutHom X).f.app c x =
      if value o c = b then x else Algebra.bottom X c := by
  change cut X ((phase o b).cosieve c) x = _
  rw [phase_cosieve]
  split_ifs <;> first | exact Cut.top X x | exact Cut.bot X x

/-- Pure substitution preserves the cut on the reindexed full algebra. -/
theorem cut_substitute (σ : Δ ⟶ Γ) (o : Observation Γ) (b : Bool)
    (X : Algebra Γ.Elements) (c : Δ.Elements)
    (x : X.A.obj ((CategoryOfElements.map σ).obj c)) :
    ((phase (substitute σ o) b).cutHom ((Algebra.reindex σ).obj X)).f.app c x =
      ((phase o b).cutHom X).f.app ((CategoryOfElements.map σ).obj c) x := by
  rw [phase_substitute]
  exact reindex_cut σ (phase o b) X c x

/-- Reconstruction specializes the existing union-cut law. -/
theorem cuts_join (o : Observation Γ) (X : Algebra Γ.Elements)
    (c : Γ.Elements) (x : X.A.obj c) :
    join X (((phase o false).cutHom X).f.app c x)
      (((phase o true).cutHom X).f.app c x) = x := by
  rw [← Tope.cutHom_union, phase_cover, Tope.cutHom_top]
  rfl

/-- Disjoint fixed parts meet the existing gluing interface automatically. -/
noncomputable def compatible (o : Observation Γ) (X : Algebra Γ.Elements)
    {c : Γ.Elements} (l : ((phase o false).determined X).carrier.obj c)
    (r : ((phase o true).determined X).carrier.obj c) :
    Compatible (phase o false) (phase o true) X c :=
  Compatible.ofDisjoint _ _ X (phase_disjoint o) l r

/-- Fixed-part types and generic gluing give an exact carrier equivalence. -/
noncomputable def partitionEquiv (o : Observation Γ) (X : Algebra Γ.Elements)
    (c : Γ.Elements) : X.A.obj c ≃
      (((phase o false).determined X).carrier.obj c ×
        ((phase o true).determined X).carrier.obj c) where
  toFun x := (⟨_, Cut.idem X _ x⟩, ⟨_, Cut.idem X _ x⟩)
  invFun p := (compatible o X p.1 p.2).glue.1
  left_inv := cuts_join o X c
  right_inv p := Prod.ext
    (Subtype.ext (compatible o X p.1 p.2).cut_join_left)
    (Subtype.ext (compatible o X p.1 p.2).cut_join_right)

/-- Phase predicates distinguish readouts without a nonbottom premise. -/
theorem phase_true_injective : Function.Injective (fun o : Observation Γ => phase o true) := by
  intro o p same
  ext c x
  apply ULift.ext
  have holds := congrArg (fun T : Phase Γ => T.holds ⟨c, x⟩) same
  change (value o ⟨c, x⟩ = true) = (value p ⟨c, x⟩ = true) at holds
  cases ho : value o ⟨c, x⟩ <;> cases hp : value p ⟨c, x⟩ <;> simp_all [value]

/-- A zero algebra cannot distinguish masks; witnesses make the operator faithful. -/
theorem cut_true_injective (X : Algebra Γ.Elements)
    (nonbottom : ∀ c, ∃ x : X.A.obj c, x ≠ Algebra.bottom X c) :
    Function.Injective (fun o : Observation Γ => (phase o true).cutHom X) := by
  intro o p same
  apply phase_true_injective
  apply Tope.ext
  intro c
  obtain ⟨x, hx⟩ := nonbottom c
  have equal := congrArg (fun k : X ⟶ X => k.f.app c x) same
  rw [cut_eq, cut_eq] at equal
  change value o c = true ↔ value p c = true
  cases ho : value o c <;> cases hp : value p c <;> simp_all

/-- An inhabited value at every element supplies the free algebra's separating witnesses. -/
theorem free_nonbottom (E : Γ.Elements ⥤ Type u) (inhabited : ∀ c, Nonempty (E.obj c)) :
    ∀ c, ∃ x : (monad.free.obj E).A.obj c, x ≠ Algebra.bottom (monad.free.obj E) c := by
  intro c
  obtain ⟨a⟩ := inhabited c
  refine ⟨Behavior.pure a, ?_⟩
  intro same
  rw [Algebra.free_bottom] at same
  have member := (Behavior.pure_app_mem (B := E) a (𝟙 c) a).mpr (E.map_id_apply c a).symm
  rw [same] at member
  exact Finset.notMem_empty a member

end Minerva.Affect.Geometry.PersistentObservation

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.Observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.Observation

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.ofEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.ofEvaluation

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.value

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.value_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.value_map

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.phase

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.phase_opposite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.phase_opposite

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.phase_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.phase_cover

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.phase_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.phase_disjoint

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.substitute

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.substitute_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.substitute_id

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.substitute_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.substitute_comp

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.phase_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.phase_substitute

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.phase_cosieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.phase_cosieve

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.cut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.cut_eq

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.cut_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.cut_substitute

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.cuts_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.cuts_join

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.compatible

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.partitionEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.partitionEquiv

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.phase_true_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.phase_true_injective

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.cut_true_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.cut_true_injective

/-- info: 'Minerva.Affect.Geometry.PersistentObservation.free_nonbottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.PersistentObservation.free_nonbottom
