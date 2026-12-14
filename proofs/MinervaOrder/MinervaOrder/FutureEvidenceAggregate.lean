import MinervaOrder.FutureEvidenceDependentHandler
import MinervaOrder.FutureEvidenceLateAggregate
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The dependent aggregate as a representing algebra

An aggregate of a full algebra `P` over the elements of a value diagram is a full
algebra over the worlds with a universal dependent handler. This is the left
adjoint of reindexing along the display, stated at one object and without a
reindexed algebra.

The module proves what follows from the universal property alone, and it
supplies the aggregates that the library can construct.

* Two aggregates of one family are isomorphic by a unique full map that commutes
  with the units.
* The free algebra on the total diagram is the aggregate of a free family, for
  every display.
* A colimit cofork of the reflexive presenting pair is an aggregate. The
  hypothesis is a coequalizer of full algebra maps. Surjectivity of its
  underlying map is not assumed and is not concluded.
* Elimination has the beta law and the eta law, the unit commutes with cuts, and
  sequencing a program through the aggregate and then eliminating is sequencing
  through the handler.
* The refusal law: when the carrier of an aggregate at a world has one element,
  the unit sends every entry of every local profile at that world to the bottom.
  An aggregate that is zero where a tag is absent loses the evidence of every
  tag that a current tag reaches.

Boundary: no aggregate of a nonfree family is constructed here. The base
category has world arrows only.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory CategoryTheory.Limits FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- An aggregate of a family: a full algebra over the worlds with a universal dependent
handler. -/
structure Aggregate (P : Algebra A.Elements) where
  algebra : Algebra C
  unit : DependentHandler P algebra
  desc : ∀ {Q : Algebra C}, DependentHandler P Q → (algebra ⟶ Q)
  fac : ∀ {Q : Algebra C} (h : DependentHandler P Q), unit.comp (desc h) = h
  uniq : ∀ {Q : Algebra C} (m m' : algebra ⟶ Q), unit.comp m = unit.comp m' → m = m'

namespace Aggregate

variable {P : Algebra A.Elements} (G : Aggregate P)

/-- The universal property as a bijection: the hom-set of the left adjoint. -/
noncomputable def homEquiv (Q : Algebra C) : (G.algebra ⟶ Q) ≃ DependentHandler P Q where
  toFun m := G.unit.comp m
  invFun h := G.desc h
  left_inv _ := G.uniq _ _ (G.fac _)
  right_inv h := G.fac h

/-- The eta law: a full map out of the aggregate is the elimination of its restriction. -/
theorem desc_comp {Q : Algebra C} (m : G.algebra ⟶ Q) : G.desc (G.unit.comp m) = m :=
  (G.homEquiv Q).symm_apply_apply m

theorem comp_comp {Q Q' Q'' : Algebra C} (h : DependentHandler P Q) (m : Q ⟶ Q') (m' : Q' ⟶ Q'') :
    (h.comp m).comp m' = h.comp (m ≫ m') := by
  apply DependentHandler.ext
  exact Category.assoc _ _ _

theorem comp_id {Q : Algebra C} (h : DependentHandler P Q) : h.comp (𝟙 Q) = h := by
  apply DependentHandler.ext
  exact Category.comp_id _

/-- Elimination is natural in the target. -/
theorem desc_naturality {Q Q' : Algebra C} (h : DependentHandler P Q) (m : Q ⟶ Q') :
    G.desc (h.comp m) = G.desc h ≫ m := by
  apply G.uniq
  rw [G.fac, ← comp_comp, G.fac]

/-- Two aggregates of one family are isomorphic, compatibly with the units. -/
noncomputable def uniqueIso (G' : Aggregate P) : G.algebra ≅ G'.algebra where
  hom := G.desc G'.unit
  inv := G'.desc G.unit
  hom_inv_id := by
    apply G.uniq
    rw [← comp_comp, G.fac, G'.fac, comp_id]
  inv_hom_id := by
    apply G'.uniq
    rw [← comp_comp, G'.fac, G.fac, comp_id]

theorem unit_uniqueIso (G' : Aggregate P) : G.unit.comp (G.uniqueIso G').hom = G'.unit :=
  G.fac G'.unit

/-- The unit commutes with cuts: a later obligation of a local element is an element of the
current carrier of the aggregate. -/
theorem unit_cut (x : A.Elements) (S : Cosieve x.1) (p : P.A.obj x) :
    G.unit.j.app x.1 ⟨x.2, cut P (S.over x) p⟩ = cut G.algebra S (G.unit.j.app x.1 ⟨x.2, p⟩) :=
  G.unit.cut x S p

/-- The refusal law. A one-element carrier of the aggregate at a world sends every entry of
every local profile at that world to the bottom. -/
theorem unit_eq_bottom_of_subsingleton (x : A.Elements) [Subsingleton (G.algebra.A.obj x.1)]
    (R : Behavior P.A x) {e : C} (f : x.1 ⟶ e) (p : P.A.obj ⟨e, A.map f x.2⟩)
    (member : p ∈ R.app (liftArrow x f)) :
    G.unit.j.app e ⟨A.map f x.2, p⟩ = Algebra.bottom G.algebra e := by
  apply AlgebraOrder.eq_bottom_of_subsingleton G.algebra ((tag R).map G.unit.j) f
  exact (Behavior.mem_map G.unit.j (tag R) f _).mpr
    ⟨⟨A.map f x.2, p⟩, (mem_tag R f _).mpr ⟨p, member, rfl⟩, rfl⟩

variable {D : C ⥤ Type u}

/-- Sequencing a program with a section of the family, into the aggregate. -/
noncomputable def seq (k : Program D A) (n : Section P.A) : D ⟶ G.algebra.A :=
  G.unit.seq k n

/-- Eliminating a sequence into the aggregate is sequencing through the handler. -/
theorem seq_desc {Q : Algebra C} (h : DependentHandler P Q) (k : Program D A) (n : Section P.A) :
    G.seq k n ≫ (G.desc h).f = h.seq k n := by
  have step := DependentHandler.seq_comp G.unit (G.desc h) k n
  rw [G.fac] at step
  exact step.symm

end Aggregate

/-- The aggregate of a free family is the free algebra on the total diagram, for every
display. -/
noncomputable def Aggregate.free (B : A.Elements ⥤ Type u) : Aggregate (monad.free.obj B) where
  algebra := monad.free.obj (totalFunctor B)
  unit := aggregateFree (𝟙 _)
  desc h := aggregateFree.symm h
  fac h := by
    have natural := aggregateFree_naturality (𝟙 (monad.free.obj (totalFunctor B)))
      (aggregateFree.symm h)
    rw [Category.id_comp, Equiv.apply_symm_apply] at natural
    exact natural.symm
  uniq m m' same := by
    have left := aggregateFree_naturality (𝟙 (monad.free.obj (totalFunctor B))) m
    have right := aggregateFree_naturality (𝟙 (monad.free.obj (totalFunctor B))) m'
    rw [Category.id_comp] at left right
    exact aggregateFree.injective (left.trans (same.trans right.symm))

/-- A colimit cofork of the presenting pair is an aggregate. The hypothesis is a coequalizer in
full algebras; nothing is assumed about its underlying map. -/
noncomputable def Aggregate.ofCoequalizer (P : Algebra A.Elements)
    (s : Cofork (presentResolve P) (presentTag P)) (colimit : IsColimit s) : Aggregate P where
  algebra := s.pt
  unit := presentationEquiv P ⟨s.π, s.condition⟩
  desc h := Cofork.IsColimit.desc colimit ((presentationEquiv P).symm h).1
    ((presentationEquiv P).symm h).2
  fac h := by
    apply DependentHandler.ext
    have factor := Cofork.IsColimit.π_desc' colimit ((presentationEquiv P).symm h).1
      ((presentationEquiv P).symm h).2
    have value := congrArg (fun m : monad.free.obj (totalFunctor P.A) ⟶ _ =>
      FutureEvidence.unit (totalFunctor P.A) ≫ m.f) factor
    have back := congrArg DependentHandler.j ((presentationEquiv P).apply_symm_apply h)
    exact value.trans back
  uniq m m' same := by
    apply Cofork.IsColimit.hom_ext colimit
    apply free_hom_ext
    intro c w
    exact congrArg (fun h : DependentHandler P _ => h.j.app c w) same

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.homEquiv

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.desc_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.desc_comp

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.comp_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.comp_comp

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.comp_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.comp_id

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.desc_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.desc_naturality

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.uniqueIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.uniqueIso

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.unit_uniqueIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.unit_uniqueIso

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.unit_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.unit_cut

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.unit_eq_bottom_of_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.unit_eq_bottom_of_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.seq

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.seq_desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.seq_desc

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.free

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.ofCoequalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.ofCoequalizer
