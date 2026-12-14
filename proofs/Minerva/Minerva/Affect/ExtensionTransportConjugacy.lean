import Minerva.Affect.ExtensionTransport

/-!
# Conjugacy of signed dictionaries

 Q2 (report R:259-394): when two lawful positive families are the same dictionary up to a
motive isomorphism.

`conjugate_iff`. An algebra isomorphism `h : P ≅ T` is a positive map from `F` to `G` if and
only if `G = conjugate F h`. The proof uses only the positive square and `h.inv_hom_id`.

Orbit criterion. `conjugate_refl`, `conjugate_trans` and `conjugate_symm` make signed
conjugation an action of the isomorphism groupoid of motives. `Conjugate F G` states that `G` is
in the orbit of `F`. `conjugate_iff_isIso` states that this is the existence of a positive map
with an invertible motive map. `Conjugate` is an equivalence relation.

The landed controls and the finite chain model are in `ExtensionTransportConjugacyExamples`.

Non-claims: no identification of `Motive ⟶ Motive` isomorphisms with profile automorphisms, no
multi-world criterion (open question Q142), no orbit classifier, no orbit code as dictionary
equality.
-/

namespace Minerva.Affect.ExtensionTransport

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension AlgebraicSection

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
  {P T U : Algebra (totalFunctor Θ).Elements}

/-! ## The conjugacy criterion -/

/-- A positive family is determined by its transport. The laws are propositions. -/
theorem family_eq_of_transport {F G : PositiveFamily N P} (same : F.transport = G.transport) :
    F = G := by
  cases F
  cases G
  cases same
  rfl

/-- An isomorphism `h` is a positive map from `F` to `G` if and only if the transport of `G` is
the conjugate transport. -/
theorem conjugate_transport_iff (F : PositiveFamily N P) (G : PositiveFamily N T) (h : P ≅ T) :
    (∃ k : PositiveMap F G, k.map = h.hom) ↔ G.transport = conjugateTransport F h := by
  constructor
  · rintro ⟨k, moved⟩
    have square := k.preserves
    rw [moved] at square
    unfold conjugateTransport
    rw [← square, ← Category.assoc, ← Functor.map_comp, h.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · intro same
    have family : G = conjugate F h := family_eq_of_transport same
    subst family
    exact ⟨conjugateMap F h, rfl⟩

/-- Q2-A at a fixed isomorphism. `h` is a positive map from `F` to `G` if and only if `G` is the
conjugate of `F` by `h`. -/
theorem conjugate_iff (F : PositiveFamily N P) (G : PositiveFamily N T) (h : P ≅ T) :
    (∃ k : PositiveMap F G, k.map = h.hom) ↔ G = conjugate F h :=
  (conjugate_transport_iff F G h).trans
    ⟨fun same => family_eq_of_transport same, fun same => by rw [same]; rfl⟩

/-! ## The groupoid action -/

/-- The identity isomorphism fixes every family. -/
theorem conjugate_refl (F : PositiveFamily N P) : conjugate F (Iso.refl P) = F :=
  ((conjugate_iff F F (Iso.refl P)).mp ⟨PositiveMap.id F, rfl⟩).symm

/-- Conjugation by `h`, then by `k`, is conjugation by `h ≪≫ k`. -/
theorem conjugate_trans (F : PositiveFamily N P) (h : P ≅ T) (k : T ≅ U) :
    conjugate (conjugate F h) k = conjugate F (h ≪≫ k) :=
  (conjugate_iff F _ (h ≪≫ k)).mp ⟨(conjugateMap F h).comp (conjugateMap (conjugate F h) k), rfl⟩

/-- Conjugation by `h.symm` undoes conjugation by `h`. -/
theorem conjugate_symm (F : PositiveFamily N P) (h : P ≅ T) :
    conjugate (conjugate F h) h.symm = F :=
  ((conjugate_iff (conjugate F h) F h.symm).mp ⟨conjugateInverse F h, rfl⟩).symm

/-- `G` is in the orbit of `F` under signed conjugation. The witness `h` is data of the claim;
the relation does not identify `F` and `G`. -/
def Conjugate (F : PositiveFamily N P) (G : PositiveFamily N T) : Prop :=
  ∃ h : P ≅ T, G = conjugate F h

/-- The orbit criterion. Two families are conjugate if and only if a positive map between them
has an invertible motive map. -/
theorem conjugate_iff_isIso (F : PositiveFamily N P) (G : PositiveFamily N T) :
    Conjugate F G ↔ ∃ k : PositiveMap F G, IsIso k.map := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨conjugateMap F h, by rw [conjugateMap_map]; infer_instance⟩
  · rintro ⟨k, iso⟩
    exact ⟨asIso k.map, (conjugate_iff F G (asIso k.map)).mp ⟨k, rfl⟩⟩

theorem Conjugate.refl (F : PositiveFamily N P) : Conjugate F F :=
  ⟨Iso.refl P, (conjugate_refl F).symm⟩

theorem Conjugate.symm {F : PositiveFamily N P} {G : PositiveFamily N T} (c : Conjugate F G) :
    Conjugate G F := by
  obtain ⟨h, rfl⟩ := c
  exact ⟨h.symm, (conjugate_symm F h).symm⟩

theorem Conjugate.trans {F : PositiveFamily N P} {G : PositiveFamily N T}
    {H : PositiveFamily N U} (first : Conjugate F G) (second : Conjugate G H) :
    Conjugate F H := by
  obtain ⟨h, rfl⟩ := first
  obtain ⟨k, rfl⟩ := second
  exact ⟨h ≪≫ k, conjugate_trans F h k⟩

end Minerva.Affect.ExtensionTransport

/-- info: 'Minerva.Affect.ExtensionTransport.family_eq_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.family_eq_of_transport

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_transport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_transport_iff

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_iff

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_refl

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_trans

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_symm

/-- info: 'Minerva.Affect.ExtensionTransport.Conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.Conjugate

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_iff_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_iff_isIso

/-- info: 'Minerva.Affect.ExtensionTransport.Conjugate.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.Conjugate.refl

/-- info: 'Minerva.Affect.ExtensionTransport.Conjugate.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.Conjugate.symm

/-- info: 'Minerva.Affect.ExtensionTransport.Conjugate.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.Conjugate.trans
