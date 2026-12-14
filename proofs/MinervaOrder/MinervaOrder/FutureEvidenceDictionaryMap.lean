import MinervaOrder.FutureEvidenceAlgebraicPreservation

/-!
# Dictionary maps that move the tail

The shipped transfer laws keep one half of the dictionary fixed.
`AlgebraicSection.extend_map_of_algebraic` varies the motive over a fixed tail.
`AlgebraicSection.extend_pullTail` varies the tail and pulls the motive along
it. A dictionary map pairs the two.

The variance is the trap. A map of dictionaries from `F` over `Θ` to `G` over
`Ψ` carries a negative map that runs `Ψ ⟶ Θ`, so its field is
`NegativeMap M N`, not `NegativeMap N M`. The motive half is then a positive map
out of the family pulled back along that negative map.

`act` moves a body: pull it along the tail, then push it along the motive.
`transfer` is the single transfer law. It is the interface item
`dictionary_transfer`. Its proof is `extend_pullTail`, then
`extend_map_of_algebraic`, in that order.

`id` and `comp` make dictionary maps composable. The composite needs a positive
map back along the reindexing comparison, which `PositiveMap.ofInverse` supplies
from the shipped `NegativeMap.positiveComposition`: the carrier of that
comparison is invertible, and the preservation square inverts with it.
`act_id`, `act_comp`, `transfer_id`, and `transfer_comp` are the laws.
-/

namespace MinervaOrder.FutureEvidence.Refinement

open CategoryTheory FunctorToTypesSlice RestrictedEvidence DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

section Inverse

variable {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
  {P Q : Algebra (totalFunctor Θ).Elements}

/-- An invertible motive map carries the preservation square backwards. -/
noncomputable def PositiveMap.ofInverse {F : PositiveFamily N P} {G : PositiveFamily N Q}
    (k : PositiveMap F G) (back : Q ⟶ P) (forward : k.map ≫ back = 𝟙 P)
    (backward : back ≫ k.map = 𝟙 Q) : PositiveMap G F where
  map := back
  preserves := by
    have small : (Algebra.reindex (smallerTail Θ N)).map back ≫
        (Algebra.reindex (smallerTail Θ N)).map k.map = 𝟙 _ := by
      rw [← (Algebra.reindex (smallerTail Θ N)).map_comp, backward]
      exact (Algebra.reindex (smallerTail Θ N)).map_id Q
    have large : (Algebra.reindex (largerTail Θ)).map k.map ≫
        (Algebra.reindex (largerTail Θ)).map back = 𝟙 _ := by
      rw [← (Algebra.reindex (largerTail Θ)).map_comp, forward]
      exact (Algebra.reindex (largerTail Θ)).map_id P
    calc (Algebra.reindex (smallerTail Θ N)).map back ≫ F.transport
        = (Algebra.reindex (smallerTail Θ N)).map back ≫
            (F.transport ≫ (Algebra.reindex (largerTail Θ)).map k.map) ≫
              (Algebra.reindex (largerTail Θ)).map back := by
          rw [Category.assoc, large, Category.comp_id]
      _ = (Algebra.reindex (smallerTail Θ N)).map back ≫
            ((Algebra.reindex (smallerTail Θ N)).map k.map ≫ G.transport) ≫
              (Algebra.reindex (largerTail Θ)).map back := by
          rw [k.preserves]
      _ = ((Algebra.reindex (smallerTail Θ N)).map back ≫
            (Algebra.reindex (smallerTail Θ N)).map k.map) ≫
              G.transport ≫ (Algebra.reindex (largerTail Θ)).map back := by
          simp only [Category.assoc]
      _ = G.transport ≫ (Algebra.reindex (largerTail Θ)).map back := by
          rw [small, Category.id_comp]

theorem PositiveMap.ofInverse_map {F : PositiveFamily N P} {G : PositiveFamily N Q}
    (k : PositiveMap F G) (back : Q ⟶ P) (forward : k.map ≫ back = 𝟙 P)
    (backward : back ≫ k.map = 𝟙 Q) :
    (PositiveMap.ofInverse k back forward backward).map = back := rfl

end Inverse

section Comparison

variable {Θ Ψ Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} {L : NegativeTail Ω}

/-- The reindexing comparison of two composable negative maps, read backwards. -/
noncomputable def NegativeMap.positiveCompositionInv (h : NegativeMap N M) (k : NegativeMap M L)
    {Q : Algebra (totalFunctor Ω).Elements} (F : PositiveFamily L Q) :
    PositiveMap ((h.comp k).positiveFamily F) (h.positiveFamily (k.positiveFamily F)) :=
  PositiveMap.ofInverse (h.positiveComposition k F)
    ((Algebra.reindexComposition (totalNatTrans h.map) (totalNatTrans k.map)).hom.app Q)
    (by
      change (Algebra.reindexComposition (totalNatTrans h.map) (totalNatTrans k.map)).inv.app Q ≫
        (Algebra.reindexComposition (totalNatTrans h.map) (totalNatTrans k.map)).hom.app Q = 𝟙 _
      simp)
    (by
      change (Algebra.reindexComposition (totalNatTrans h.map) (totalNatTrans k.map)).hom.app Q ≫
        (Algebra.reindexComposition (totalNatTrans h.map) (totalNatTrans k.map)).inv.app Q = 𝟙 _
      simp)

end Comparison

variable {Θ Ψ Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} {L : NegativeTail Ω}
  {P : Algebra (totalFunctor Θ).Elements} {Q : Algebra (totalFunctor Ψ).Elements}
  {T : Algebra (totalFunctor Ω).Elements}

/-- A map of dictionaries. The tail runs backwards; the motive runs forwards out of the
family pulled back along that tail. -/
structure DictionaryMap (F : PositiveFamily N P) (G : PositiveFamily M Q) where
  tail : NegativeMap M N
  motive : PositiveMap (tail.positiveFamily F) G

namespace DictionaryMap

variable {F : PositiveFamily N P} {G : PositiveFamily M Q} {H : PositiveFamily L T}

/-- Pull a body along the tail, then push it along the motive. -/
noncomputable def act (Φ : DictionaryMap F G) (b : Body P) : Body Q :=
  mapBody Φ.motive.map (TailSubstitution.body Φ.tail b)

/-- The transfer law. The extension pulled along the tail and pushed along the motive is
the extension of the moved body. This is the interface item `dictionary_transfer`. -/
theorem transfer (Φ : DictionaryMap F G) (b : Body P) :
    (extend F b).precompose (CategoryOfElements.map (totalNatTrans Φ.tail.map)) ≫
        Φ.motive.map.f =
      extend G (Φ.act b) := by
  rw [← AlgebraicSection.extend_pullTail Φ.tail F b]
  exact AlgebraicSection.extend_map_of_algebraic Φ.motive (TailSubstitution.body Φ.tail b)

/-- The identity dictionary map keeps the tail and the motive. -/
noncomputable def id (F : PositiveFamily N P) : DictionaryMap F F where
  tail := NegativeMap.id N
  motive := NegativeMap.positiveIdentity F

/-- Dictionary maps compose. The tail composes backwards, and the motive composes through
the reindexing comparison. -/
noncomputable def comp (Φ : DictionaryMap F G) (Ξ : DictionaryMap G H) : DictionaryMap F H where
  tail := Ξ.tail.comp Φ.tail
  motive := (Ξ.tail.positiveCompositionInv Φ.tail F).comp
    ((Ξ.tail.positiveMap Φ.motive).comp Ξ.motive)

theorem act_id (F : PositiveFamily N P) (b : Body P) : (DictionaryMap.id F).act b = b := rfl

theorem act_comp (Φ : DictionaryMap F G) (Ξ : DictionaryMap G H) (b : Body P) :
    (Φ.comp Ξ).act b = Ξ.act (Φ.act b) := rfl

/-- The transfer law at the identity dictionary map returns the extension. -/
theorem transfer_id (F : PositiveFamily N P) (b : Body P) :
    (extend F b).precompose
          (CategoryOfElements.map (totalNatTrans (DictionaryMap.id F).tail.map)) ≫
        (DictionaryMap.id F).motive.map.f =
      extend F b := by
  rw [transfer, act_id]

/-- Two transfers in sequence are the transfer of the composite. -/
theorem transfer_comp (Φ : DictionaryMap F G) (Ξ : DictionaryMap G H) (b : Body P) :
    Section.precompose (CategoryOfElements.map (totalNatTrans Ξ.tail.map))
          ((extend F b).precompose (CategoryOfElements.map (totalNatTrans Φ.tail.map)) ≫
            Φ.motive.map.f) ≫
        Ξ.motive.map.f =
      extend H ((Φ.comp Ξ).act b) := by
  rw [transfer Φ b, transfer Ξ (Φ.act b), act_comp]

end DictionaryMap

end MinervaOrder.FutureEvidence.Refinement

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.ofInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.ofInverse

/-- info: 'MinervaOrder.FutureEvidence.Refinement.PositiveMap.ofInverse_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.PositiveMap.ofInverse_map

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveCompositionInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeMap.positiveCompositionInv

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.act

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.transfer

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.act_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.act_id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.act_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.act_comp

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.transfer_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.transfer_id

/-- info: 'MinervaOrder.FutureEvidence.Refinement.DictionaryMap.transfer_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.DictionaryMap.transfer_comp
