import MinervaOrder.FutureEvidenceTableRepresentation

namespace MinervaOrder.FutureEvidence.Algebra

open CategoryTheory RestrictedEvidence

universe u v w

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  {θ : D ⟶ E} {B : D.Elements ⥤ Type u} {c c' : E.Elements}

/-- Code transport realizes the actual future product map, including argument alignment. -/
theorem decodeTable_transport (stable : Cartesian θ) (g : c ⟶ c') {m n : Nat}
    (source : Fin m ≃ CurrentArgument θ c) (target : Fin n ≃ CurrentArgument θ c')
    {Source : Fin m → Type v} {Target : Fin n → Type w}
    (decodeSource : ∀ i, Source i → B.obj ⟨c.1, (source i).val⟩)
    (decodeTarget : ∀ i, Target i → B.obj ⟨c'.1, (target i).val⟩)
    (align : Fin n → Fin m)
    (aligned : ∀ i, D.map g.val (source (align i)).val = (target i).val)
    (entry : ∀ i, Source (align i) → Target i)
    (realizes : ∀ i code, decodeTarget i (entry i code) =
      B.map (CategoryOfElements.homMk _ _ g.val (aligned i)) (decodeSource (align i) code))
    (table : ∀ i, Source i) :
    decodeTable stable target decodeTarget (FiniteTable.transport align entry table) =
      ((valueDependentProduct θ).obj B).map g (decodeTable stable source decodeSource table) := by
  apply (dependentTableEquiv stable B c').injective
  funext x
  obtain ⟨i, rfl⟩ := target.surjective x
  rw [decodeTable_entry, dependentTableEquiv_transport,
    CurrentTable.transport_entry stable g _ (source (align i)) (target i) (aligned i),
    decodeTable_entry]
  exact realizes i (table (align i))

end MinervaOrder.FutureEvidence.Algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.decodeTable_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.decodeTable_transport
