/-
Typed defect transport across change of base.

A repair defect is not a lattice term: it factors through the
selected interior and closure of a cut adjunction. Transporting a
defect therefore needs two kinds of data with different provenance.
Subtraction preservation of the carrier map comes from base-map
order data, classified in `ResidualReindexing`. The commuting square
for each selected operator is repair policy: no property of the base
map supplies it, and the refutation pin shows the identity carrier
map, which preserves every lattice operation, still fails to
transport a defect between two adjunctions on one carrier.
-/
import Mathlib.Data.Fintype.Powerset
import MinervaOrder.Repair
import MinervaOrder.ResidualReindexing

namespace MinervaOrder

namespace ResidualTransport

open Repair

variable {H C H' C' : Type*}
  [GeneralizedCoheytingAlgebra H] [PartialOrder C]
  [GeneralizedCoheytingAlgebra H'] [PartialOrder C']

/-! ## Transport under explicit squares -/

/-- Deletion defects transport along a subtraction-preserving carrier
map with an inside square. -/
theorem transport_deleteDefect
    (A : CutAdjunction H C) (A' : CutAdjunction H' C')
    (transport : H → H')
    (hsdiff : ∀ x y : H, transport (x \ y) = transport x \ transport y)
    (hinside : ∀ state,
      transport (A.inside state) = A'.inside (transport state))
    (state : H) :
    transport (deleteDefect A state) = deleteDefect A' (transport state) := by
  simp only [deleteDefect, hsdiff, hinside]

/-- Addition defects transport along a subtraction-preserving carrier
map with a close square. -/
theorem transport_addDefect
    (A : CutAdjunction H C) (A' : CutAdjunction H' C')
    (transport : H → H')
    (hsdiff : ∀ x y : H, transport (x \ y) = transport x \ transport y)
    (hclose : ∀ state,
      transport (A.close state) = A'.close (transport state))
    (state : H) :
    transport (addDefect A state) = addDefect A' (transport state) := by
  simp only [addDefect, hsdiff, hclose]

/-- The repair band transports under both squares. -/
theorem transport_repairBand
    (A : CutAdjunction H C) (A' : CutAdjunction H' C')
    (transport : H → H')
    (hsdiff : ∀ x y : H, transport (x \ y) = transport x \ transport y)
    (hinside : ∀ state,
      transport (A.inside state) = A'.inside (transport state))
    (hclose : ∀ state,
      transport (A.close state) = A'.close (transport state))
    (state : H) :
    transport (repairBand A state) = repairBand A' (transport state) := by
  simp only [repairBand, hsdiff, hinside, hclose]

/-! ## The squares are not free

Two adjunctions on the carrier `Finset (Fin 2)`: the identity
adjunction, and the two-cut adjunction whose closed states are the
empty set and the full set. The identity carrier map preserves every
lattice operation and subtraction, and the deletion defects still
disagree. Residual preservation of the carrier map cannot replace
the inside square. -/

/-- The identity cut adjunction: every state is closed. -/
def identityCut : CutAdjunction (Finset (Fin 2)) (Finset (Fin 2)) where
  embed := (OrderIso.refl (Finset (Fin 2))).toOrderEmbedding
  hull := id
  core := id
  hull_gc _ _ := Iff.rfl
  core_gc _ _ := Iff.rfl

/-- The two-cut adjunction: only the empty and the full state are
closed. -/
def twoCut : CutAdjunction (Finset (Fin 2)) Bool where
  embed :=
    { toFun := fun b => cond b Finset.univ ∅
      inj' := by intro a b h; revert h; cases a <;> cases b <;> decide
      map_rel_iff' := by intro a b; cases a <;> cases b <;> decide }
  hull := fun s => decide (s ≠ ∅)
  core := fun s => decide (s = Finset.univ)
  hull_gc := by intro s c; revert s c; decide
  core_gc := by intro c s; revert c s; decide

/-- The identity carrier map fails to transport the deletion defect
between the two adjunctions: the inside square is selected repair
data, not a consequence of residual preservation. -/
theorem identity_transport_needs_inside_square :
    deleteDefect identityCut {0} ≠ deleteDefect twoCut ({0} : Finset (Fin 2)) := by
  decide

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.ResidualTransport.transport_deleteDefect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualTransport.transport_deleteDefect

/-- info: 'MinervaOrder.ResidualTransport.transport_addDefect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualTransport.transport_addDefect

/-- info: 'MinervaOrder.ResidualTransport.transport_repairBand' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualTransport.transport_repairBand

/-- info: 'MinervaOrder.ResidualTransport.identityCut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualTransport.identityCut

/-- info: 'MinervaOrder.ResidualTransport.twoCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualTransport.twoCut

/-- info: 'MinervaOrder.ResidualTransport.identity_transport_needs_inside_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualTransport.identity_transport_needs_inside_square

end ResidualTransport

end MinervaOrder
