import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

open scoped BigOperators

/-- The necessary conditions on feasible complements in a fixed-size context. -/
structure Relaxation {names : Nat} (targetSize : Nat) (weight : Fin names → ZMod 6) (deletion : Finset (Fin names) → Prop) : Prop where
  empty : deletion ∅
  union : ∀ ⦃D E⦄, deletion D → deletion E → deletion (D ∪ E)
  allowed : ∀ ⦃D⦄, deletion D → D.Nonempty →
    (∑ i ∈ D, weight i) ≠ 0 ∧ (∑ i ∈ D, weight i) ≠ 5
  hits : ∀ T : Finset (Fin names), T.card = targetSize → ∃ D ⊆ T, D.Nonempty ∧ deletion D

/-- The subset represented by the low `names` bits of a mask. -/
def decodeMask {names : Nat} (mask : Nat) : Finset (Fin names) :=
  Finset.univ.filter fun i => mask.testBit i.val

/-- The empty mask is allowed. The other masks must avoid residues zero and five. -/
def allowed {names : Nat} (weight : Fin names → ZMod 6) (mask : Nat) : Bool :=
  mask == 0 ||
    let residue := ∑ i ∈ decodeMask mask, weight i
    residue != 0 && residue != 5

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion
