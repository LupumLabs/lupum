import Helly.Alma.Extracted.Funs
import Minerva.Verification.Helly.Alma.MapEquality
import VersionVector.LatticeLaws

open Aeneas Aeneas.Std Result
open alma.minerva.metis.attest.Cut.Insts (CoreCmpPartialEqCut)

namespace Minerva.Verification.Helly.Alma.Basis

abbrev Cut := _root_.minerva.metis.attest.Cut

theorem equality (left right : Cut) :
    CoreCmpPartialEqCut.eq left right =
      ok (decide (left.counters.entries = right.counters.entries)) := by
  unfold CoreCmpPartialEqCut.eq
    alma.minerva.metis.version_vector.VersionVector.Insts.CoreCmpPartialEqVersionVector.eq
    alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq
  exact MapEquality.compare_eq _ _ (by intros; rfl) (by intros; rfl) _ _

theorem equal_iff (left right : Cut) :
    CoreCmpPartialEqCut.eq left right = ok true ↔ left = right := by
  rw [equality]
  cases left with
  | mk left =>
    cases right with
    | mk right =>
      cases left
      cases right
      simp

theorem inequality (left right : Cut) :
    core.cmp.PartialEq.ne.trait_default CoreCmpPartialEqCut left right =
      ok (decide (left.counters.entries ≠ right.counters.entries)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, equality]

/-- Canonicality connects structural comparison to causal coordinate meaning. -/
theorem denotation_iff (left right : Cut)
    (leftCanonical : VersionVector.Wire.EncoderWellFormed left)
    (rightCanonical : VersionVector.Wire.EncoderWellFormed right) :
    CoreCmpPartialEqCut.eq left right = ok true ↔
      ∀ query, VersionVector.denoteNat left.counters.entries query =
        VersionVector.denoteNat right.counters.entries query := by
  rw [equal_iff]
  constructor
  · rintro rfl query
    rfl
  · exact VersionVector.LatticeLaws.canonicalVector_eq_of_denote_eq
      left right leftCanonical rightCanonical

/-- A stored zero has the empty vector's meaning but violates its canonical form. -/
theorem stored_zero_not_equal :
    let empty : Cut := ⟨⟨[]⟩⟩
    let storedZero : Cut := ⟨⟨[(0#u32, 0#u64)]⟩⟩
    CoreCmpPartialEqCut.eq empty storedZero = ok false ∧
      ∀ query, VersionVector.denoteNat empty.counters.entries query =
        VersionVector.denoteNat storedZero.counters.entries query := by
  constructor
  · rfl
  · intro query
    simp [VersionVector.denoteNat]

end Minerva.Verification.Helly.Alma.Basis

/-- info: 'Minerva.Verification.Helly.Alma.Basis.equality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Basis.equality
/-- info: 'Minerva.Verification.Helly.Alma.Basis.equal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Basis.equal_iff
/-- info: 'Minerva.Verification.Helly.Alma.Basis.inequality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Basis.inequality
/-- info: 'Minerva.Verification.Helly.Alma.Basis.denotation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Basis.denotation_iff
/-- info: 'Minerva.Verification.Helly.Alma.Basis.stored_zero_not_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.Basis.stored_zero_not_equal
