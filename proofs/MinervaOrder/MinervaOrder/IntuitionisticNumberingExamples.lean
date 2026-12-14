import MinervaOrder.IntuitionisticNumbering
import MinervaOrder.IntuitionisticBoundaryCoverageExamples

namespace MinervaOrder.Intuitionistic.Finite.DenseBits

theorem least_bit_first : equivalence 3 (fun i => i.val == 0) = 1 ∧
    equivalence 3 (fun i => i.val == 2) = 4 := by decide

end MinervaOrder.Intuitionistic.Finite.DenseBits

namespace MinervaOrder.Intuitionistic.Finite.StorageNumbering

theorem implication_positions :
    (SignatureExamples.repeated.implicationAt (implicationOrder SignatureExamples.repeated ⟨0, by decide⟩)).position = 2 ∧
    (SignatureExamples.repeated.implicationAt (implicationOrder SignatureExamples.repeated ⟨1, by decide⟩)).position = 3 := by
  decide

theorem atoms_before_implications :
    signatureIndex SignatureExamples.repeated (SignatureExamples.repeatedKey false true) = 8 := by decide

theorem numeric_order_does_not_imply_inclusion :
    (1 : Fin 4) < 2 ∧
      ¬Signature.Includes (.nil : Program (Fin 2) 0)
        ((signatureIndex .nil).symm 1) ((signatureIndex .nil).symm 2) := by
  rw [signature_includes_iff_bitand]
  decide

theorem bit_containment_does_not_preserve_local :
    Signature.Includes PaletteExamples.implication
        ((signatureIndex PaletteExamples.implication).symm 4)
        ((signatureIndex PaletteExamples.implication).symm 5) ∧
      Signature.Local PaletteExamples.implication ((signatureIndex PaletteExamples.implication).symm 4) ∧
        ¬Signature.Local PaletteExamples.implication ((signatureIndex PaletteExamples.implication).symm 5) := by
  rw [signature_includes_iff_bitand]
  decide

theorem pending_only_index :
    assignmentIndex InsertionExamples.observed PaletteExamples.shared BoundaryAssignmentExamples.allTrue = 3 := by decide

theorem closed_index :
    assignmentIndex InsertionExamples.fullyClosed PaletteExamples.shared (fun w => False.elim (by
      have pending := w.property
      simp [InsertionExamples.fullyClosed] at pending)) = 0 := by decide

end MinervaOrder.Intuitionistic.Finite.StorageNumbering

/-- info: 'MinervaOrder.Intuitionistic.Finite.DenseBits.least_bit_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.DenseBits.least_bit_first

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.implication_positions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.implication_positions

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.atoms_before_implications' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.atoms_before_implications

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.pending_only_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.pending_only_index

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.closed_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.closed_index

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.numeric_order_does_not_imply_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.numeric_order_does_not_imply_inclusion

/-- info: 'MinervaOrder.Intuitionistic.Finite.StorageNumbering.bit_containment_does_not_preserve_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.StorageNumbering.bit_containment_does_not_preserve_local
