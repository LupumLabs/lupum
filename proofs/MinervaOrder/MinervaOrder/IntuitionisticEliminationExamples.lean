import MinervaOrder.IntuitionisticCertificateCompleteness
import MinervaOrder.IntuitionisticBoundaryCoverageExamples

namespace MinervaOrder.Intuitionistic.Finite.EliminationExamples

open Signature Signature.Elimination SignatureExamples

theorem first_round_reflexivity :
    impossible ∈ rounds reflexive 0 ∧ impossible ∉ rounds reflexive 1 := by
  constructor
  · exact Finset.mem_univ _
  · intro retained
    obtain ⟨target, _, witness⟩ := ((mem_prune reflexive _ _).mp retained).2 reflexiveReason rfl
    exact impossible_has_no_witness target witness

theorem absent_table_is_incomplete :
    ValidExclusions reflexive emptyRecords ∧ emptyRecords impossible = none ∧
      impossible ∉ survivors reflexive := by
  refine ⟨unexcluded_is_not_support.1, rfl, ?_⟩
  exact unexcluded_is_not_support.2.2 _ (survivors_supported reflexive)

private def nestedInnerTarget : LocalType nested :=
  ⟨⟨fun atom => atom == 1, fun _ => false⟩, by decide⟩

theorem second_round_dependency :
    nestedWaiting ∈ rounds nested 1 ∧ nestedWaiting ∉ rounds nested 2 := by
  constructor
  · apply (mem_prune nested _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have first : Witness nested nestedWaiting.val inner nestedInnerTarget.val := by
      unfold Witness Includes
      decide
    have second := strict_rank_dependency.2.2
    simp only [nested, Program.Implications, Instruction.Implications, Sum.forall,
      IsEmpty.forall_iff, true_and]
    exact ⟨fun _ _ => ⟨nestedInnerTarget, Finset.mem_univ _, first⟩,
      fun _ _ => ⟨nestedTarget, Finset.mem_univ _, second⟩⟩
  · intro retained
    obtain ⟨target, present, witness⟩ := ((mem_prune nested _ _).mp retained).2 outer rfl
    have targetAtom : target.val.1 0 = true := witness.2.1
    have targetBit : target.val.2 inner = false := witness.2.2
    obtain ⟨last, _, counterexample⟩ := ((mem_prune nested _ _).mp present).2 inner targetBit
    have carried := counterexample.1.1 0 targetAtom
    have absent : last.val.1 0 = false := counterexample.2.2
    exact Bool.false_ne_true (absent.symm.trans carried)

theorem self_witness_survives : selfWitness ∈ survivors PaletteExamples.implication := by
  apply greatest PaletteExamples.implication {selfWitness} ?_ (by simp)
  intro source member
  obtain rfl := Set.mem_singleton_iff.mp member
  simp only [PaletteExamples.implication, Program.Implications, Instruction.Implications,
    Sum.forall, IsEmpty.forall_iff, true_and]
  intro i _
  cases i
  exact ⟨selfWitness, member, ⟨fun _ => id, fun _ => id⟩, rfl, rfl⟩

theorem unused_atom_survives (present : Bool) :
    (⟨atomOnly present, unused_atom_is_local present⟩ : LocalType (.nil : Program (Fin 1) 0)) ∈
      survivors .nil := by
  apply greatest .nil Set.univ ?_ (Set.mem_univ _)
  intro _ _ i
  exact Empty.elim i

theorem complete_nonforcing_preserves_distinction :
    (∃ certificate : CertificateCheck.Certificate InsertionExamples.observed PaletteExamples.shared,
      (CertificateCheck.check InsertionExamples.observed InsertionExamples.valuation PaletteExamples.shared
        0 0 .notForced certificate).accepted = true) ∧
      ¬(InsertionExamples.observed.exploration InsertionExamples.valuation).Forces 0
        (PaletteExamples.shared.formulas 0).neg := by
  refine ⟨?_, BoundaryAssignmentExamples.nonforcing_does_not_certify_negation.2⟩
  exact (CertificateCheck.accepted_iff_universal _ _ _ _ _ _).mpr
    BoundaryAssignmentExamples.nonforcing_does_not_certify_negation.1

theorem no_certificate_bypasses_refusal
    (certificate : CertificateCheck.Certificate InsertionExamples.observed reflexive) :
    TableAdmission.check InsertionExamples.observed BoundaryAssignmentExamples.emptyVocabulary reflexive
      0 1 .forced certificate ⟨0, 0⟩ = .refused .signatures := rfl

end MinervaOrder.Intuitionistic.Finite.EliminationExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.EliminationExamples.first_round_reflexivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.EliminationExamples.first_round_reflexivity

/-- info: 'MinervaOrder.Intuitionistic.Finite.EliminationExamples.absent_table_is_incomplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.EliminationExamples.absent_table_is_incomplete

/-- info: 'MinervaOrder.Intuitionistic.Finite.EliminationExamples.second_round_dependency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.EliminationExamples.second_round_dependency

/-- info: 'MinervaOrder.Intuitionistic.Finite.EliminationExamples.self_witness_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.EliminationExamples.self_witness_survives

/-- info: 'MinervaOrder.Intuitionistic.Finite.EliminationExamples.unused_atom_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.EliminationExamples.unused_atom_survives

/-- info: 'MinervaOrder.Intuitionistic.Finite.EliminationExamples.complete_nonforcing_preserves_distinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.EliminationExamples.complete_nonforcing_preserves_distinction

/-- info: 'MinervaOrder.Intuitionistic.Finite.EliminationExamples.no_certificate_bypasses_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.EliminationExamples.no_certificate_bypasses_refusal
