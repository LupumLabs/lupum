import MinervaOrder.IntuitionisticSerialNumbering
import MinervaOrder.IntuitionisticSignatureExamples

namespace MinervaOrder.Intuitionistic.Finite.SerialExamples

open Signature Signature.Serial SignatureExamples

theorem initial_absence_is_unsettled :
    (initial reflexive).records impossible = none ∧ ¬Settled reflexive (initial reflexive) := by
  refine ⟨rfl, ?_⟩
  apply (settled_iff_no_removal reflexive (initial reflexive)).not.mpr
  push Not
  exact ⟨impossible, reflexiveReason, rfl, rfl, fun target _ => impossible_has_no_witness target⟩

theorem self_witness_cannot_be_removed :
    ¬Removable PaletteExamples.implication (initial PaletteExamples.implication).records
      selfWitness implicationReason := by
  intro removable
  exact removable.blocked selfWitness rfl ⟨⟨fun _ => id, fun _ => id⟩, rfl, rfl⟩

theorem waiting_requires_prior_removal :
    ¬Removable nested (initial nested).records nestedWaiting outer := by
  intro removable
  exact removable.blocked nestedTarget rfl strict_rank_dependency.2.2

theorem unused_atoms_need_no_removal : Settled (.nil : Program (Fin 1) 0) (initial .nil) := by
  intro _ _ reason
  exact Empty.elim reason

private def independent : Program (Fin 1) 2 := .snoc (.snoc .nil .top) (.imp 0 0)

private def reason : independent.Implications := .inr ()

private def key (atom : Bool) : LocalType independent :=
  ⟨⟨fun _ => atom, fun _ => false⟩, by cases atom <;> decide⟩

private theorem key_ne (atom : Bool) : key (!atom) ≠ key atom := by
  intro equal
  have bits := congrArg (fun source : LocalType independent => source.val.1 0) equal
  cases atom <;> cases bits

private theorem removable (records : Exclusions independent) (atom : Bool)
    (pending : records (key atom) = none) : Removable independent records (key atom) reason := by
  refine ⟨pending, rfl, ?_⟩
  intro target _ witness
  exact Bool.false_ne_true (witness.2.2.symm.trans witness.2.1)

private noncomputable def first (atom : Bool) : State independent :=
  remove independent (initial independent) (key atom) reason (removable _ atom rfl)

private theorem other_pending (atom : Bool) : (first atom).records (key (!atom)) = none :=
  insert_other independent (initial independent).records (key atom) (key (!atom)) _ (key_ne atom)

private noncomputable def both (atom : Bool) : State independent :=
  remove independent (first atom) (key (!atom)) reason (removable _ (!atom) (other_pending atom))

theorem removal_order_changes_ranks :
    (both false).records (key false) = some ⟨reason, 1⟩ ∧
      (both true).records (key false) = some ⟨reason, 2⟩ := by
  constructor
  · exact insert_preserves independent (first false).records (key true) ⟨reason, 2⟩ (other_pending false)
      (key false) ⟨reason, 1⟩ (insert_source independent (initial independent).records (key false) _)
  · exact insert_source independent (first true).records (key false) _

private theorem both_settled (atom : Bool) : Settled independent (both atom) := by
  intro source present i missing
  have pending := (mem_remaining independent (both atom).records source).mp present
  have reasonEq : i = reason := by
    rcases i with absent | singleton
    · rcases absent with absent | absent <;> cases absent
    · cases singleton
      rfl
  subst i
  have sourceEq : source = key (source.val.1 0) := by
    apply Subtype.ext
    apply Prod.ext
    · funext atom
      exact congrArg source.val.1 (Fin.eq_zero atom)
    · funext i
      rcases i with absent | singleton
      · rcases absent with absent | absent <;> cases absent
      · cases singleton
        exact missing
  have firstRecord : (both atom).records (key atom) = some ⟨reason, 1⟩ := by
    apply insert_preserves independent (first atom).records (key (!atom)) _ (other_pending atom)
    exact insert_source independent (initial independent).records (key atom) _
  have secondRecord : (both atom).records (key (!atom)) = some ⟨reason, 2⟩ :=
    insert_source independent (first atom).records (key (!atom)) _
  rw [sourceEq] at pending
  cases atom with
  | false =>
    change (both false).records (key true) = some ⟨reason, 2⟩ at secondRecord
    cases bits : source.val.1 0 with
    | false => rw [bits, firstRecord] at pending; cases pending
    | true => rw [bits, secondRecord] at pending; cases pending
  | true =>
    change (both true).records (key false) = some ⟨reason, 2⟩ at secondRecord
    cases bits : source.val.1 0 with
    | false => rw [bits, secondRecord] at pending; cases pending
    | true => rw [bits, firstRecord] at pending; cases pending

theorem removal_order_preserves_survivors :
    Settled independent (both false) ∧ Settled independent (both true) ∧
      remaining independent (both false).records = remaining independent (both true).records :=
  ⟨both_settled false, both_settled true,
    settled_agree independent _ _ (both_settled false) (both_settled true)⟩

end MinervaOrder.Intuitionistic.Finite.SerialExamples

/-- info: 'MinervaOrder.Intuitionistic.Finite.SerialExamples.initial_absence_is_unsettled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SerialExamples.initial_absence_is_unsettled

/-- info: 'MinervaOrder.Intuitionistic.Finite.SerialExamples.self_witness_cannot_be_removed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SerialExamples.self_witness_cannot_be_removed

/-- info: 'MinervaOrder.Intuitionistic.Finite.SerialExamples.waiting_requires_prior_removal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SerialExamples.waiting_requires_prior_removal

/-- info: 'MinervaOrder.Intuitionistic.Finite.SerialExamples.unused_atoms_need_no_removal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SerialExamples.unused_atoms_need_no_removal

/-- info: 'MinervaOrder.Intuitionistic.Finite.SerialExamples.removal_order_changes_ranks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SerialExamples.removal_order_changes_ranks

/-- info: 'MinervaOrder.Intuitionistic.Finite.SerialExamples.removal_order_preserves_survivors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.SerialExamples.removal_order_preserves_survivors
