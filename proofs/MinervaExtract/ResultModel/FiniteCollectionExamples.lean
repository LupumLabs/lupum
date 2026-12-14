import ResultModel.FiniteCollection
import MinervaOrder.FutureEvidenceFiniteRelationExamples

/-! Dependent exhaustive coverage and a capacity-sensitive duplicate control. -/

namespace MinervaExtract.ResultModel.FiniteCollection.Examples

open Aeneas Aeneas.Std Result CategoryTheory
open MinervaOrder.FiniteRelation
open MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples (Payload)

abbrev witnessRows (a : Bool) : List (Fin 3) := if a then [1, 2] else [0]

def payloadRows (y : Fin 3) : List Payload :=
  (List.finRange (y.val + 1)).map (Sigma.mk y)

theorem witness_covers (a : Bool) : Lists.Covers Examples.first.table a (witnessRows a) := by
  cases a <;> unfold Lists.Covers <;> decide

theorem payload_covers (y : Fin 3) : Lists.Covers Examples.second.table y (payloadRows y) := by
  intro p
  simp only [payloadRows, List.mem_map, Examples.second, decide_eq_true_eq]
  constructor
  · rintro ⟨value, _, rfl⟩
    rfl
  · intro same
    rcases p with ⟨witness, value⟩
    dsimp at same
    subst witness
    exact ⟨value, List.mem_finRange _, rfl⟩

theorem branch_collected (a : Bool) :
    ∃ result, pushAll (alloc.vec.Vec.new Payload)
      ((witnessRows a).flatMap payloadRows) = ok result ∧
      Lists.Covers Examples.branch.table a result.val := by
  apply pushAll_comp payloadRows (witness_covers a) (fun y _ => payload_covers y)
  cases a <;> norm_num [witnessRows, payloadRows] <;> scalar_tac

theorem branch_kernel {C : Type} [CategoryTheory.Category.{0} C] {c d : C}
    (a : Bool) (f : c ⟶ d) :
    ∃ result, pushAll (alloc.vec.Vec.new Payload)
      ((witnessRows a).flatMap payloadRows) = ok result ∧
      observe result =
        (MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples.branchPayload.map.app c a).app f := by
  obtain ⟨result, returned, covered⟩ := branch_collected a
  exact ⟨result, returned, ((covers_iff Examples.branch.table a result).mp covered).trans
    (Examples.branch_coverage a f)⟩

def substitutedRows (n : Fin 3) : List (Fin 3 × Payload) :=
  ((witnessRows (Examples.base n)).flatMap payloadRows).map (fun p => (n, p))

theorem substituted_covers (n : Fin 3) :
    Lists.Covers Examples.substituted.table n (substitutedRows n) := by
  have covered := Lists.covers_comp payloadRows (witness_covers (Examples.base n))
    (fun y _ => payload_covers y)
  rintro ⟨input, payload⟩
  rw [Examples.substituted_true]
  simp only [substitutedRows, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, same, rfl⟩
    exact ⟨same.symm, (Examples.branch_true _ p).mp ((covered p).mp hp)⟩
  · rintro ⟨rfl, valid⟩
    exact ⟨payload, (covered payload).mpr ((Examples.branch_true _ payload).mpr valid), rfl, rfl⟩

theorem substituted_collected (n : Fin 3) :
    ∃ result, pushAll (alloc.vec.Vec.new (Fin 3 × Payload)) (substitutedRows n) = ok result ∧
      Lists.Covers Examples.substituted.table n result.val := by
  have bound : (substitutedRows n).length ≤ Usize.max := by
    unfold substitutedRows
    simp only [List.length_map]
    cases Examples.base n <;> norm_num [witnessRows, payloadRows] <;> scalar_tac
  have returned := pushAll_bounded (alloc.vec.Vec.new (Fin 3 × Payload)) (substitutedRows n)
    (by simpa using bound)
  exact ⟨_, returned, pushAll_covers (substituted_covers n) returned⟩

theorem retained_branch (a : Bool) (state : Nat) :
    ∃ result, State.retain (E := Unit) (ok (.Ok a, state))
      (fun b s => pushAllState (E := Unit) (alloc.vec.Vec.new Payload)
        ((witnessRows b).flatMap payloadRows) s) =
        ok (.Ok ⟨a, .Ok result⟩, state) ∧
      Lists.Covers Examples.branch.table a result.val := by
  obtain ⟨result, returned, covered⟩ := branch_collected a
  refine ⟨result, ?_, covered⟩
  apply (State.retain_result _ _ _ _ _).mpr
  refine ⟨state, rfl, ?_⟩
  exact (pushAllState_returned _ _ state state result).mpr
    ⟨(pushAll_returned _ _ result).mp returned, rfl⟩

theorem dependent_witness_retained (y : Fin 3) (p : Fin (y.val + 1)) :
    (⟨y, p⟩ : Payload) ∈ Lists.retain (witnessRows true) (fun n => List.finRange (n.val + 1)) ↔
      y = 1 ∨ y = 2 := by
  rw [Lists.mem_retain]
  simp [witnessRows]

/-- Equal set observations cannot justify dropping repeated pushes at the size limit. -/
theorem duplicate_capacity :
    ∃ short full : alloc.vec.Vec Unit, observe short = observe full ∧
      (∃ next, pushAll short [()] = ok next) ∧
      pushAll full [()] = fail .maximumSizeExceeded := by
  let short : alloc.vec.Vec Unit := ⟨[()], by simp; scalar_tac⟩
  let full : alloc.vec.Vec Unit := ⟨List.replicate Usize.max (), by simp⟩
  refine ⟨short, full, ?_, ?_, ?_⟩
  · apply Finset.ext
    intro x
    have positive : 0 < Usize.max := by scalar_tac
    simp [observe, short, full, positive.ne']
  · exact ⟨_, pushAll_bounded short [()] (by simp [short]; scalar_tac)⟩
  · apply (pushAll_failed full [()] .maximumSizeExceeded).mpr
    simp [full]

end MinervaExtract.ResultModel.FiniteCollection.Examples

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.witnessRows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.witnessRows

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.payloadRows' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.payloadRows

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.witness_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.witness_covers

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.payload_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.payload_covers

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.branch_collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.branch_collected

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.branch_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.branch_kernel

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.substitutedRows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.substitutedRows

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.substituted_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.substituted_covers

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.substituted_collected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.substituted_collected

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.dependent_witness_retained' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.dependent_witness_retained

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.duplicate_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.duplicate_capacity

/-- info: 'MinervaExtract.ResultModel.FiniteCollection.Examples.retained_branch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.FiniteCollection.Examples.retained_branch
