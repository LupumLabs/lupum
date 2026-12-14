import DependentPayload.Collection
import DependentPayload.CollectionEncoding
import ResultModel.FiniteCollectionExamples

/-! Constructor-derived coverage of the actual collected dependent values. -/

namespace DependentPayload.Collection

open Aeneas Aeneas.Std Result
open dependent_payload.collection
open MinervaOrder.FiniteRelation
open MinervaExtract.ResultModel.FiniteCollection

open MinervaExtract.ResultModel.FiniteCollection.Examples

/-- Raw generated records acquire this evidence only through a formation proof. -/
def Checked (input : Input) (result : dependent_payload.collection.Collection) : Prop :=
  result.input = input ∧ result.values.val = rows input

theorem formed {input : Input} {capacity remaining after : Usize}
    {result : dependent_payload.collection.Collection}
    (returned : collect input capacity remaining = ok (.Ok result, after)) : Checked input result := by
  obtain ⟨_, _, rfl, _⟩ := (collect_success input capacity remaining after result).mp returned
  exact ⟨rfl, rfl⟩

theorem raw_empty_not_checked :
    ¬ Checked .One ⟨.One, alloc.vec.Vec.new Payload⟩ := by
  simp [Checked, rows, first, suffix]

theorem decode_rows (input : Input) :
    (rows input).map decode =
      (witnessRows (MinervaOrder.FiniteRelation.Examples.base (inputValue input))).flatMap payloadRows := by
  cases input <;> decide

def decoded (result : dependent_payload.collection.Collection) : List (Fin 3 × SemanticPayload) :=
  result.values.val.map (fun p => (inputValue result.input, decode p))

theorem checked_rows {input : Input} {result : dependent_payload.collection.Collection}
    (checked : Checked input result) :
    decoded result = substitutedRows (inputValue input) := by
  rcases checked with ⟨same, values⟩
  rw [decoded, same, values]
  unfold substitutedRows
  rw [← decode_rows, List.map_map]
  rfl

theorem checked_coverage {input : Input} {result : dependent_payload.collection.Collection}
    (checked : Checked input result) :
    Lists.Covers MinervaOrder.FiniteRelation.Examples.substituted.table (inputValue input) (decoded result) := by
  rw [checked_rows checked]
  exact substituted_covers _

theorem returned_coverage {input : Input} {capacity remaining after : Usize}
    {result : dependent_payload.collection.Collection}
    (returned : collect input capacity remaining = ok (.Ok result, after)) :
    Lists.Covers MinervaOrder.FiniteRelation.Examples.substituted.table (inputValue input) (decoded result) :=
  checked_coverage (formed returned)

open CategoryTheory MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.Examples
  (projection payloadProjection substitutedBranch substitutedInput)

theorem returned_kernel {C : Type} [Category.{0} C] {c d : C}
    {input : Input} {capacity remaining after : Usize}
    {result : dependent_payload.collection.Collection}
    (returned : collect input capacity remaining = ok (.Ok result, after)) (f : c ⟶ d)
    (p : (ReturnDisplay.BaseChange.obj (projection (C := C))
      (payloadProjection ≫ projection)).obj d) :
    p.val ∈ decoded result ↔
      p ∈ (substitutedBranch.map.app c (substitutedInput c (inputValue input))).app f := by
  exact (returned_coverage returned p.val).trans
    ((mem_row MinervaOrder.FiniteRelation.Examples.substituted.table
      (inputValue input) (p.val : Fin 3 × SemanticPayload)).symm.trans
      (MinervaOrder.FiniteRelation.Examples.substituted_coverage (inputValue input) f p))

theorem complete (input : Input) (capacity remaining : Usize)
    (space : (required input).val ≤ capacity.val)
    (work : (required input).val ≤ remaining.val) :
    ∃ result after, collect input capacity remaining = ok (.Ok result, after) ∧
      Checked input result ∧
      Lists.Covers MinervaOrder.FiniteRelation.Examples.substituted.table (inputValue input) (decoded result) ∧
      after.val = remaining.val - (required input).val := by
  let after : Usize := ⟨remaining.val - (required input).val, by have := remaining.hmax; omega⟩
  have returned := (collect_success input capacity remaining after ⟨input, vector input⟩).mpr
    ⟨space, work, rfl, rfl⟩
  exact ⟨_, after, returned, formed returned, returned_coverage returned, rfl⟩

theorem retained_exact {E : Type}
    (producer : MinervaExtract.ResultModel.State.Computation Input E Usize) (capacity : Usize) :
    MinervaExtract.ResultModel.State.retain producer
      (fun actual state => collect actual capacity state) =
      MinervaExtract.ResultModel.State.chain producer (fun actual state =>
        ok (.Ok ⟨actual, (model actual capacity state).1⟩,
          (model actual capacity state).2)) := by
  simp only [MinervaExtract.ResultModel.State.retain, collect_exact, bind_tc_ok]

theorem retained (input : Input) (capacity remaining : Usize) :
    MinervaExtract.ResultModel.State.retain (E := Unit) (ok (.Ok input, remaining))
      (fun actual state => collect actual capacity state) =
      ok (.Ok ⟨input, (model input capacity remaining).1⟩,
        (model input capacity remaining).2) := by
  simp [MinervaExtract.ResultModel.State.retain, MinervaExtract.ResultModel.State.chain_return, collect_exact]

end DependentPayload.Collection

/-- info: 'DependentPayload.Collection.Checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Checked

/-- info: 'DependentPayload.Collection.formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.formed

/-- info: 'DependentPayload.Collection.decode_rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.decode_rows

/-- info: 'DependentPayload.Collection.decoded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.decoded

/-- info: 'DependentPayload.Collection.checked_rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.checked_rows

/-- info: 'DependentPayload.Collection.checked_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.checked_coverage

/-- info: 'DependentPayload.Collection.returned_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.returned_coverage

/-- info: 'DependentPayload.Collection.returned_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.returned_kernel

/-- info: 'DependentPayload.Collection.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.complete

/-- info: 'DependentPayload.Collection.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.retained

/-- info: 'DependentPayload.Collection.raw_empty_not_checked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.raw_empty_not_checked

/-- info: 'DependentPayload.Collection.retained_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.retained_exact
