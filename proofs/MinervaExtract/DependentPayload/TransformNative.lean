import DependentPayload.TransformOutput

namespace DependentPayload.Transform

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Polynomial
open MinervaOrder.FutureEvidence.Polynomial.Coefficients

universe u
variable {Atom : Type u} [DecidableEq Atom]
variable {root target : Finset Atom}

private theorem contents_injective : Function.Injective Materialization.contents := by
  apply List.map_injective_iff.mpr
  intro left right equal
  cases left with
  | mk left =>
    cases right with
    | mk right =>
      have same : left = right := Subtype.ext equal
      cases same
      rfl

private theorem region_ext {left right : Region}
    (same : Materialization.contents left.clauses.val = Materialization.contents right.clauses.val) :
    left = right := by
  cases left with
  | mk left =>
    cases right with
    | mk right =>
      have same : left = right := Subtype.ext (contents_injective same)
      cases same
      rfl

def returnedFits {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest)) :
    Materialization.Fits source.index source.payload where
  clauses := by
    rw [← Materialization.output_length, ← returned_clauses returned, ← decodedRegion_contents]
    simpa only [Materialization.contents, List.length_map] using (decodedRegion value).clauses.property
  pairs := by
    intro left hl right hr
    have member : left.atoms.val ++ right.atoms.val ∈ Materialization.output source.index source.payload := by
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨left.atoms.val, List.mem_map.mpr ⟨left, hl, rfl⟩, ?_⟩
      exact List.mem_map.mpr ⟨right.atoms.val, List.mem_map.mpr ⟨right, hr, rfl⟩, rfl⟩
    rw [← returned_clauses returned] at member
    simpa only [List.length_append] using decodedClauses_bounded value _ member

theorem returned_region {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest)) :
    decodedRegion value = Materialization.region source.index source.payload (returnedFits returned) := by
  apply region_ext
  rw [decodedRegion_contents, Materialization.region_contents, returned_clauses returned]

def returnedValid {size : ℕ} {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (valid : ValidInputs size source.index source.payload)
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest)) :
    ValidRegion size (decodedRegion value).clauses.val := by
  rw [returned_region returned]
  exact Materialization.region_valid valid (returnedFits returned)

theorem returned_native {size : ℕ} {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (valid : ValidInputs size source.index source.payload)
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest))
    (layout : Layout Atom size 0 root) (scope : root ⟶ target) :
    ((regionFormula size (decodedRegion value).clauses.val (returnedValid valid returned)).native layout).restrict scope =
      NativeCallable.apply (((indexFormula valid).native layout).restrict scope)
        (((regionFormula size source.payload.input.clauses.val valid.input).native layout).restrict scope) := by
  have bridge (decoded : Region) (hv : ValidRegion size decoded.clauses.val)
      (same : decoded = Materialization.region source.index source.payload (returnedFits returned)) :
      ((regionFormula size decoded.clauses.val hv).native layout).restrict scope =
        NativeCallable.apply (((indexFormula valid).native layout).restrict scope)
          (((regionFormula size source.payload.input.clauses.val valid.input).native layout).restrict scope) := by
    subst decoded
    exact Materialization.region_native_restrict valid (returnedFits returned) layout scope
  exact bridge _ _ (returned_region returned)

theorem returned_transform {size : ℕ} {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (valid : ValidInputs size source.index source.payload)
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest))
    (layout : Layout Atom size 0 root) (scope : root ⟶ target)
    (original : NativeCallable.Payload (((indexFormula valid).native layout).restrict scope))
    (input : original.input =
      ((regionFormula size source.payload.input.clauses.val valid.input).native layout).restrict scope)
    (originalBits : original.bits = source.payload.bits.val) :
    ((regionFormula size (decodedRegion value).clauses.val (returnedValid valid returned)).native layout).restrict scope =
      original.transform.input ∧ value.bits.val.take value.written.bits.val = original.transform.bits := by
  constructor
  · rw [returned_native valid returned layout scope, NativeCallable.Payload.transform_input, input]
  · rw [returned_bits returned, NativeCallable.Payload.transform_bits, originalBits]

theorem packed_transform {world : Slice Bool} {index : Index} {payload : Payload}
    {packBudget packRest : Std.Usize} {source : Record}
    {ends atoms : Slice Std.Usize} {bits : Slice Bool} {remaining rest : Std.Usize}
    {value : transform.Transformed} {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (packed : dependent_payload.pack world index payload packBudget = ok (.Ok source, packRest))
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest))
    (layout : Layout Atom world.val.length 0 root) (scope : root ⟶ target)
    (agrees : WorldAgrees world layout target) :
    ((regionFormula world.val.length (decodedRegion value).clauses.val
      (returnedValid (returnedNames packed) returned)).native layout).restrict scope =
      (returnedRecord packed layout scope agrees).decode.transform.input ∧
        value.bits.val.take value.written.bits.val = (returnedRecord packed layout scope agrees).decode.transform.bits := by
  obtain ⟨_, _, tag, _, eq⟩ := returned_contract packed
  subst source
  exact returned_transform (returnedNames packed) returned layout scope
    (returnedRecord packed layout scope agrees).decode
    (returnedRecord_input packed layout scope agrees) (returnedRecord_bits packed layout scope agrees)

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.returned_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_region

/-- info: 'DependentPayload.Transform.returned_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_native

/-- info: 'DependentPayload.Transform.returned_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_transform

/-- info: 'DependentPayload.Transform.packed_transform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.packed_transform

/-- info: 'DependentPayload.Transform.returnedFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returnedFits

/-- info: 'DependentPayload.Transform.returnedValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returnedValid
