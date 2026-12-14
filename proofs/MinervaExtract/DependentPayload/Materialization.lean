import DependentPayload.Native
import MinervaOrder.FutureEvidenceCallableTransform

namespace DependentPayload.Materialization

open Aeneas Aeneas.Std dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Polynomial
open MinervaOrder.FutureEvidence.Polynomial.Coefficients

def contents (clauses : List Clause) : List (List Std.Usize) :=
  clauses.map fun clause => clause.atoms.val

def product (left right : List (List Std.Usize)) : List (List Std.Usize) :=
  left.flatMap fun clause => right.map (clause ++ ·)

def output (index : Index) (payload : Payload) : List (List Std.Usize) :=
  contents index.lower.clauses.val ++
    product (contents index.extension.clauses.val) (contents payload.input.clauses.val)

def atomCount (clauses : List Clause) : ℕ :=
  ((contents clauses).map List.length).sum

private theorem product_length (left right : List (List Std.Usize)) :
    (product left right).length = left.length * right.length := by
  simp [product]

private theorem prefix_atomCount (clause : List Std.Usize) (right : List (List Std.Usize)) :
    ((right.map (clause ++ ·)).map List.length).sum =
      right.length * clause.length + (right.map List.length).sum := by
  induction right with
  | nil => simp
  | cons other rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_append]
    rw [ih]
    rw [Nat.add_mul]
    omega

private theorem product_atomCount (left right : List (List Std.Usize)) :
    ((product left right).map List.length).sum =
      right.length * (left.map List.length).sum +
        left.length * (right.map List.length).sum := by
  induction left with
  | nil => simp [product]
  | cons clause rest ih =>
    change ((right.map (clause ++ ·) ++ product rest right).map List.length).sum = _
    rw [List.map_append, List.sum_append, prefix_atomCount, ih]
    simp [Nat.mul_add, Nat.add_mul]
    omega

theorem output_length (index : Index) (payload : Payload) :
    (output index payload).length = index.lower.clauses.val.length +
      index.extension.clauses.val.length * payload.input.clauses.val.length := by
  simp [output, product_length, contents]

theorem output_atomCount (index : Index) (payload : Payload) :
    ((output index payload).map List.length).sum = atomCount index.lower.clauses.val +
      payload.input.clauses.val.length * atomCount index.extension.clauses.val +
        index.extension.clauses.val.length * atomCount payload.input.clauses.val := by
  simp [output, List.map_append, List.sum_append, product_atomCount, atomCount, contents,
    Nat.add_assoc]

structure Fits (index : Index) (payload : Payload) : Prop where
  clauses : index.lower.clauses.val.length +
    index.extension.clauses.val.length * payload.input.clauses.val.length ≤ Std.Usize.max
  pairs : ∀ left ∈ index.extension.clauses.val, ∀ right ∈ payload.input.clauses.val,
    left.atoms.val.length + right.atoms.val.length ≤ Std.Usize.max

private theorem output_bounded {index : Index} {payload : Payload} (fits : Fits index payload) :
    ∀ atoms ∈ output index payload, atoms.length ≤ Std.Usize.max := by
  intro atoms member
  simp only [output, contents, product, List.mem_append, List.mem_map,
    List.mem_flatMap] at member
  rcases member with ⟨clause, _, rfl⟩ | ⟨left, ⟨l, hl, rfl⟩, right, ⟨r, hr, rfl⟩, rfl⟩
  · exact clause.atoms.property
  · simpa using fits.pairs l hl r hr

def region (index : Index) (payload : Payload) (fits : Fits index payload) : Region where
  clauses := ⟨(output index payload).pmap
    (fun atoms bound => (⟨⟨atoms, bound⟩⟩ : Clause)) (output_bounded fits), by
      simpa only [List.length_pmap, output_length] using fits.clauses⟩

theorem region_contents (index : Index) (payload : Payload) (fits : Fits index payload) :
    contents (region index payload fits).clauses.val = output index payload := by
  unfold region contents
  rw [List.map_pmap]
  simp [List.pmap_eq_map]

theorem region_length (index : Index) (payload : Payload) (fits : Fits index payload) :
    (region index payload fits).clauses.val.length = index.lower.clauses.val.length +
      index.extension.clauses.val.length * payload.input.clauses.val.length := by
  simpa only [contents, List.length_map] using
    (congrArg List.length (region_contents index payload fits)).trans (output_length index payload)

theorem region_atomCount (index : Index) (payload : Payload) (fits : Fits index payload) :
    atomCount (region index payload fits).clauses.val = atomCount index.lower.clauses.val +
      payload.input.clauses.val.length * atomCount index.extension.clauses.val +
        index.extension.clauses.val.length * atomCount payload.input.clauses.val := by
  rw [atomCount, region_contents, output_atomCount]

private theorem regionWork_counts (clauses : List Clause) :
    regionWork clauses = clauses.length + atomCount clauses := by
  induction clauses with
  | nil => rfl
  | cons clause rest ih =>
    change 1 + clause.atoms.val.length + regionWork rest =
      rest.length + 1 + (clause.atoms.val.length + atomCount rest)
    rw [ih]
    omega

theorem region_work (index : Index) (payload : Payload) (fits : Fits index payload) :
    regionWork (region index payload fits).clauses.val =
      index.lower.clauses.val.length +
        index.extension.clauses.val.length * payload.input.clauses.val.length +
        atomCount index.lower.clauses.val +
        payload.input.clauses.val.length * atomCount index.extension.clauses.val +
        index.extension.clauses.val.length * atomCount payload.input.clauses.val := by
  rw [regionWork_counts, region_length, region_atomCount]
  omega

theorem region_valid {size : ℕ} {index : Index} {payload : Payload}
    (valid : ValidInputs size index payload) (fits : Fits index payload) :
    ValidRegion size (region index payload fits).clauses.val := by
  intro clause member atom present
  have hc : clause.atoms.val ∈ output index payload := by
    rw [← region_contents index payload fits]
    exact List.mem_map.mpr ⟨clause, member, rfl⟩
  simp only [output, contents, product, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with ⟨c, hc, same⟩ | ⟨left, ⟨l, hl, rfl⟩, right, ⟨r, hr, rfl⟩, same⟩
  · rw [← same] at present
    exact valid.lower c hc atom present
  · rw [← same, List.mem_append] at present
    exact present.elim (valid.extension l hl atom) (valid.input r hr atom)

private theorem product_value (world : List Bool) (left right : List (List Std.Usize)) :
    (product left right).any (clauseValue world) =
      (left.any (clauseValue world) && right.any (clauseValue world)) := by
  simp only [product, List.any_flatMap, List.any_map, Function.comp_def,
    clauseValue, List.all_append, ← List.and_any_distrib_left, ← List.and_any_distrib_right]
  rfl

theorem region_value (world : List Bool) (index : Index) (payload : Payload)
    (fits : Fits index payload) :
    regionValue world (region index payload fits).clauses.val =
      (regionValue world index.lower.clauses.val ||
        regionValue world index.extension.clauses.val && regionValue world payload.input.clauses.val) := by
  have eq (clauses : List Clause) : regionValue world clauses =
      (contents clauses).any (clauseValue world) := by
    simp [contents, regionValue, Function.comp_def]
  simp only [eq, region_contents, output, List.any_append, product_value]

private theorem regionFormula_sized {size : ℕ} (world : List Bool) (length : world.length = size)
    (input : Fin 0 → Bool) (clauses : List Clause) (valid : ValidRegion size clauses) :
    (regionFormula size clauses valid).eval
      (fun i => world[i.val]'(by omega)) input = regionValue world clauses := by
  subst size
  exact regionFormula_eval world clauses valid input

private theorem regionFormula_fixed {size : ℕ} (fixed : Fin size → Bool)
    (input : Fin 0 → Bool) (clauses : List Clause) (valid : ValidRegion size clauses) :
    (regionFormula size clauses valid).eval fixed input = regionValue (List.ofFn fixed) clauses := by
  simpa only [List.getElem_ofFn] using
    regionFormula_sized (List.ofFn fixed) List.length_ofFn input clauses valid

universe u

variable {Atom : Type u} [DecidableEq Atom] {root target : Finset Atom}

theorem region_native {size : ℕ} {index : Index} {payload : Payload}
    (valid : ValidInputs size index payload) (fits : Fits index payload)
    (layout : Layout Atom size 0 root) :
    (regionFormula size (region index payload fits).clauses.val (region_valid valid fits)).native layout =
      NativeCallable.apply ((indexFormula valid).native layout)
        ((regionFormula size payload.input.clauses.val valid.input).native layout) := by
  classical
  apply Behavior.ext
  intro endpoint f
  ext b
  have unique : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  rw [NativeCallable.mem_apply]
  change (PUnit.unit ∈ (Formula.native _ layout).app f) ↔
    (PUnit.unit ∈ (Formula.native _ layout).app f ∨
      PUnit.unit ∈ (Formula.native _ layout).app f ∧
        PUnit.unit ∈ (Formula.native _ layout).app f)
  rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _]
  rw [Formula.mem_native, Formula.mem_native, Formula.mem_native, Formula.mem_native]
  change (regionFormula size (region index payload fits).clauses.val _).eval _ _ = true ↔
    (regionFormula size index.lower.clauses.val _).eval _ _ = true ∨
      ((regionFormula size index.lower.clauses.val _).eval _ _ ||
        (regionFormula size index.extension.clauses.val _).eval _ _) = true ∧
        (regionFormula size payload.input.clauses.val _).eval _ _ = true
  simp only [regionFormula_fixed, region_value, Bool.or_eq_true, Bool.and_eq_true]
  tauto

theorem region_native_restrict {size : ℕ} {index : Index} {payload : Payload}
    (valid : ValidInputs size index payload) (fits : Fits index payload)
    (layout : Layout Atom size 0 root) (scope : root ⟶ target) :
    ((regionFormula size (region index payload fits).clauses.val
      (region_valid valid fits)).native layout).restrict scope =
      NativeCallable.apply (((indexFormula valid).native layout).restrict scope)
        (((regionFormula size payload.input.clauses.val valid.input).native layout).restrict scope) := by
  rw [region_native, NativeCallable.apply_restrict]

def transform (index : Index) (payload : Payload) (fits : Fits index payload) : Payload where
  input := region index payload fits
  bits := ⟨payload.bits.val.map Bool.not, by simpa using payload.bits.property⟩

theorem transform_bits (index : Index) (payload : Payload) (fits : Fits index payload) :
    (transform index payload fits).bits.val = payload.bits.val.map Bool.not := rfl

theorem transform_length (index : Index) (payload : Payload) (fits : Fits index payload) :
    (transform index payload fits).bits.val.length = payload.bits.val.length := List.length_map _

theorem transform_valid {size : ℕ} {index : Index} {payload : Payload}
    (valid : ValidInputs size index payload) (fits : Fits index payload) :
    ValidInputs size index (transform index payload fits) :=
  ⟨valid.lower, valid.extension, region_valid valid fits⟩

theorem transform_fields {size : ℕ} {index : Index} {payload : Payload}
    (valid : ValidInputs size index payload) (fits : Fits index payload)
    (layout : Layout Atom size 0 root) (scope : root ⟶ target)
    (source : NativeCallable.Payload (((indexFormula valid).native layout).restrict scope))
    (input : source.input =
      ((regionFormula size payload.input.clauses.val valid.input).native layout).restrict scope)
    (bits : source.bits = payload.bits.val) :
    ((regionFormula size (transform index payload fits).input.clauses.val
      (transform_valid valid fits).input).native layout).restrict scope = source.transform.input ∧
        (transform index payload fits).bits.val = source.transform.bits := by
  constructor
  · rw [NativeCallable.Payload.transform_input, input]
    exact region_native_restrict valid fits layout scope
  · rw [NativeCallable.Payload.transform_bits, bits]
    rfl

end DependentPayload.Materialization

/-- info: 'DependentPayload.Materialization.region' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region

/-- info: 'DependentPayload.Materialization.transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.transform

/-- info: 'DependentPayload.Materialization.output_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.output_length

/-- info: 'DependentPayload.Materialization.output_atomCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.output_atomCount

/-- info: 'DependentPayload.Materialization.region_contents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_contents

/-- info: 'DependentPayload.Materialization.region_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_length

/-- info: 'DependentPayload.Materialization.region_atomCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_atomCount

/-- info: 'DependentPayload.Materialization.region_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_work

/-- info: 'DependentPayload.Materialization.region_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_valid

/-- info: 'DependentPayload.Materialization.region_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_value

/-- info: 'DependentPayload.Materialization.region_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_native

/-- info: 'DependentPayload.Materialization.region_native_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.region_native_restrict

/-- info: 'DependentPayload.Materialization.transform_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.transform_bits

/-- info: 'DependentPayload.Materialization.transform_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.transform_length

/-- info: 'DependentPayload.Materialization.transform_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.transform_valid

/-- info: 'DependentPayload.Materialization.transform_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Materialization.transform_fields
