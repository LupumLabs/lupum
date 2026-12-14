import Minerva.Affect.DependentCode.AdmissionCompleteness

/-! Executable fixed-signature admission and exact refusal diagnostics. -/

namespace Minerva.Affect.DependentCode.AdmissionExamples

open Admission

private abbrev origin : Expr := .pack .ordinal .root (.field 0)
private abbrev ctx : Context := [⟨.ordinal, .root⟩, ⟨.bits, origin⟩]
private def formed : CtxOK ctx :=
  .append (.append .nil .root) (.pack .root (.field rfl .root))
private abbrev pair : Expr := .pair .tri .bool .root (.bit false)
private abbrev projection : Expr := .fst .tri .bool pair
private abbrev beta : EqPlan := .fstPair .tri .bool .root (.bit false)

private def inferredSort {expression : Expr} :
    Except Error (InferredOperation ctx expression) → Option JSort
  | .ok typed => some typed.1
  | .error _ => none

private def inferredSignature {plan : EqPlan} :
    Except Error (InferredEquality ctx plan) → Option (ReadSort × Expr × Expr)
  | .ok typed => some (typed.1, typed.2.1, typed.2.2.1)
  | .error _ => none

private def operationSort (expression : Expr) : Option JSort :=
  inferredSort (inferOperation formed expression)

private def equalitySignature (plan : EqPlan) : Option (ReadSort × Expr × Expr) :=
  inferredSignature (inferEquality formed plan)

/-- Every existing operation constructor admits its exact dependent judgment. -/
theorem all_operation_constructors :
    [Expr.root, .tri .two, .bit true, pair, projection, .snd .tri .bool pair,
      .field 1, .pack .bits origin (.field 1), .ordinalZero .root, .ordinalLast .root,
      .ordinalConst .two 1,
      .bitsFill origin (.bit true), .bitsPattern origin (.bit true) (.bit false),
      .convert .ordinal .root projection (.symm beta) (.field 0)].map operationSort =
    [some (.read .tri), some (.read .tri), some (.read .bool),
      some (.read (.pair .tri .bool)), some (.read .tri), some (.read .bool),
      some (.value .bits origin), some (.read (.packet .bits)),
      some (.value .ordinal .root), some (.value .ordinal .root), some (.value .ordinal (.tri .two)),
      some (.value .bits origin), some (.value .bits origin),
      some (.value .ordinal projection)] := by
  rfl

/-- Equality inference retains raw endpoints through symmetry and composition. -/
theorem all_equality_constructors :
    [EqPlan.refl .tri .root, beta, .symm beta,
      .trans .tri .root beta (.refl .tri .root)].map equalitySignature =
    [some (.tri, .root, .root), some (.tri, projection, .root),
      some (.tri, .root, projection), some (.tri, projection, .root)] := by
  rfl

theorem empty_and_dependent_prefixes_admitted :
    (∃ empty, checkContext [] = .ok empty) ∧
      (∃ prior, checkContext [⟨.ordinal, .root⟩] = .ok prior) ∧
      (∃ full, checkContext ctx = .ok full) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- A declaration cannot read its own field while its origin is being admitted. -/
theorem self_reference_refused_at_prefix :
    checkContext [⟨.ordinal, .root⟩, ⟨.bits, .pack .ordinal .root (.field 1)⟩] =
      .error ⟨[.contextOrigin 1, .packValue], .missingField 1 1⟩ := by
  rfl

private abbrev futureOrigin : Expr := .pack .ordinal .root (.field 1)
private abbrev futureContext : Context := [⟨.bits, futureOrigin⟩, ⟨.ordinal, .root⟩]

/-- Whole-context derivability does not bypass left-to-right prefix formation. -/
theorem forward_reference_refused_despite_whole_context_read :
    Nonempty (Has futureContext futureOrigin (.read (.packet .ordinal))) ∧
      checkContext futureContext =
        .error ⟨[.contextOrigin 0, .packValue], .missingField 1 0⟩ := by
  exact ⟨⟨.pack .root (.field rfl .root)⟩, rfl⟩

theorem malformed_context_origin_reports_sort :
    checkContext [⟨.ordinal, .bit false⟩] =
      .error ⟨[.contextOrigin 0], .hasMismatch (.read .tri) (.read .bool)⟩ := by
  rfl

theorem missing_field_reports_absolute_level_and_width :
    inferOperation formed (.field 2) = .error ⟨[], .missingField 2 2⟩ ∧
      inferOperation formed (.field 99) = .error ⟨[], .missingField 99 2⟩ := by
  exact ⟨rfl, rfl⟩

/-- The outermost failing child is reported first, with the full annotation. -/
theorem nested_pair_annotation_refused :
    inferOperation formed
      (.pack .ordinal .root (.ordinalZero (.fst .tri .bool (.pair .tri .bool (.bit true) .root)))) =
      .error ⟨[.packValue, .ordinalZeroOrigin, .fstOperand, .pairLeft],
        .hasMismatch (.read .tri) (.read .bool)⟩ := by
  rfl

theorem left_to_right_failure_order :
    inferOperation formed (.pair .tri .bool (.field 99) (.field 98)) =
      .error ⟨[.pairLeft], .missingField 99 2⟩ := by
  rfl

theorem in_range_field_has_exact_family :
    checkHas formed (.field 0) (.value .bits origin) =
      .error ⟨[], .hasMismatch (.value .bits origin) (.value .ordinal .root)⟩ := by
  rfl

/-- A proved projection equality does not silently erase origin syntax. -/
theorem equal_origins_require_explicit_conversion :
    checkHas formed (.field 0) (.value .ordinal projection) =
      .error ⟨[], .hasMismatch (.value .ordinal projection) (.value .ordinal .root)⟩ ∧
      (∃ typed, checkHas formed
        (.convert .ordinal .root projection (.symm beta) (.field 0))
        (.value .ordinal projection) = .ok typed) := by
  exact ⟨rfl, ⟨_, rfl⟩⟩

theorem alternative_equality_plans_admitted :
    equalitySignature beta = some (.tri, projection, .root) ∧
      equalitySignature (.symm (.symm beta)) = some (.tri, projection, .root) := by
  exact ⟨rfl, rfl⟩

theorem equality_indices_checked_separately :
    checkEq formed (.refl .tri .root) .bool .root .root =
      .error ⟨[], .equalitySortMismatch .bool .tri⟩ ∧
      checkEq formed (.refl .tri .root) .tri (.tri .zero) .root =
        .error ⟨[], .leftEndpointMismatch (.tri .zero) .root⟩ ∧
      checkEq formed (.refl .tri .root) .tri .root (.tri .zero) =
        .error ⟨[], .rightEndpointMismatch (.tri .zero) .root⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem conversion_checks_supplied_plan_endpoints :
    inferOperation formed (.convert .ordinal .root (.tri .zero) (.refl .tri .root) (.field 0)) =
      .error ⟨[.convertPlan], .rightEndpointMismatch (.tri .zero) .root⟩ := by
  rfl

theorem transitivity_checks_raw_middle :
    inferEquality formed (.trans .tri (.tri .zero) (.refl .tri .root) (.refl .tri .root)) =
      .error ⟨[.transFirst], .rightEndpointMismatch (.tri .zero) .root⟩ ∧
      inferEquality formed (.trans .tri .root (.refl .tri .root) (.refl .tri (.tri .zero))) =
        .error ⟨[.transSecond], .leftEndpointMismatch .root (.tri .zero)⟩ := by
  exact ⟨rfl, rfl⟩

theorem equality_child_error_path :
    inferEquality formed (.symm (.fstPair .tri .bool .root (.field 99))) =
      .error ⟨[.symmPlan, .fstPairRight], .missingField 99 2⟩ := by
  rfl

/-- A computed diagnostic also excludes every derivation at the requested indices. -/
theorem malformed_value_has_no_formation :
    ¬ Nonempty (Has ctx (.bit true) (.value .bits origin)) := by
  apply (checkHas_refusal_iff formed (.bit true) (.value .bits origin)).mp
  exact ⟨⟨[], .hasMismatch (.value .bits origin) (.read .bool)⟩, rfl⟩

end Minerva.Affect.DependentCode.AdmissionExamples

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.all_operation_constructors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.all_operation_constructors

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.all_equality_constructors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.all_equality_constructors

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.empty_and_dependent_prefixes_admitted' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.empty_and_dependent_prefixes_admitted

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.self_reference_refused_at_prefix' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.self_reference_refused_at_prefix

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.forward_reference_refused_despite_whole_context_read' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.forward_reference_refused_despite_whole_context_read

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.malformed_context_origin_reports_sort' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.malformed_context_origin_reports_sort

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.missing_field_reports_absolute_level_and_width' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.missing_field_reports_absolute_level_and_width

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.nested_pair_annotation_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.nested_pair_annotation_refused

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.left_to_right_failure_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.left_to_right_failure_order

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.in_range_field_has_exact_family' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.in_range_field_has_exact_family

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.equal_origins_require_explicit_conversion' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.equal_origins_require_explicit_conversion

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.alternative_equality_plans_admitted' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.alternative_equality_plans_admitted

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.equality_indices_checked_separately' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.equality_indices_checked_separately

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.conversion_checks_supplied_plan_endpoints' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.conversion_checks_supplied_plan_endpoints

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.transitivity_checks_raw_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.transitivity_checks_raw_middle

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.equality_child_error_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.equality_child_error_path

/-- info: 'Minerva.Affect.DependentCode.AdmissionExamples.malformed_value_has_no_formation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.AdmissionExamples.malformed_value_has_no_formation
