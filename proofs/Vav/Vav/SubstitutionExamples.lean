import Vav.SubstitutionConstruction

namespace Vav.SubstitutionExamples

open Aeneas Aeneas.Std Result vav_core Indexed

private def condition : Term 2 := .branch (.param 0) (.param 1) (.param 1)

private def replacement : Term 1 := .branch (.param 0) (.lit true) (.lit false)

private def substitution : Substitution 1 1 := fun _ => replacement

private def output : core.Term :=
  let replacement := core.Term.Choose (.Parameter 1#usize) (.Literal true) (.Literal false)
  .Choose (.Parameter 0#usize) replacement replacement

private theorem output_encodes : Encodes output (condition.substitute substitution.lift) :=
  .conditional (.parameter 0#usize (by decide))
    (.conditional (.parameter 1#usize (by decide)) (.literal true) (.literal false))
    (.conditional (.parameter 1#usize (by decide)) (.literal true) (.literal false))

private def sourceTarget : core.Term :=
  .Choose (.Parameter 0#usize) (.Parameter 1#usize) (.Parameter 1#usize)

private def replacementTarget : core.Term :=
  .Choose (.Parameter 0#usize) (.Literal true) (.Literal false)

private def replacements : Slice term.Term :=
  ⟨[⟨1#usize, replacementTarget⟩], by change 1 ≤ Usize.max; scalar_tac⟩

private theorem source_encodes : Encodes sourceTarget condition :=
  .conditional (.parameter 0#usize (by decide)) (.parameter 1#usize (by decide))
    (.parameter 1#usize (by decide))

private theorem replacements_encode : SubstitutionExecution.Replacements substitution replacements := by
  refine ⟨rfl, ?_⟩
  intro slot
  have zero : slot = 0 := Fin.ext (by have := slot.isLt; omega)
  subst slot
  exact ⟨⟨1#usize, replacementTarget⟩, rfl, rfl,
    .conditional (.parameter 0#usize (by decide)) (.literal true) (.literal false)⟩

/-- The extracted passes count both lifted copies, not just the original replacement. -/
theorem machine_duplicated_preflight :
    ∃ sizes, vav_core.substitution.measure_replacements replacements = ok (.Ok sizes) ∧
      vav_core.substitution.measure_substituted sourceTarget (alloc.vec.Vec.deref sizes) =
        ok (.Ok ⟨10#usize, 3#usize, 128#usize⟩) := by
  obtain ⟨sizes, size, measured, outputMeasured, exactSize⟩ :=
    SubstitutionPreflight.preflight source_encodes substitution replacements replacements_encode
      (by intro slot; change 4 ≤ 193 ∧ 2 ≤ 32 ∧ 52 ≤ 262144; decide)
      (by change 10 ≤ 193 ∧ 3 ≤ 32 ∧ 128 ≤ 262144; decide)
  have nodes : size.nodes.val = 10 := exactSize.nodes
  have depth : size.depth.val = 3 := exactSize.depth
  have bytes : size.bytes.val = 128 := exactSize.bytes
  have exactOutput : size = ⟨10#usize, 3#usize, 128#usize⟩ := by
    cases size
    congr <;> apply UScalar.eq_of_val_eq <;> scalar_tac
  exact ⟨sizes, measured, by simpa only [exactOutput] using outputMeasured⟩

/-- Individually bounded inputs do not bound the substituted output. -/
theorem duplicated_growth :
    condition.measure.nodes = 4 ∧ condition.measure.depth = 2 ∧
      replacement.measure.nodes = 4 ∧ replacement.measure.depth = 2 ∧
      targetNodes output = 10 ∧ targetDepth output = 3 := by decide

theorem exact_budget_boundary :
    (targetNodes output ≤ 10 ∧ targetDepth output ≤ 3) ∧
      ¬ (targetNodes output ≤ 9 ∧ targetDepth output ≤ 3) ∧
      ¬ (targetNodes output ≤ 10 ∧ targetDepth output ≤ 2) := by decide

theorem preflight_exact (nodesBound depthBound : Nat) :
    (targetNodes output ≤ nodesBound ∧ targetDepth output ≤ depthBound) ↔
      (10 ≤ nodesBound ∧ 3 ≤ depthBound) :=
  lifted_output_bounds_iff substitution condition output output_encodes nodesBound depthBound

private theorem output_byte_length : (targetCanonicalBytes output).length = 128 := by
  rw [output_encodes.encodingBytes_eq]
  rfl

/-- Actual emission includes both lifted copies and returns exactly 128 bytes. -/
theorem machine_duplicated_emission :
    ∃ bytes, vav_core.substitution.emit output (alloc.vec.Vec.with_capacity U8 128#usize) =
      ok bytes ∧ bytes.val = targetCanonicalBytes output ∧ bytes.val.length = 128 ∧
      check.validate output 2#usize 2#usize (alloc.vec.Vec.deref bytes) = ok (.Ok ()) := by
  obtain ⟨bytes, emitted, canonical, accepted⟩ := SubstitutionEmission.emit_validated output
    2#usize (by rw [output_byte_length]; decide)
  exact ⟨bytes, emitted, canonical, by rw [canonical, output_byte_length], accepted⟩

/-- The public owner constructor retains the lengths and both lifted copies. -/
theorem machine_duplicated_assignment (lengths : assignment.Lengths) :
    let original : assignment.Declaration :=
      ⟨⟨⟨2#usize, sourceTarget⟩,
        ⟨targetCanonicalBytes sourceTarget, by change 64 ≤ Usize.max; scalar_tac⟩⟩,
        1#usize, lengths⟩
    ∃ packet scope declaration,
      substitute_assignment original 1#usize replacements = ok (.Ok packet) ∧
      declaration_quoted_assignment packet = ok declaration ∧
      AssignmentRealization.Realizes packet.condition.source.body scope declaration ∧
      declaration.«parameters» = 1#usize ∧ declaration.lengths = lengths ∧
      packet.condition.bytes.val = targetCanonicalBytes output ∧
      packet.condition.bytes.val.length = 128 := by
  intro original
  obtain ⟨packet, scope, declaration, returned, canonical, view, realized, parameters,
    retained, encoded⟩ := SubstitutionConstruction.assignment original condition source_encodes
      rfl (by decide) 1#usize (by decide) substitution replacements replacements_encode
      (by intro slot; change 4 ≤ 193 ∧ 2 ≤ 32 ∧ 52 ≤ 262144; decide)
      (by change 10 ≤ 193 ∧ 3 ≤ 32 ∧ 128 ≤ 262144; decide)
  have sameView : declaration =
      ⟨⟨packet.condition.term, alloc.vec.Vec.deref packet.condition.bytes⟩,
        packet.«parameters», packet.lengths⟩ := by
    simpa only [declaration_quoted_assignment, assignment.Quotation.declaration,
      encoding.Quotation.checked_bytes, bind_tc_ok, Result.ok.injEq] using view.symm
  have body : declaration.condition.term.body = packet.condition.term.body := by rw [sameView]
  have exactBytes : packet.condition.bytes.val = targetCanonicalBytes output := by
    rw [canonical, ← body, encoded.canonicalBytes_eq]
    exact output_encodes.canonicalBytes_eq.symm
  exact ⟨packet, scope, declaration, returned, view, realized, parameters, retained,
    exactBytes, by rw [exactBytes, output_byte_length]⟩

/-- Lifting both duplicated replacements contributes fourteen bytes beyond their original costs. -/
theorem duplicated_encoding_growth :
    condition.encodingBytes = 64 ∧ replacement.encodingBytes = 45 ∧
      replacement.parameterOccurrences = 1 ∧
      condition.encodingBytesWith (Fin.cases 13 (fun slot => (substitution slot).encodingBytes)) =
        114 ∧
      (targetCanonicalBytes output).length = 128 := by
  rw [output_byte_length]
  decide

theorem exact_byte_boundary :
    (targetCanonicalBytes output).length ≤ 128 ∧
      ¬ (targetCanonicalBytes output).length ≤ 127 := by
  rw [output_byte_length]
  decide

private def outputBytes : Slice U8 :=
  ⟨targetCanonicalBytes output, by rw [output_byte_length]; scalar_tac⟩

theorem preflight_all_budgets (nodesBound depthBound bytesBound : Nat) :
    (targetNodes output ≤ nodesBound ∧ targetDepth output ≤ depthBound ∧
      outputBytes.length ≤ bytesBound) ↔
      (10 ≤ nodesBound ∧ 3 ≤ depthBound ∧ 128 ≤ bytesBound) :=
  lifted_output_budgets_iff substitution condition output output_encodes outputBytes rfl
    nodesBound depthBound bytesBound

theorem literal_and_slot_bytes :
    (Term.lit true : Term 0).canonicalBytes.length = 10 ∧
      (Term.lit false : Term 0).canonicalBytes.length = 11 ∧
      (Term.param 0 : Term 8).canonicalBytes.length = 13 ∧
      (Term.param 1 : Term 8).canonicalBytes.length = 20 ∧
      (Term.param 7 : Term 8).canonicalBytes.length = 62 ∧
      ((Term.param 6 : Term 7).substitute (fun slot => .param slot.succ)).canonicalBytes.length =
        62 := by
  simp only [canonicalBytes_length]
  decide

theorem constant_substitution_bytes :
    let constants : Substitution 2 0 := Fin.cases (.lit true) (fun _ => .lit false)
    let original : Term 3 := .branch (.param 0) (.param 1) (.param 2)
    (original.substitute constants.lift).canonicalBytes.length = 45 := by decide

theorem zero_parameter_bytes (target : Nat) (term : Term 1) :
    (term.substitute (Substitution.lift (fun slot : Fin 0 => slot.elim0) :
      Substitution 1 (target + 1))).encodingBytes = term.encodingBytes := by
  rw [encodingBytes_lifted_substitute]
  apply congrArg (fun weights => term.encodingBytesWith weights)
  funext slot
  exact Fin.cases rfl (fun tail => tail.elim0) slot

theorem duplicated_source_meaning (value witness : Bool) :
    sourceMeaning (quoteTarget output) (Env.numbered (arity := 2) (witness, value, ())) =
      eval condition (witness, substitution.inputs (value, ())) :=
  quoted_lifted_meaning substitution condition output output_encodes (value, ()) witness

/-- A witness-only condition needs no replacement, even when the target scope grows. -/
theorem zero_parameter_measure (target : Nat) (term : Term 1) :
    (term.substitute (Substitution.lift (fun slot : Fin 0 => slot.elim0) :
      Substitution 1 (target + 1))).measure = term.measure := by
  rw [measure_lifted_substitute]
  have weights : (Fin.cases Size.leaf (fun slot : Fin 0 =>
      ((slot.elim0 : Term target).measure))) = (fun _ : Fin 1 => Size.leaf) := by
    funext slot
    exact Fin.cases rfl (fun tail => tail.elim0) slot
  rw [weights]
  rfl

theorem quoted_checked_output (bytes : Slice U8)
    (accepted : check.validate output 2#usize 2#usize bytes = ok (.Ok ())) :
    (CheckedLowering.ofQuotedTarget ⟨2, by decide⟩ output 2#usize bytes
      output_encodes.inScope accepted).indexed = condition.substitute substitution.lift :=
  CheckedLowering.ofQuotedTarget_indexed _ _ _ _ _ _ _ output_encodes

/-- Exact lowering does not imply recovery of the original source constructors. -/
theorem quotation_changes_provenance :
    core.lower (.Not (.Parameter 0#usize)) =
      core.lower (quoteTarget (.Choose (.Parameter 0#usize) (.Literal false) (.Literal true))) ∧
    core.Expression.Not (.Parameter 0#usize) ≠
      quoteTarget (.Choose (.Parameter 0#usize) (.Literal false) (.Literal true)) := by
  constructor
  · rw [lower_quoteTarget]
    simp only [core.lower, bind_tc_ok]
  · intro same
    cases same

end Vav.SubstitutionExamples

/-- info: 'Vav.SubstitutionExamples.duplicated_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.duplicated_growth

/-- info: 'Vav.SubstitutionExamples.exact_budget_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.exact_budget_boundary

/-- info: 'Vav.SubstitutionExamples.preflight_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.preflight_exact

/-- info: 'Vav.SubstitutionExamples.duplicated_source_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.duplicated_source_meaning

/-- info: 'Vav.SubstitutionExamples.zero_parameter_measure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.zero_parameter_measure

/-- info: 'Vav.SubstitutionExamples.quoted_checked_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.quoted_checked_output

/-- info: 'Vav.SubstitutionExamples.quotation_changes_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.quotation_changes_provenance

/-- info: 'Vav.SubstitutionExamples.duplicated_encoding_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.duplicated_encoding_growth

/-- info: 'Vav.SubstitutionExamples.exact_byte_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.exact_byte_boundary

/-- info: 'Vav.SubstitutionExamples.preflight_all_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.preflight_all_budgets

/-- info: 'Vav.SubstitutionExamples.literal_and_slot_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.literal_and_slot_bytes

/-- info: 'Vav.SubstitutionExamples.constant_substitution_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.constant_substitution_bytes

/-- info: 'Vav.SubstitutionExamples.zero_parameter_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.zero_parameter_bytes

/-- info: 'Vav.SubstitutionExamples.machine_duplicated_preflight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.machine_duplicated_preflight

/-- info: 'Vav.SubstitutionExamples.machine_duplicated_emission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.machine_duplicated_emission

/-- info: 'Vav.SubstitutionExamples.machine_duplicated_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionExamples.machine_duplicated_assignment
