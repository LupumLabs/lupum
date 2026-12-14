import Vav.SubstitutionEmission

/-! Bounded, scoped inputs construct an owned quotation through the extracted API. -/

namespace Vav.SubstitutionConstruction

open Aeneas Aeneas.Std Result vav_core Indexed SubstitutionExecution SubstitutionPreflight

private theorem context_loop {source : Nat} (parameters : Usize)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) :
    substitution.check_context_loop parameters replacements 0#usize (.Ok ()) = ok (.Ok ()) := by
  have executed : ∃ result,
      substitution.check_context_loop parameters replacements 0#usize (.Ok ()) = ok result ∧
        result = .Ok () := by
    unfold substitution.check_context_loop
    apply WP.spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun (position, result) => position.val ≤ source ∧ result = .Ok ())
      (measure := fun (position, _) => source - position.val)
    · intro ⟨position, result⟩ ⟨bound, resultOk⟩
      dsimp only
      rw [substitution.check_context_loop.body]
      simp only [resultOk]
      by_cases more : position.val < source
      · have inBounds : position.val < replacements.length := by
          change position.val < replacements.val.length
          rw [entries.count]
          exact more
        have running : position < Slice.len replacements := by simpa using inBounds
        let slot : Fin source := ⟨position.val, more⟩
        obtain ⟨replacement, fetched, arity, _⟩ := entries.entry slot
        obtain ⟨actual, indexed, actualValue⟩ := WP.spec_imp_exists
          (Slice.index_usize_spec replacements position inBounds)
        have same : actual = replacement := by
          rw [actualValue]
          have fetch : replacements.val[position.val]? = some replacement := fetched
          simpa only [List.getElem?_eq_getElem inBounds, Option.some.injEq] using fetch
        have indexedReplacement : Slice.index_usize replacements position = ok replacement := by
          simpa only [same] using indexed
        have sameArity : replacement.arity = parameters := UScalar.eq_of_val_eq arity
        have room : position.val < Usize.max := by
          have capacity := replacements.property
          rw [entries.count] at capacity
          omega
        obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        simp only [if_pos running, core.result.Result.is_ok, bind_tc_ok, if_true,
          indexedReplacement, sameArity, bne_self_eq_false, advanced]
        exact ⟨⟨by scalar_tac, rfl⟩, by scalar_tac⟩
      · have stopped : ¬ position < Slice.len replacements := by
          change ¬ position.val < replacements.val.length
          rw [entries.count]
          exact more
        simp only [if_neg stopped, WP.spec_ok]
    · exact ⟨by scalar_tac, rfl⟩
  obtain ⟨result, returned, rfl⟩ := executed
  exact returned

/-- Metadata covers the complete replacement slice, including unused entries. -/
theorem check_context {source : Nat} (lowered : term.Term)
    (sourceArity : lowered.arity.val = source + 1) (sourceBound : source ≤ 7)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) :
    substitution.check_context lowered parameters replacements = ok (.Ok ()) := by
  obtain ⟨count, subtracted, countValue⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := lowered.arity) (y := 1#usize) (by scalar_tac))
  have sameCount : Slice.len replacements = count := by
    apply UScalar.eq_of_val_eq
    change replacements.val.length = count.val
    rw [entries.count]
    scalar_tac
  rw [substitution.check_context]
  simp only [show ¬ parameters > 7#usize by scalar_tac,
    show lowered.arity ≠ 0#usize by scalar_tac,
    show ¬ lowered.arity > 8#usize by scalar_tac, if_false, subtracted, bind_tc_ok,
    sameCount, bne_self_eq_false]
  exact context_loop parameters σ replacements entries

/-- Input metadata and all independent budgets suffice for the actual constructor. -/
theorem substitute {source : Nat} (lowered : term.Term)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes lowered.body indexed)
    (sourceArity : lowered.arity.val = source + 1) (sourceBound : source ≤ 7)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (indexed.substitute σ.lift)) :
    ∃ packet, substitution.substitute lowered parameters replacements = ok (.Ok packet) ∧
      packet.term.arity.val = parameters.val + 1 ∧
      Encodes packet.term.body (indexed.substitute σ.lift) ∧
      packet.bytes.val = targetCanonicalBytes packet.term.body ∧
      packet.source = ⟨packet.term.arity, quoteTarget packet.term.body⟩ ∧
      check.validate packet.term.body packet.term.arity packet.term.arity
        (alloc.vec.Vec.deref packet.bytes) = ok (.Ok ()) := by
  have context := check_context lowered sourceArity sourceBound parameters targetBound σ
    replacements entries
  obtain ⟨sizes, size, output, bytes, measured, outputMeasured, expanded, encoded,
    emitted, canonical, _, _, _, byteBound⟩ :=
    SubstitutionEmission.preflight_emission encodes σ replacements entries targetBound budgets budget
  obtain ⟨arity, added, arityValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := parameters) (y := 1#usize) (by scalar_tac))
  have validated := Checker.validate_canonical output arity (alloc.vec.Vec.deref bytes)
    canonical byteBound
  let packet : encoding.Quotation := ⟨⟨arity, quoteTarget output⟩, ⟨arity, output⟩, bytes⟩
  have quoted : encoding.Quotation.new ⟨arity, output⟩ bytes = ok (.Ok packet) :=
    (Quotation.construct_iff _ _ _).mpr ⟨validated, rfl⟩
  refine ⟨packet, ?_, by change arity.val = parameters.val + 1; scalar_tac,
    encoded, canonical, rfl, validated⟩
  simp only [substitution.substitute, context, measured, outputMeasured, expanded, emitted,
    added, quoted, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

/-- The fresh owner's actual borrow realizes the substituted condition and retains both lengths. -/
theorem assignment {source : Nat} (original : assignment.Declaration)
    (indexed : Indexed.Term (source + 1)) (encodes : Encodes original.condition.term.body indexed)
    (sourceArity : original.condition.term.arity.val = source + 1) (sourceBound : source ≤ 7)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (indexed.substitute σ.lift)) :
    ∃ packet scope declaration,
      substitute_assignment original parameters replacements = ok (.Ok packet) ∧
      packet.condition.bytes.val = targetCanonicalBytes packet.condition.term.body ∧
      declaration_quoted_assignment packet = ok declaration ∧
      AssignmentRealization.Realizes packet.condition.source.body scope declaration ∧
      declaration.«parameters» = parameters ∧ declaration.lengths = original.lengths ∧
      Encodes declaration.condition.term.body (indexed.substitute σ.lift) := by
  obtain ⟨condition, substituted, _, _, canonical, _⟩ := substitute original.condition.term
    indexed encodes sourceArity sourceBound parameters targetBound σ replacements entries budgets budget
  let packet : assignment.Quotation := ⟨condition, parameters, original.lengths⟩
  have returned : substitute_assignment original parameters replacements = ok (.Ok packet) := by
    simp only [substitute_assignment, assignment.Declaration.substitute,
      encoding.CheckedBytes.impl.term, bind_tc_ok, substituted,
      core.result.Result.Insts.CoreOpsTry.branch, packet]
  obtain ⟨scope, declaration, view, realized, retained, lengths, encoded⟩ :=
    assignment_realizes original indexed encodes parameters σ replacements entries packet returned
  exact ⟨packet, scope, declaration, returned, canonical, view, realized, retained, lengths, encoded⟩

/-- Existing source realization supplies the scope, metadata, and intrinsic condition. -/
theorem realized_assignment {expression : core.Expression} {scope : Fin 9}
    (original : assignment.Declaration)
    (realized : AssignmentRealization.Realizes expression scope original)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution original.«parameters».val parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (realized.checked.code.condition.substitute σ.lift)) :
    ∃ packet outputScope declaration,
      substitute_assignment original parameters replacements = ok (.Ok packet) ∧
      packet.condition.bytes.val = targetCanonicalBytes packet.condition.term.body ∧
      declaration_quoted_assignment packet = ok declaration ∧
      AssignmentRealization.Realizes packet.condition.source.body outputScope declaration ∧
      declaration.«parameters» = parameters ∧ declaration.lengths = original.lengths ∧
      Encodes declaration.condition.term.body (realized.checked.code.condition.substitute σ.lift) := by
  obtain ⟨_, _, sourceArity, sourceBound⟩ :=
    AssignmentAdmission.admit_sound _ _ _ realized.admitted
  exact assignment original realized.checked.code.condition (checked_code_encodes realized.checked)
    sourceArity.symm (by omega) parameters targetBound σ replacements entries budgets budget

end Vav.SubstitutionConstruction

/-- info: 'Vav.SubstitutionConstruction.check_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionConstruction.check_context

/-- info: 'Vav.SubstitutionConstruction.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionConstruction.substitute

/-- info: 'Vav.SubstitutionConstruction.assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionConstruction.assignment

/-- info: 'Vav.SubstitutionConstruction.realized_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionConstruction.realized_assignment
