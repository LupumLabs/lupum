import Intuit.Rup.Public

/-! Public acceptance is reachable from a constructed formula and arbitrary stale scratch. -/

namespace Intuit.Rup.Examples

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

private def bottom : formula.Formula := ⟨0#usize, ⟨[.Bottom], by scalar_tac⟩⟩
private def ends : Slice Std.Usize := ⟨[19#usize, 23#usize], by scalar_tac⟩
private def literals : Slice cnf.Literal := ⟨[.Positive 7#usize, .Positive 11#usize], by scalar_tac⟩
private def limits : error.Limits := ⟨0#usize, 0#usize, 1#usize, 3#usize, 16#usize⟩
private def base : cnf.Cnf :=
  ⟨bottom, ⟨[1#usize, 2#usize], by scalar_tac⟩,
    ⟨[.Negative 0#usize, .Positive 0#usize], by scalar_tac⟩, 1#usize, 6#usize⟩
private def steps : Slice rup.RupStep := ⟨[⟨0#usize, 2#usize⟩], by scalar_tac⟩
private def candidates : Slice cnf.Literal := ⟨[], by scalar_tac⟩
private def hints : Slice Std.Usize := ⟨[1#usize, 2#usize], by scalar_tac⟩
private def assumptions : Slice Bool := ⟨[], by scalar_tac⟩

private theorem bottom_valid : Formula.Valid bottom.atoms.val bottom.nodes := by
  intro index
  fin_cases index
  trivial

private theorem bottom_formed : formula.Formula.new bottom.atoms bottom.nodes limits = ok (.Ok bottom) := by
  apply (Formula.new_eq_ok_iff ..).mpr
  exact ⟨rfl, by decide, by decide, by decide, bottom_valid, by decide⟩

private theorem bottom_encoded : ∃ afterEnds afterLiterals,
    intuit_cnf_encode_extraction_root bottom ends literals limits = ok (.Ok base, afterEnds, afterLiterals) := by
  have ready : Cnf.Ready bottom ends literals limits := by
    constructor
    · constructor <;> simp [bottom, limits, Cnf.nodeSize, Cnf.total, Cnf.work]
      scalar_tac
    · simp [bottom, limits, Cnf.nodeSize, Cnf.total, Cnf.work]
    · simp [bottom, ends, Cnf.nodeSize, Cnf.total]
    · simp [bottom, literals, Cnf.nodeSize, Cnf.total]
  obtain ⟨encoding, afterEnds, afterLiterals, run⟩ :=
    (Cnf.encode_accept_iff bottom ends literals limits bottom_valid (by change (0 : ℕ) < 1; decide)).mpr ready
  have written := (Cnf.returned bottom ends literals limits bottom_valid
    (by change (0 : ℕ) < 1; decide) encoding afterEnds afterLiterals run).1
  obtain ⟨endTable, literalTable⟩ := written.tables ready
  have same : encoding = base := by
    cases encoding with
    | mk source sourceEnds sourceLiterals count work =>
      have sourceEq := written.formula
      have countEq : count = 1#usize := UScalar.eq_of_val_eq written.variables
      have workEq : work = 6#usize := UScalar.eq_of_val_eq written.work
      have endsEq : sourceEnds = base.ends := by
        apply Subtype.ext
        apply (show Function.Injective (UScalar.val : Std.Usize → ℕ) from fun _ _ same => UScalar.eq_of_val_eq same).list_map
        exact endTable
      have literalsEq : sourceLiterals = base.literals := by
        apply Subtype.ext
        apply decode_injective.list_map
        exact literalTable
      cases sourceEq
      cases countEq
      cases workEq
      cases endsEq
      cases literalsEq
      rfl
  exact ⟨afterEnds, afterLiterals, same ▸ run⟩

private theorem proof_ready : AdmissionReady (rawProof base steps candidates hints) limits := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> decide
  · constructor
    · decide
    · intro index inside
      have zero : index = 0 := by change index < 1 at inside; omega
      subst index
      constructor
      · decide
      · decide
      · intro position _ impossible
        change position < 0 at impossible
        omega
      · intro position _ inside
        change position < 2 at inside
        have positions : position = 0 ∨ position = 1 := by omega
        rcases positions with rfl | rfl <;> decide
      · decide
    · decide
    · decide
  · decide

theorem bottom_public_accepts (storage : Assignments) (trail : Slice Std.Usize)
    (assignmentCapacity : 1 ≤ storage.val.length) (trailCapacity : 1 ≤ trail.val.length) :
    ∃ proof refutation afterEnds afterLiterals afterStorage afterTrail,
      formula.Formula.new bottom.atoms bottom.nodes limits = ok (.Ok bottom) ∧
      intuit_cnf_encode_extraction_root bottom ends literals limits = ok (.Ok base, afterEnds, afterLiterals) ∧
      intuit_rup_proof_extraction_root base steps candidates hints limits = ok (.Ok proof) ∧
      intuit_rup_check_extraction_root proof assumptions storage trail limits = ok (.Ok refutation, afterStorage, afterTrail) ∧
      CheckOutcome proof assumptions storage trail limits (.Ok refutation) afterStorage afterTrail := by
  obtain ⟨afterEnds, afterLiterals, encoded⟩ := bottom_encoded
  obtain ⟨proof, admitted⟩ := (construct_accept_iff base steps candidates hints limits).mpr proof_ready
  have built := constructed base steps candidates hints limits proof admitted
  obtain ⟨sourceEq, stepsEq, literalsEq, hintsEq, _, dimensions, _, _⟩ := built
  have ready : ReplayReady proof (Slice.len assumptions) (Slice.len storage) (Slice.len trail) limits := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [sourceEq, stepsEq, literalsEq, hintsEq] using dimensions
    · rw [sourceEq]; rfl
    · rw [sourceEq]; exact assignmentCapacity
    · rw [sourceEq]; exact trailCapacity
  have enough : checkWork proof assumptions ≤ limits.work.val := by
    simp [checkWork, replayWork, additionWork, propagationWork, hintSegment, header, hintStart,
      literalStart, spanClause, clauseSpan, baseSpan, learnedSpan, selected, segment,
      sourceEq, stepsEq, literalsEq, hintsEq, base, bottom, steps, candidates, hints, assumptions, limits, seedCost]
  have accepted : AdditionsAccepted proof (baseline assumptions) := by
    intro index inside
    have zero : index = 0 := by rw [stepsEq] at inside; change index < 1 at inside; omega
    subst index
    simp [acceptsAddition, database, hintSegment, header, hintStart, literalStart, spanClause, baseSpan,
      learnedSpan, selected, segment, sourceEq, stepsEq, literalsEq, hintsEq, base, bottom, steps,
      candidates, hints, assumptions, baseline, Cnf.decode, CNF.Rup.checkAddition, CNF.Rup.negate,
      CNF.Rup.propagate, CNF.Rup.lookup, CNF.Rup.scan, CNF.Rup.partialValue, CNF.Rup.force]
  obtain ⟨refutation, afterStorage, afterTrail, checked, outcome⟩ :=
    constructed_check_accepts bottom_formed encoded admitted assumptions storage trail limits ready enough accepted
  exact ⟨proof, refutation, afterEnds, afterLiterals, afterStorage, afterTrail,
    bottom_formed, encoded, admitted, checked, outcome⟩

end Intuit.Rup.Examples

/-- info: 'Intuit.Rup.Examples.bottom_public_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.Examples.bottom_public_accepts
