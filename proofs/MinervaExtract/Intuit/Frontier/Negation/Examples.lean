import Intuit.Frontier.Negation.WholeAvailability
import Intuit.Rup.Examples

/-! A constructed pending Bottom question reaches universal success from stale scratch. -/

namespace Intuit.Frontier.Negation.Examples

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

private def empty {α : Type} : Slice α := ⟨[], by simp⟩
private def rows : rows.Rows := ⟨⟨[⟨0#usize, false⟩], by scalar_tac⟩, empty⟩
private def point : presentation.Presentation :=
  ⟨⟨rows, ⟨1#usize, ⟨[true], by scalar_tac⟩⟩⟩, 0#usize, empty⟩
private def bottom : formula.Formula := ⟨0#usize, ⟨[.Bottom], by scalar_tac⟩⟩
private def subject : frontier.FrontierQuery := ⟨point, ⟨Presentation.rawModel point, bottom, 0#usize, 1#usize⟩⟩
private def leafLimits : error.Limits := ⟨0#usize, 0#usize, 1#usize, 3#usize, 16#usize⟩
private def limits : error.Limits := ⟨1#usize, 0#usize, 1#usize, 3#usize, 32#usize⟩
private def base : cnf.Cnf :=
  ⟨bottom, ⟨[1#usize, 2#usize], by scalar_tac⟩,
    ⟨[.Negative 0#usize, .Positive 0#usize], by scalar_tac⟩, 1#usize, 6#usize⟩
private def ends : Slice Std.Usize := ⟨[19#usize, 23#usize], by scalar_tac⟩
private def literals : Slice cnf.Literal := ⟨[.Positive 7#usize, .Positive 11#usize], by scalar_tac⟩
private def evidence : frontier.negation.Evidence :=
  ⟨⟨[⟨0#usize, 2#usize⟩], by scalar_tac⟩, empty, ⟨[1#usize, 2#usize], by scalar_tac⟩⟩
private def proofs : frontier.negation.FrontierProofs :=
  ⟨⟨[⟨0#usize, ⟨0#usize, 1#usize⟩, ⟨0#usize, 0#usize⟩, ⟨0#usize, 2#usize⟩⟩], by scalar_tac⟩,
    evidence.steps, evidence.literals, evidence.hints⟩

private theorem rows_valid : Intuit.Rows.Valid rows := by
  simp [Intuit.Rows.Valid, Intuit.Rows.PrefixAt, Intuit.Rows.TargetAt,
    Intuit.Rows.header, Intuit.Rows.boundary, rows, empty]

private theorem point_valid : Presentation.Valid point := by
  refine ⟨rows_valid, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro source target
    fin_cases source
    fin_cases target
    have diagonal := MinervaOrder.Intuitionistic.Finite.Reachability.stage_refl
      (MinervaOrder.Intuitionistic.Finite.Reachability.edges (Intuit.Rows.semantic rows rows_valid)) 1 ⟨0, by decide⟩
    exact diagonal.symm
  · simp [Presentation.rawModel, point, empty, Intuit.Model.Valid, Intuit.Frame.Valid,
      Intuit.Frame.TransitiveAt, Intuit.Frame.access, Intuit.Model.PersistentAt]

private theorem bottom_valid : Intuit.Formula.Valid bottom.atoms.val bottom.nodes := by
  intro index
  fin_cases index
  trivial

private theorem subject_constructed : frontier.Presentation.frontier_query point bottom 0#usize = ok (.Ok subject) := by
  obtain ⟨result, actual, outcome⟩ := Query.construct point point_valid bottom bottom_valid (by decide) 0#usize
  cases result with
  | Err failure =>
    apply False.elim
    apply outcome
    refine ⟨rfl, by decide, ?_⟩
    change 1 ≤ core.num.Usize.MAX.val
    scalar_tac
  | Ok result =>
    obtain ⟨observed, matched, _⟩ := outcome
    have same : result = subject := by
      cases result with
      | mk observation query =>
        cases query with
        | mk model formula world cells =>
          obtain ⟨modelSame, formulaSame, worldSame, cellsValue⟩ := matched
          have cellsSame : cells = 1#usize := UScalar.eq_of_val_eq cellsValue
          cases observed
          cases modelSame
          cases formulaSame
          cases worldSame
          cases cellsSame
          rfl
    exact same ▸ actual

private theorem subject_valid : Query.Valid subject :=
  (Query.valid_of_construction point point_valid bottom bottom_valid (by decide) 0#usize subject subject_constructed).2.2

private theorem pending_ready (scratch : frontier.negation.NegationScratch)
    (assignmentCapacity : 1 ≤ scratch.assignments.val.length) (trailCapacity : 1 ≤ scratch.trail.val.length) :
    PendingReady base evidence empty scratch.assignments scratch.trail { limits with work := 31#usize } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide⟩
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
  · exact ⟨by constructor <;> decide, rfl, assignmentCapacity, trailCapacity⟩
  · intro index inside
    have zero : index = 0 := by change index < 1 at inside; omega
    subst index
    simp [candidate, Intuit.Rup.rawProof, Intuit.Rup.acceptsAddition, Intuit.Rup.database,
      Intuit.Rup.hintSegment, Intuit.Rup.header, Intuit.Rup.hintStart, Intuit.Rup.literalStart,
      Intuit.Rup.spanClause, Intuit.Rup.baseSpan, Intuit.Rup.learnedSpan, Intuit.Rup.selected,
      Intuit.Rup.segment, base, bottom, evidence, empty, Intuit.Rup.baseline, Cnf.decode,
      CNF.Rup.checkAddition, CNF.Rup.negate, CNF.Rup.propagate, CNF.Rup.lookup,
      CNF.Rup.scan, CNF.Rup.partialValue, CNF.Rup.force]
  · simp [pendingWork, admissionWork, candidate, Intuit.Rup.rawProof, Intuit.Rup.checkWork,
      Intuit.Rup.replayWork, Intuit.Rup.additionWork, Intuit.Rup.propagationWork, Intuit.Rup.hintSegment,
      Intuit.Rup.header, Intuit.Rup.hintStart, Intuit.Rup.literalStart, Intuit.Rup.spanClause,
      Intuit.Rup.clauseSpan, Intuit.Rup.baseSpan, Intuit.Rup.learnedSpan, Intuit.Rup.selected,
      Intuit.Rup.segment, base, bottom, evidence, empty, Intuit.Rup.seedCost]

private theorem ready (scratch : frontier.negation.NegationScratch)
    (assignmentCapacity : 1 ≤ scratch.assignments.val.length) (trailCapacity : 1 ≤ scratch.trail.val.length) :
    TraversalReady base subject subject_valid proofs scratch limits 32#usize := by
  refine ⟨by decide, ?_, by decide⟩
  intro source inside position _ named
  have sourceZero : source = 0#usize := by
    apply UScalar.eq_of_val_eq
    change source.val < 1 at inside
    change source.val = 0
    omega
  subst source
  have positionZero : position = 0#usize := by
    have length := congrArg List.length named
    simp only [consumedSources, List.length_map, List.length_take] at length
    change min position.val 1 = 0 at length
    apply UScalar.eq_of_val_eq
    change position.val = 0
    omega
  subst position
  refine ⟨by decide, ?_⟩
  intro _
  change NamedEvidence proofs 0#usize 0#usize ∧ _
  refine ⟨⟨by decide, rfl, by constructor <;> constructor <;> decide⟩, ?_⟩
  intro values bound selected selectedCells remaining spending
  have noValues : values = empty := by
    apply Subtype.ext
    exact List.eq_nil_of_length_eq_zero bound.length
  subst values
  have selectedSame : selected = evidence := by
    cases selected with
    | mk steps literals hints =>
      have stepsSame : steps = evidence.steps := Subtype.ext selectedCells.steps
      have literalsSame : literals = evidence.literals := Subtype.ext selectedCells.literals
      have hintsSame : hints = evidence.hints := Subtype.ext selectedCells.hints
      cases stepsSame
      cases literalsSame
      cases hintsSame
      rfl
  subst selected
  have remainingSame : remaining = 31#usize := by
    apply UScalar.eq_of_val_eq
    change remaining.val + 1 = 32 at spending
    change remaining.val = 31
    omega
  subst remaining
  exact pending_ready scratch assignmentCapacity trailCapacity

theorem bottom_public_proven (scratch : frontier.negation.NegationScratch)
    (assignmentCapacity : 1 ≤ scratch.assignments.val.length) (trailCapacity : 1 ≤ scratch.trail.val.length)
    (evaluationCapacity : 1 ≤ scratch.evaluation.val.length) :
    ∃ proof afterEnds afterLiterals afterAssignments afterTrail afterEvaluation,
      formula.Formula.new bottom.atoms bottom.nodes leafLimits = ok (.Ok bottom) ∧
      intuit_cnf_encode_extraction_root bottom ends literals leafLimits = ok (.Ok base, afterEnds, afterLiterals) ∧
      intuit_negation_extraction_root base point 0#usize proofs scratch limits =
        ok (.Ok (.Proven proof), afterAssignments, afterTrail, afterEvaluation) ∧
      PublicPost base point 0#usize proofs scratch limits (.Ok (.Proven proof)) afterAssignments afterTrail afterEvaluation := by
  obtain ⟨_, _, afterEnds, afterLiterals, _, _, formed, encoded, _, _, _⟩ :=
    Intuit.Rup.Examples.bottom_public_accepts scratch.assignments scratch.trail assignmentCapacity trailCapacity
  have formed : formula.Formula.new bottom.atoms bottom.nodes leafLimits = ok (.Ok bottom) := formed
  have encoded : intuit_cnf_encode_extraction_root bottom ends literals leafLimits =
      ok (.Ok base, afterEnds, afterLiterals) := encoded
  have capacity : Capacity base subject proofs (Slice.len scratch.assignments) (Slice.len scratch.trail) scratch.evaluation limits := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      assignmentCapacity, trailCapacity, ?_⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, evaluationCapacity⟩
  obtain ⟨result, assignments, trail, evaluation, actual, outcome⟩ :=
    public_accepts point point_valid 0#usize subject subject_valid formed encoded subject_constructed proofs scratch limits
      32#usize capacity (ready scratch assignmentCapacity trailCapacity)
  cases result with
  | Proven proof => exact ⟨proof, afterEnds, afterLiterals, assignments, trail, evaluation, formed, encoded, actual, outcome⟩
  | Witness witness =>
    obtain ⟨checked, observed, _, _, inside, _, sealed, _⟩ := outcome.2.2.2
    have exhausted := sealed_exhausted witness.subject.observation checked.observation (root witness.subject checked)
      ⟨witness.source.val, inside⟩ sealed
    change (Intuit.Rows.header witness.subject.observation.reachability.rows witness.source.val).exhausted = true at exhausted
    rw [observed] at exhausted
    have neverExhausted (source : ℕ) : (Intuit.Rows.header point.reachability.rows source).exhausted = false := by
      cases source <;> rfl
    rw [neverExhausted] at exhausted
    cases exhausted

end Intuit.Frontier.Negation.Examples

/-- info: 'Intuit.Frontier.Negation.Examples.bottom_public_proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.Examples.bottom_public_proven
