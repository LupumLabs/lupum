import Intuit.Frontier.Mapped.Availability
import Intuit.Rup.Examples
import Mathlib.Tactic.IntervalCases

/-! A later representative certifies a constructed Bottom question from stale scratch. -/

namespace Intuit.Frontier.Mapped.Examples

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite Intuit.Frontier.Negation

private def empty {α : Type} : Slice α := ⟨[], by simp⟩
private def rows : rows.Rows :=
  ⟨⟨[⟨1#usize, false⟩, ⟨1#usize, false⟩], by scalar_tac⟩, ⟨[some 1#usize], by scalar_tac⟩⟩
private def point : presentation.Presentation :=
  ⟨⟨rows, ⟨2#usize, ⟨[true, true, false, true], by scalar_tac⟩⟩⟩, 0#usize, empty⟩
private def bottom : formula.Formula := ⟨0#usize, ⟨[.Bottom], by scalar_tac⟩⟩
private def subject : frontier.FrontierQuery := ⟨point, ⟨Presentation.rawModel point, bottom, 0#usize, 2#usize⟩⟩
private def leafLimits : error.Limits := ⟨0#usize, 0#usize, 1#usize, 3#usize, 16#usize⟩
private def limits : error.Limits := ⟨2#usize, 0#usize, 1#usize, 4#usize, 64#usize⟩
private def base : cnf.Cnf :=
  ⟨bottom, ⟨[1#usize, 2#usize], by scalar_tac⟩,
    ⟨[.Negative 0#usize, .Positive 0#usize], by scalar_tac⟩, 1#usize, 6#usize⟩
private def ends : Slice Std.Usize := ⟨[19#usize, 23#usize], by scalar_tac⟩
private def literals : Slice cnf.Literal := ⟨[.Positive 7#usize, .Positive 11#usize], by scalar_tac⟩
private def evidence : frontier.negation.Evidence :=
  ⟨⟨[⟨0#usize, 2#usize⟩], by scalar_tac⟩, empty, ⟨[1#usize, 2#usize], by scalar_tac⟩⟩
private def proofs : frontier.negation.FrontierProofs :=
  ⟨⟨[⟨1#usize, ⟨0#usize, 1#usize⟩, ⟨0#usize, 0#usize⟩, ⟨0#usize, 2#usize⟩⟩], by scalar_tac⟩,
    evidence.steps, evidence.literals, evidence.hints⟩

private theorem rows_valid : Intuit.Rows.Valid rows := by
  refine ⟨?_, rfl, ?_⟩
  · intro index inside
    change index < 2 at inside
    interval_cases index <;> unfold Intuit.Rows.PrefixAt <;> decide
  · intro index inside
    change index < 1 at inside
    interval_cases index
    unfold Intuit.Rows.TargetAt
    decide

private theorem point_valid : Presentation.Valid point := by
  refine ⟨rows_valid, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · intro source target
    fin_cases source <;> fin_cases target <;> decide
  · refine ⟨⟨rfl, ?_⟩, rfl, ?_⟩
    · intro source inside
      change source < 2 at inside
      constructor
      · interval_cases source <;> decide
      · intro middle middleInside target targetInside
        change middle < 2 at middleInside
        change target < 2 at targetInside
        unfold Intuit.Frame.TransitiveAt
        interval_cases source <;> interval_cases middle <;> interval_cases target <;> decide
    · intro source inside target targetInside atom atomInside
      change atom < 0 at atomInside
      omega

private def mapping : Map.Table := ⟨[some 1#usize, some 1#usize], by scalar_tac⟩
private def coverLimits : error.Limits := ⟨2#usize, 0#usize, 0#usize, 4#usize, 2#usize⟩

private theorem map_admitted : Map.Admitted point ⟨0, by decide⟩ mapping := by
  refine ⟨rfl, ?_⟩
  intro source
  fin_cases source <;> simp [Map.Entry, mapping, Encoding.Pending, Cover.Covers, Encoding.Extends,
    point, rows, empty, Intuit.Frame.access, Intuit.Rows.header, Encoding.known, Intuit.Model.value]

private theorem map_ready : Map.Ready point 0#usize mapping coverLimits :=
  ⟨⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    map_admitted, by decide⟩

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
    change 2 ≤ core.num.Usize.MAX.val
    scalar_tac
  | Ok result =>
    obtain ⟨observed, matched, _⟩ := outcome
    have same : result = subject := by
      cases result with
      | mk observation query =>
        cases query with
        | mk model formula world cells =>
          obtain ⟨modelSame, formulaSame, worldSame, cellsValue⟩ := matched
          have cellsSame : cells = 2#usize := UScalar.eq_of_val_eq cellsValue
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
    Mapped.TraversalReady base subject subject_valid mapping proofs scratch limits 32#usize := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro source inside position visit _ named
  have sourceOne : source = 1#usize := by
    apply UScalar.eq_of_val_eq
    change source.val < 2 at inside
    change source.val = 1
    by_contra different
    have zero : source.val = 0 := by omega
    have deferred : Mapped.deferred mapping source.val = true := by rw [zero]; decide
    rw [deferred] at visit
    cases visit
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
  change NamedEvidence proofs 1#usize 0#usize ∧ _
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
    ∃ cover proof afterEnds afterLiterals afterAssignments afterTrail afterEvaluation,
      intuit_cover_extraction_root point 0#usize mapping coverLimits = ok (.Ok cover) ∧
      formula.Formula.new bottom.atoms bottom.nodes leafLimits = ok (.Ok bottom) ∧
      intuit_cnf_encode_extraction_root bottom ends literals leafLimits = ok (.Ok base, afterEnds, afterLiterals) ∧
      intuit_covered_negation_extraction_root base cover proofs scratch limits =
        ok (.Ok (.Proven proof), afterAssignments, afterTrail, afterEvaluation) ∧
      Mapped.PublicPost base point 0#usize mapping proofs scratch limits (.Ok (.Proven proof)) afterAssignments afterTrail afterEvaluation := by
  obtain ⟨_, _, afterEnds, afterLiterals, _, _, formed, encoded, _, _, _⟩ :=
    Intuit.Rup.Examples.bottom_public_accepts scratch.assignments scratch.trail assignmentCapacity trailCapacity
  have formed : formula.Formula.new bottom.atoms bottom.nodes leafLimits = ok (.Ok bottom) := formed
  have encoded : intuit_cnf_encode_extraction_root bottom ends literals leafLimits =
      ok (.Ok base, afterEnds, afterLiterals) := encoded
  have capacity : Negation.Capacity base subject proofs (Slice.len scratch.assignments) (Slice.len scratch.trail) scratch.evaluation limits := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      assignmentCapacity, trailCapacity, ?_⟩
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, evaluationCapacity⟩
  obtain ⟨cover, coverReturned⟩ := (Map.public_accepts point point_valid 0#usize mapping coverLimits).mpr map_ready
  obtain ⟨result, assignments, trail, evaluation, actual, outcome⟩ :=
    Mapped.public_accepts point point_valid 0#usize mapping coverLimits cover coverReturned
      subject subject_valid formed encoded subject_constructed proofs scratch limits
      32#usize capacity (by decide) (ready scratch assignmentCapacity trailCapacity)
  cases result with
  | Proven proof => exact ⟨cover, proof, afterEnds, afterLiterals, assignments, trail, evaluation, coverReturned, formed, encoded, actual, outcome⟩
  | Witness witness =>
    obtain ⟨checked, observed, _, _, inside, _, sealed, _⟩ := outcome.2.2.2
    have exhausted := sealed_exhausted witness.subject.observation checked.observation (root witness.subject checked)
      ⟨witness.source.val, inside⟩ sealed
    change (Intuit.Rows.header witness.subject.observation.reachability.rows witness.source.val).exhausted = true at exhausted
    rw [observed] at exhausted
    have neverExhausted (source : ℕ) : (Intuit.Rows.header point.reachability.rows source).exhausted = false := by
      cases source with
      | zero => rfl
      | succ source => cases source <;> rfl
    rw [neverExhausted] at exhausted
    cases exhausted

theorem zero_work_preserves (proofs : frontier.negation.FrontierProofs)
    (scratch : frontier.negation.NegationScratch) :
    frontier.negation.mapped.check_sources base subject mapping proofs scratch { limits with work := 0#usize } =
      ok (.Err (.Refused workRefusal), scratch, scratch, scratch) := by
  let result : core.result.Result frontier.negation.Coverage frontier.negation.NegationError ×
      Intuit.Rup.Assignments × Slice Std.Usize × Slice Bool := (core.result.Result.Err (frontier.negation.NegationError.Refused workRefusal),
    scratch.assignments, scratch.trail, scratch.evaluation)
  have refused : coverageBody base subject mapping proofs { limits with work := 0#usize }
      scratch.assignments scratch.trail scratch.evaluation { remaining := 0#usize } 0#usize 0#usize =
        ok (ControlFlow.done result) := by
    rw [coverageBody, frontier.negation.mapped.check_sources_loop.body]
    have unfinished : ¬0#usize = subject.query.model.frame.worlds := by decide
    simp only [if_neg unfinished, slice_index mapping 0#usize none (by decide), bind_tc_ok]
    have entry : mapping.val.getD 0 none = some 1#usize := rfl
    change (do
      let deferred ← match mapping.val.getD 0 none with
        | some representative => if representative != 0#usize then ok true else ok false
        | none => ok false
      _) = _
    rw [entry]
    simp [error.Budget.spend, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      frontier.negation.NegationError.Insts.CoreConvertFromRefusal.from, result, workRefusal]
  have traversal : coverageLoop base subject mapping proofs { limits with work := 0#usize }
      scratch.assignments scratch.trail scratch.evaluation { remaining := 0#usize } 0#usize 0#usize = ok result := by
    rw [coverageLoop, frontier.negation.mapped.check_sources_loop, loop]
    change (match coverageBody base subject mapping proofs { limits with work := 0#usize }
        scratch.assignments scratch.trail scratch.evaluation { remaining := 0#usize } 0#usize 0#usize with
      | ok (.done output) => ok output
      | ok (.cont next) => coverageLoop base subject mapping proofs { limits with work := 0#usize }
          next.1 next.2.1 next.2.2.1 next.2.2.2.1 next.2.2.2.2.1 next.2.2.2.2.2
      | fail error => fail error
      | div => div) = _
    rw [refused]
  rw [frontier.negation.mapped.check_sources]
  change (do
    let (result, assignments, trail, evaluation) ← coverageLoop base subject mapping proofs
      { limits with work := 0#usize } scratch.assignments scratch.trail scratch.evaluation
      { remaining := 0#usize } 0#usize 0#usize
    ok (result, { scratch with assignments }, { scratch with trail }, { scratch with evaluation })) = _
  rw [traversal]
  rfl

theorem omitted_representative_cannot_publish
    (cover : frontier.cover.FrontierCover)
    (coverReturned : intuit_cover_extraction_root point 0#usize mapping coverLimits = ok (.Ok cover))
    (scratch : frontier.negation.NegationScratch)
    (formed : formula.Formula.new bottom.atoms bottom.nodes leafLimits = ok (.Ok bottom))
    (afterEnds afterLiterals)
    (encoded : intuit_cnf_encode_extraction_root bottom ends literals leafLimits =
      ok (.Ok base, afterEnds, afterLiterals)) :
    ¬∃ proof afterAssignments afterTrail afterEvaluation,
      intuit_covered_negation_extraction_root base cover { proofs with entries := empty } scratch limits =
        ok (.Ok (.Proven proof), afterAssignments, afterTrail, afterEvaluation) := by
  rintro ⟨proof, assignments, trail, evaluation, actual⟩
  have post := Mapped.public_returned point point_valid formed encoded 0#usize mapping coverLimits cover
    coverReturned { proofs with entries := empty } scratch limits (.Ok (.Proven proof)) assignments trail evaluation actual
  obtain ⟨_, observation, _, _, _, named⟩ := post.2.2.2
  rw [observation] at named
  have impossible : ([] : List ℕ) = [1] := named
  cases impossible

end Intuit.Frontier.Mapped.Examples

/-- info: 'Intuit.Frontier.Mapped.Examples.bottom_public_proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.Examples.bottom_public_proven

/-- info: 'Intuit.Frontier.Mapped.Examples.zero_work_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.Examples.zero_work_preserves
/-- info: 'Intuit.Frontier.Mapped.Examples.omitted_representative_cannot_publish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.Examples.omitted_representative_cannot_publish
