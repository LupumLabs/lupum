import Minerva.Verification.Issy.BoundsObserverCaller

/-! Actual complete answers, staged refusals and controls for the selected read. -/

namespace Minerva.Verification.Issy.BoundsObserverCallerExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed
open BoundsFiniteObserver BoundsObserverCaller
open MinervaOrder.Intuitionistic

private instance (resource : Bounds) (index : U32) :
    Decidable (BoundsExpansion.Member resource index) :=
  inferInstanceAs (Decidable (resource.pair.left ≤ index ∧ index ≤ resource.pair.right))

private def absent : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 0#u32⟩⟩, ()⟩
private def present : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 1#u32⟩⟩, ()⟩
private def invalid : Borrowed Bounds Unit := ⟨⟨⟨5#u32, 2#u32⟩⟩, ()⟩
private def atomNodes : Slice intuit.formula.Node := ⟨[.Atom 0#usize], by scalar_tac⟩
private def scratch : Slice Bool := ⟨[false, false, true], by scalar_tac⟩
private def construction : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 8#usize, 32#usize⟩
private def evaluation : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 8#usize, 32#usize⟩

private theorem atom_valid : Intuit.Formula.Valid 1 atomNodes := by
  intro ⟨position, inside⟩
  change position < 1 at inside
  have zero : position = 0 := by omega
  subst position
  change (0 : Nat) < 1
  decide

private theorem atom_formula :
    intuit.formula.Formula.new 1#usize atomNodes construction = .ok (.Ok ⟨1#usize, atomNodes⟩) := by
  apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, by decide, atom_valid, by decide⟩

private theorem atom_query (bit : Bool) :
    intuit.query.Model.query observerModel ⟨1#usize, atomNodes⟩
      (if bit then 1#usize else 0#usize) = .ok (.Ok (queryFor atomNodes bit 2#usize)) := by
  apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
  · cases bit <;> decide
  · change (2 : Nat) ≤ core.num.Usize.MAX.val
    scalar_tac

private abbrev atom_checked (bit : Bool) :=
  query_checked atomNodes bit 2#usize atom_valid (by decide) (atom_query bit)

private theorem atom_prepared (bit : Bool) :
    Constructed atomNodes bit construction (queryFor atomNodes bit 2#usize) :=
  ⟨frame_constructed construction (by decide) (by decide) (by decide),
    model_constructed construction (by decide) (by decide) (by decide) (by decide),
    atom_formula, atom_query bit⟩

private theorem atom_work (bit : Bool) :
    Intuit.Evaluation.work (queryFor atomNodes bit 2#usize) observerModel_valid (atom_checked bit) =
      if bit then 3 else 5 := by
  cases bit <;> rfl

private theorem atom_ready (bit : Bool) :
    BoundsObserverCaller.Ready bit atomNodes scratch construction evaluation := by
  refine ⟨queryFor atomNodes bit 2#usize, atom_prepared bit, observerModel_valid,
    atom_checked bit, ?_, ?_⟩
  · constructor <;> simp [queryFor, observerModel, observerFrame, atomNodes, scratch, evaluation]
  rw [atom_work]
  cases bit <;> decide

private theorem no_atom_negation (owner : Borrowed Bounds Unit) (index : U32) :
    ¬(selectedModel index).Forces ⟨owner⟩ (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg := by
  intro negation
  let returned := BoundsObservation.complete owner 0#u32 4294967295#u32 true
  have actual : expand_observe owner 0#u32 4294967295#u32 true = .ok returned := by
    simpa [returned, BoundsObservation.complete, BoundsObservation.renewal,
      BoundsObservation.outcome, BoundsObservation.next, BoundsObservation.snapshot]
      using full_range_return owner
  have future := MinervaOrder.Spine.LTS.Reach.single
    (BoundsExpansionIntuit.step_of_return owner _ _ _ returned actual)
  exact negation ⟨returned.2.1⟩ future (full_range_member owner index)

private theorem atom_call (owner : Borrowed Bounds Unit) (bit : Bool)
    (read : decide (BoundsExpansion.Member owner.resource 1#u32) = bit) :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate owner 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, owner, BoundsObservation.restore owner,
          (accessBuffer, valuesBuffer), updated) ∧
      answer.view = owner.resource ∧ answer.index = 1#u32 ∧ answer.outcome = .Ok judgement ∧
      judgement.query = queryFor atomNodes bit 2#usize ∧
      judgement.work.val = (if bit then 3 else 5) ∧
      Intuit.Preserves scratch updated 0 2 ∧
      judgement.truth = (if bit then .Forced else .Neither) := by
  have ready : BoundsObserverCaller.Ready (decide (BoundsExpansion.Member owner.resource 1#u32))
      atomNodes scratch construction evaluation := by simpa only [read] using atom_ready bit
  obtain ⟨answer, updated, judgement, actual, accepted⟩ :=
    (observe_evaluate_accepts_iff owner 1#u32 accessBuffer valuesBuffer atomNodes scratch
      construction evaluation).mpr ready
  obtain ⟨_, _, _, viewEqual, indexEqual, _, success⟩ :=
    observe_evaluate_returned owner owner 1#u32 accessBuffer valuesBuffer atomNodes scratch
      construction evaluation answer (BoundsObservation.restore owner) _ updated actual
  obtain ⟨cells, valid, nonempty, queryActual, _, _, _, queried, worked, preserved, classified⟩ :=
    success judgement accepted
  have cellSize := ((Intuit.Query.new_eq_ok_iff _ _ _ _).mp queryActual).1.2.2.2
  have cellsEqual : cells = 2#usize := by
    change cells.val = 2 at cellSize
    scalar_tac
  subst cells
  erw [read] at queried
  have actualWork := worked.trans
    (atom_work (decide (BoundsExpansion.Member owner.resource 1#u32)))
  erw [read] at actualWork
  have root : Intuit.Evaluation.rootFormula
      (query_checked atomNodes (decide (BoundsExpansion.Member owner.resource 1#u32))
        2#usize valid nonempty queryActual).subject =
        Formula.atom (⟨0, by decide⟩ : Fin 1) := rfl
  erw [root] at classified
  have resourceOwner : (⟨owner.resource, ()⟩ : Borrowed Bounds Unit) = owner := by
    cases owner with | mk resource capability => cases capability; rfl
  rw [resourceOwner] at classified
  refine ⟨answer, updated, judgement, actual, viewEqual, indexEqual, accepted, queried, ?_, preserved, ?_⟩
  · exact actualWork
  · cases bit with
    | false =>
      have absentMember : ¬BoundsExpansion.Member owner.resource 1#u32 := by
        simpa using read
      cases truth : judgement.truth with
      | Forced =>
        have forced : (selectedModel 1#u32).Forces ⟨owner⟩
            (Formula.atom (⟨0, by decide⟩ : Fin 1)) := by
          simpa only [truth, Intuit.ForcesTruth] using classified
        exact False.elim (absentMember forced)
      | Neither => rfl
      | NegationForced =>
        exact False.elim (no_atom_negation owner 1#u32 (by
          simpa only [truth, Intuit.ForcesTruth] using classified))
    | true =>
      have member : BoundsExpansion.Member owner.resource 1#u32 := by simpa using read
      cases truth : judgement.truth with
      | Forced => rfl
      | Neither =>
        have neither : Intuit.ForcesTruth (selectedModel 1#u32) ⟨owner⟩
            (Formula.atom (⟨0, by decide⟩ : Fin 1)) .Neither := by
          simpa only [truth] using classified
        exact False.elim (neither.1 member)
      | NegationForced =>
        exact False.elim (no_atom_negation owner 1#u32 (by
          simpa only [truth, Intuit.ForcesTruth] using classified))

theorem absent_complete_neither :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, absent, BoundsObservation.restore absent,
          (accessBuffer, valuesBuffer), updated) ∧
      answer.view = absent.resource ∧ answer.index = 1#u32 ∧ answer.outcome = .Ok judgement ∧
      judgement.query = queryFor atomNodes false 2#usize ∧ judgement.work.val = 5 ∧
      Intuit.Preserves scratch updated 0 2 ∧ judgement.truth = .Neither := by
  exact atom_call absent false rfl

theorem present_complete_forced :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate present 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, present, BoundsObservation.restore present,
          (accessBuffer, valuesBuffer), updated) ∧
      answer.view = present.resource ∧ answer.index = 1#u32 ∧ answer.outcome = .Ok judgement ∧
      judgement.query = queryFor atomNodes true 2#usize ∧ judgement.work.val = 3 ∧
      Intuit.Preserves scratch updated 0 2 ∧ judgement.truth = .Forced := by
  exact atom_call present true rfl

private theorem call_from_bit (owner : Borrowed Bounds Unit) (nodes : Slice intuit.formula.Node)
    (initial : Slice Bool) (construction evaluation : intuit.error.Limits)
    (result : core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError)
    (updated : Slice Bool)
    (actual : bounds_intuit.evaluate_bit (decide (BoundsExpansion.Member owner.resource 1#u32))
      observerFrame.access observerModel.values nodes initial construction evaluation =
        .ok (result, updated)) :
    bounds_intuit.observe_evaluate owner 1#u32 accessBuffer valuesBuffer nodes initial
      construction evaluation = .ok (⟨owner.resource, 1#u32, result⟩, owner,
        BoundsObservation.restore owner, (accessBuffer, valuesBuffer), updated) := by
  rcases owner with ⟨resource, capability⟩
  cases capability
  have observed : bounds_intuit.evaluate_observed resource 1#u32 accessBuffer valuesBuffer
      nodes initial construction evaluation = .ok
        (⟨resource, 1#u32, result⟩, (accessBuffer, valuesBuffer), updated) := by
    rw [bounds_intuit.evaluate_observed, contains_index_exact resource 1#u32]
    simp only [bind_tc_ok, lift]
    change (do
      let (outcome, final) ← bounds_intuit.evaluate_bit
        (decide (BoundsExpansion.Member resource 1#u32)) observerFrame.access
        observerModel.values nodes initial construction evaluation
      .ok ((⟨resource, 1#u32, outcome⟩ : bounds_intuit.BoundsAnswer),
        (accessBuffer, valuesBuffer), final)) = _
    erw [actual]
    rfl
  rw [bounds_intuit.observe_evaluate, BoundsObservation.observe_exact]
  simp only [bind_tc_ok]
  change (do
    let (answer, buffers, final) ← bounds_intuit.evaluate_observed resource 1#u32
      accessBuffer valuesBuffer nodes initial construction evaluation
    .ok (answer, (⟨resource, ()⟩ : Borrowed Bounds Unit),
      (fun returned : Borrowed Bounds Unit =>
        (⟨returned.resource, ()⟩ : Borrowed Bounds Unit)), buffers, final)) = _
  erw [observed]
  simp only [bind_tc_ok]
  rfl

private def evaluationTag :
    core.result.Result intuit.evaluate.Judgement intuit.error.Refusal →
      core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError
  | .Ok judgement => .Ok judgement
  | .Err refusal => .Err (.Evaluation refusal)

private theorem bit_from_evaluation (bit : Bool) (nodes : Slice intuit.formula.Node)
    (initial : Slice Bool) (construction evaluation : intuit.error.Limits)
    (query : intuit.query.Query)
    (prepared : Constructed nodes bit construction query)
    (result : core.result.Result intuit.evaluate.Judgement intuit.error.Refusal)
    (updated : Slice Bool)
    (actual : intuit.evaluate.Query.evaluate query initial evaluation = .ok (result, updated)) :
    bounds_intuit.evaluate_bit bit observerFrame.access observerModel.values nodes initial
      construction evaluation = .ok (evaluationTag result, updated) := by
  have point : (if bit then (.ok 1#usize : Result Usize) else .ok 0#usize) =
      .ok (if bit then 1#usize else 0#usize) := by cases bit <;> rfl
  rw [bounds_intuit.evaluate_bit, prepared.1]
  simp only [bind_tc_ok]
  rw [prepared.2.1]
  simp only [bind_tc_ok]
  rw [prepared.2.2.1]
  simp only [bind_tc_ok, point]
  rw [prepared.2.2.2]
  simp only [bind_tc_ok]
  cases result <;> rw [actual] <;> rfl

theorem frame_refusal_precedes_later_stages :
    let short : intuit.error.Limits := ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩
    bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer
      (⟨[], by scalar_tac⟩ : Slice intuit.formula.Node) scratch short evaluation =
        .ok (⟨absent.resource, 1#u32, .Err (.Frame (.Refused (.Budget .Worlds)))⟩,
          absent, BoundsObservation.restore absent, (accessBuffer, valuesBuffer), scratch) := by
  intro short
  apply call_from_bit
  rw [bounds_intuit.evaluate_bit]
  have refused : intuit.frame.Frame.new 2#usize observerFrame.access short =
      .ok (.Err (.Refused (.Budget .Worlds))) := rfl
  rw [refused]
  rfl

theorem model_limit_refusal :
    let short : intuit.error.Limits := ⟨2#usize, 0#usize, 3#usize, 8#usize, 32#usize⟩
    bounds_intuit.observe_evaluate present 1#u32 accessBuffer valuesBuffer atomNodes scratch
      short evaluation = .ok
        (⟨present.resource, 1#u32, .Err (.Model (.Refused (.Budget .Atoms)))⟩,
          present, BoundsObservation.restore present, (accessBuffer, valuesBuffer), scratch) := by
  intro short
  apply call_from_bit
  rw [bounds_intuit.evaluate_bit,
    frame_constructed short (by decide) (by decide) (by decide)]
  simp only [bind_tc_ok]
  have refused : intuit.model.Model.new observerFrame 1#usize observerModel.values short =
      .ok (.Err (.Refused (.Budget .Atoms))) := rfl
  rw [refused]
  rfl

theorem empty_formula_refusal :
    bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer
      (⟨[], by scalar_tac⟩ : Slice intuit.formula.Node) scratch construction evaluation =
        .ok (⟨absent.resource, 1#u32, .Err (.Formula (.Rejected .EmptyFormula))⟩,
          absent, BoundsObservation.restore absent, (accessBuffer, valuesBuffer), scratch) := by
  apply call_from_bit
  rw [bounds_intuit.evaluate_bit,
    frame_constructed construction (by decide) (by decide) (by decide)]
  simp only [bind_tc_ok]
  rw [model_constructed construction (by decide) (by decide) (by decide) (by decide)]
  simp only [bind_tc_ok]
  have refused : intuit.formula.Formula.new 1#usize (⟨[], by scalar_tac⟩ : Slice intuit.formula.Node)
      construction = .ok (.Err (.Rejected .EmptyFormula)) := rfl
  rw [refused]
  rfl

theorem malformed_formula_refusal :
    let bad : Slice intuit.formula.Node := ⟨[.Atom 1#usize], by scalar_tac⟩
    ∃ error, bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer bad scratch
      construction evaluation = .ok (⟨absent.resource, 1#u32, .Err (.Formula error)⟩,
        absent, BoundsObservation.restore absent, (accessBuffer, valuesBuffer), scratch) := by
  intro bad
  obtain ⟨result, formulaActual, formulaContract⟩ := Intuit.Formula.construct 1#usize bad construction
  have invalidNodes : ¬Intuit.Formula.Valid 1 bad := by
    intro valid
    have impossible := valid (⟨0, by decide⟩ : Fin bad.val.length)
    change (1 : Nat) < 1 at impossible
    omega
  cases result with
  | Ok formula => exact False.elim (invalidNodes formulaContract.2.2.2.2.1)
  | Err error =>
    refine ⟨error, ?_⟩
    apply call_from_bit
    rw [bounds_intuit.evaluate_bit,
      frame_constructed construction (by decide) (by decide) (by decide)]
    simp only [bind_tc_ok]
    rw [model_constructed construction (by decide) (by decide) (by decide) (by decide)]
    simp only [bind_tc_ok]
    rw [formulaActual]
    rfl

theorem formula_node_limit_refusal :
    let short : intuit.error.Limits := ⟨2#usize, 1#usize, 0#usize, 8#usize, 32#usize⟩
    bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer atomNodes scratch
      short evaluation = .ok
        (⟨absent.resource, 1#u32, .Err (.Formula (.Refused (.Budget .Nodes)))⟩,
          absent, BoundsObservation.restore absent, (accessBuffer, valuesBuffer), scratch) := by
  intro short
  apply call_from_bit
  rw [bounds_intuit.evaluate_bit,
    frame_constructed short (by decide) (by decide) (by decide)]
  simp only [bind_tc_ok]
  rw [model_constructed short (by decide) (by decide) (by decide) (by decide)]
  simp only [bind_tc_ok]
  have refused : intuit.formula.Formula.new 1#usize atomNodes short =
      .ok (.Err (.Refused (.Budget .Nodes))) := rfl
  rw [refused]
  rfl

theorem scratch_refusal_retains_complete_return :
    let short : Slice Bool := ⟨[true], by scalar_tac⟩
    bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer atomNodes short
      construction evaluation = .ok
        (⟨absent.resource, 1#u32, .Err (.Evaluation (.Storage 2#usize 1#usize))⟩,
          absent, BoundsObservation.restore absent, (accessBuffer, valuesBuffer), short) := by
  intro short
  apply call_from_bit
  exact bit_from_evaluation false atomNodes short construction evaluation _ (atom_prepared false)
    (.Err (.Storage 2#usize 1#usize)) short rfl

theorem work_refusal_retains_actual_scratch :
    let short : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 8#usize, 4#usize⟩
    ∃ updated,
      bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction short = .ok (⟨absent.resource, 1#u32, .Err (.Evaluation (.Budget .Work))⟩,
          absent, BoundsObservation.restore absent, (accessBuffer, valuesBuffer), updated) ∧
      Intuit.Preserves scratch updated 0 2 := by
  intro short
  have capacity : Intuit.Evaluation.Capacity (queryFor atomNodes false 2#usize) scratch short := by
    constructor <;> simp [queryFor, observerModel, observerFrame, atomNodes, scratch, short]
  obtain ⟨⟨result, updated⟩, actual, preserved, outcome⟩ :=
    Intuit.Evaluation.run (queryFor atomNodes false 2#usize) observerModel_valid
      (atom_checked false) scratch short capacity
  cases result with
  | Ok judgement =>
    have enough := outcome.2.2.1
    rw [atom_work] at enough
    change (5 : Nat) ≤ 4 at enough
    omega
  | Err refusal =>
    have exactRefusal : refusal = .Budget .Work := outcome.1
    subst refusal
    refine ⟨updated, ?_, preserved⟩
    apply call_from_bit
    exact bit_from_evaluation false atomNodes scratch construction short _ (atom_prepared false)
      (.Err (.Budget .Work)) updated actual

private def negationNodes : Slice intuit.formula.Node :=
  ⟨[.Atom 0#usize, .Bottom, .Imp 0#usize 1#usize], by scalar_tac⟩

private def negationScratch : Slice Bool :=
  ⟨[false, false, false, false, false, false, true], by scalar_tac⟩

private theorem negation_valid : Intuit.Formula.Valid 1 negationNodes := by
  intro ⟨position, inside⟩
  change position < 3 at inside
  have positions : position = 0 ∨ position = 1 ∨ position = 2 := by omega
  rcases positions with rfl | rfl | rfl <;>
    simp [negationNodes, Intuit.Formula.NodeValid]

private theorem negation_formula :
    intuit.formula.Formula.new 1#usize negationNodes construction =
      .ok (.Ok ⟨1#usize, negationNodes⟩) := by
  apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
  exact ⟨rfl, by decide, by decide, by decide, negation_valid, by decide⟩

private theorem negation_query :
    intuit.query.Model.query observerModel ⟨1#usize, negationNodes⟩ 0#usize =
      .ok (.Ok (queryFor negationNodes false 6#usize)) := by
  apply (Intuit.Query.new_eq_ok_iff _ _ _ _).mpr
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, ?_⟩
  change (6 : Nat) ≤ core.num.Usize.MAX.val
  scalar_tac

private abbrev negation_checked :=
  query_checked negationNodes false 6#usize negation_valid (by decide) negation_query

theorem negation_answer_is_intuitionistic :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer negationNodes
        negationScratch construction evaluation =
          .ok (answer, absent, BoundsObservation.restore absent,
            (accessBuffer, valuesBuffer), updated) ∧
      answer.outcome = .Ok judgement ∧ judgement.truth = .NegationForced ∧
      ¬(selectedModel 1#u32).Forces ⟨absent⟩ (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg := by
  have prepared : Constructed negationNodes false construction (queryFor negationNodes false 6#usize) :=
    ⟨frame_constructed construction (by decide) (by decide) (by decide),
      model_constructed construction (by decide) (by decide) (by decide) (by decide),
      negation_formula, negation_query⟩
  have ready : BoundsObserverCaller.Ready false negationNodes negationScratch construction evaluation := by
    refine ⟨_, prepared, observerModel_valid, negation_checked, ?_, ?_⟩
    · constructor <;>
        simp [queryFor, observerModel, observerFrame, negationNodes, negationScratch, evaluation]
    decide
  obtain ⟨answer, updated, judgement, actual, accepted⟩ :=
    (observe_evaluate_accepts_iff absent 1#u32 accessBuffer valuesBuffer negationNodes
      negationScratch construction evaluation).mpr ready
  obtain ⟨_, _, _, _, _, _, success⟩ :=
    observe_evaluate_returned absent absent 1#u32 accessBuffer valuesBuffer negationNodes
      negationScratch construction evaluation answer (BoundsObservation.restore absent) _ updated actual
  obtain ⟨cells, valid, nonempty, queryActual, _, _, _, _, _, _, classified⟩ :=
    success judgement accepted
  have cellSize := ((Intuit.Query.new_eq_ok_iff _ _ _ _).mp queryActual).1.2.2.2
  have cellsEqual : cells = 6#usize := by
    change cells.val = 6 at cellSize
    scalar_tac
  subst cells
  have root : Intuit.Evaluation.rootFormula
      (query_checked negationNodes false 6#usize valid nonempty queryActual).subject =
        (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg := rfl
  erw [root] at classified
  have noNegation := no_atom_negation absent 1#u32
  have doubleNegation : (selectedModel 1#u32).Forces ⟨absent⟩
      (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg.neg := by
    intro future _ negation
    exact no_atom_negation future.state 1#u32 negation
  refine ⟨answer, updated, judgement, actual, accepted, ?_, noNegation⟩
  cases truth : judgement.truth with
  | Forced =>
    exact False.elim (noNegation (by simpa only [truth, Intuit.ForcesTruth] using classified))
  | Neither =>
    have neither : Intuit.ForcesTruth (selectedModel 1#u32) ⟨absent⟩
        (Formula.atom (⟨0, by decide⟩ : Fin 1)).neg .Neither := by
      simpa only [truth] using classified
    exact False.elim (neither.2 doubleNegation)
  | NegationForced => rfl

theorem stale_view_and_index_rejected :
    (∀ result updated, bounds_intuit.evaluate_observed absent.resource 1#u32
      accessBuffer valuesBuffer atomNodes scratch construction evaluation ≠
        .ok (⟨present.resource, 1#u32, result⟩, (accessBuffer, valuesBuffer), updated)) ∧
    (∀ result updated, bounds_intuit.evaluate_observed absent.resource 1#u32
      accessBuffer valuesBuffer atomNodes scratch construction evaluation ≠
        .ok (⟨absent.resource, 0#u32, result⟩, (accessBuffer, valuesBuffer), updated)) := by
  constructor
  · intro result updated returned
    have outcome := (evaluate_observed_returned absent.resource 1#u32 accessBuffer valuesBuffer
      atomNodes scratch construction evaluation _ _ updated returned).2
    have impossible : (1 : Nat) = 0 := congrArg (fun resource : Bounds => resource.pair.right.val) outcome.1
    cases impossible
  · intro result updated returned
    have outcome := (evaluate_observed_returned absent.resource 1#u32 accessBuffer valuesBuffer
      atomNodes scratch construction evaluation _ _ updated returned).2
    have impossible : (0 : Nat) = 1 := congrArg UScalar.val outcome.2.1
    cases impossible

theorem wrong_bit_and_world_rejected :
    (∀ answer updated judgement,
      bounds_intuit.evaluate_observed present.resource 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, (accessBuffer, valuesBuffer), updated) →
      answer.outcome = .Ok judgement → judgement.query.world ≠ 0#usize) ∧
    (∀ answer updated judgement,
      bounds_intuit.evaluate_observed absent.resource 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, (accessBuffer, valuesBuffer), updated) →
      answer.outcome = .Ok judgement → judgement.query.world ≠ 1#usize) := by
  constructor
  · intro answer updated judgement returned accepted wrong
    have summary := (evaluate_observed_returned present.resource 1#u32 accessBuffer valuesBuffer
      atomNodes scratch construction evaluation answer _ updated returned).2
    obtain ⟨cells, _, _, _, _, _, _, queried, _⟩ := summary.2.2.2 judgement accepted
    have selected : judgement.query.world.val = 1 :=
      congrArg (fun query : intuit.query.Query => query.world.val) queried
    rw [wrong] at selected
    cases selected
  · intro answer updated judgement returned accepted wrong
    have summary := (evaluate_observed_returned absent.resource 1#u32 accessBuffer valuesBuffer
      atomNodes scratch construction evaluation answer _ updated returned).2
    obtain ⟨cells, _, _, _, _, _, _, queried, _⟩ := summary.2.2.2 judgement accepted
    have selected : judgement.query.world.val = 0 :=
      congrArg (fun query : intuit.query.Query => query.world.val) queried
    rw [wrong] at selected
    cases selected

theorem canonical_buffers_replace_inputs :
    let incomingAccess : Array Bool 4#usize := Array.make 4#usize [false, false, false, false]
    let incomingValues : Array Bool 2#usize := Array.make 2#usize [true, true]
    ∃ answer updated,
      bounds_intuit.observe_evaluate absent 1#u32 incomingAccess incomingValues atomNodes scratch
        construction evaluation = .ok (answer, absent, BoundsObservation.restore absent,
          (accessBuffer, valuesBuffer), updated) ∧
      accessBuffer ≠ incomingAccess ∧ valuesBuffer ≠ incomingValues := by
  intro incomingAccess incomingValues
  obtain ⟨answer, updated, actual, _⟩ :=
    observe_evaluate_complete absent 1#u32 incomingAccess incomingValues atomNodes scratch
      construction evaluation
  refine ⟨answer, updated, actual, ?_, ?_⟩
  · intro equal
    have impossible := congrArg (fun array : Array Bool 4#usize => array.val) equal
    cases impossible
  · intro equal
    have impossible := congrArg (fun array : Array Bool 2#usize => array.val) equal
    cases impossible

theorem invalid_raw_still_has_complete_answer :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate invalid 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, invalid, BoundsObservation.restore invalid,
          (accessBuffer, valuesBuffer), updated) ∧
      answer.view = invalid.resource ∧ answer.index = 1#u32 ∧ answer.outcome = .Ok judgement ∧
      judgement.query = queryFor atomNodes false 2#usize ∧ judgement.work.val = 5 ∧
      Intuit.Preserves scratch updated 0 2 ∧ judgement.truth = .Neither := by
  exact atom_call invalid false rfl

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.absent_complete_neither' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.absent_complete_neither

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.present_complete_forced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.present_complete_forced

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.frame_refusal_precedes_later_stages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.frame_refusal_precedes_later_stages

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.model_limit_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.model_limit_refusal

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.empty_formula_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.empty_formula_refusal

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.malformed_formula_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.malformed_formula_refusal

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.formula_node_limit_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.formula_node_limit_refusal

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.scratch_refusal_retains_complete_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.scratch_refusal_retains_complete_return

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.work_refusal_retains_actual_scratch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.work_refusal_retains_actual_scratch

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.negation_answer_is_intuitionistic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.negation_answer_is_intuitionistic

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.stale_view_and_index_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.stale_view_and_index_rejected

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.wrong_bit_and_world_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.wrong_bit_and_world_rejected

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.canonical_buffers_replace_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.canonical_buffers_replace_inputs

/-- info: 'Minerva.Verification.Issy.BoundsObserverCallerExamples.invalid_raw_still_has_complete_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverCallerExamples.invalid_raw_still_has_complete_answer

end Minerva.Verification.Issy.BoundsObserverCallerExamples
