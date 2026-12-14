import Petri.Firing

/-! The owned caller reconstructs the execution through the generated borrow return. -/

namespace Petri.Execution

open Aeneas Aeneas.Std Result WP
open minerva.metis.petri

abbrev State := execution.PetriExecution affine.AffineContent

def row (values : alloc.vec.Vec Std.U64) : Slice Std.U64 := alloc.vec.Vec.deref values

def vector (values : Slice Std.U64) : alloc.vec.Vec Std.U64 := ⟨values.val, values.property⟩

private theorem deref_mut_eq (values : alloc.vec.Vec Std.U64) :
    alloc.vec.Vec.deref_mut values = (row values, vector) := rfl

structure Shape (state : State) : Prop where
  marking : state.state.marking.val.length = state.net.initial.val.length
  scratch : state.state.candidate.val.length = state.state.marking.val.length
  arcs : ∀ i (h : i < state.net.transitions.val.length),
    state.net.transitions.val[i].pre.val.length = state.state.marking.val.length ∧
    state.net.transitions.val[i].post.val.length = state.state.marking.val.length

def withScratch (state : State) (scratch : Slice Std.U64) : State :=
  { state with state := { state.state with candidate := vector scratch } }

def committed (state : State) (scratch : Slice Std.U64)
    (replacement : affine.AffineContent) (remaining : Std.U64) : State :=
  { net := state.net, state :=
    { marking := vector scratch, candidate := state.state.marking,
      «local» := replacement, remaining } }

inductive Preparation (state : State) (action : Std.Usize) :
    core.result.Result Unit execution.PetriSelectionError → Slice Std.U64 → Prop where
  | action (outside : state.net.transitions.val.length ≤ action.val) :
      Preparation state action (.Err .Action) (row state.state.candidate)
  | disabled (transition : PetriTransition)
      (selected : state.net.transitions.val[action.val]? = some transition)
      (unavailable : ¬Available (row state.state.marking) transition.pre) :
      Preparation state action (.Err .Disabled) (row state.state.candidate)
  | budget (transition : PetriTransition)
      (selected : state.net.transitions.val[action.val]? = some transition)
      (available : Available (row state.state.marking) transition.pre)
      (exhausted : state.state.remaining = 0#u64) :
      Preparation state action (.Err .Budget) (row state.state.candidate)
  | overflow (transition : PetriTransition) (scratch : Slice Std.U64) (place : Std.Usize)
      (selected : state.net.transitions.val[action.val]? = some transition)
      (available : Available (row state.state.marking) transition.pre)
      (budget : state.state.remaining ≠ 0#u64)
      (inside : place.val < state.state.marking.val.length)
      (exceeds : U64.max < balance (row state.state.marking) transition.pre transition.post place.val)
      (written : WrittenPrefix (row state.state.marking) transition.pre transition.post
        (row state.state.candidate) scratch place.val) :
      Preparation state action (.Err (.Overflow place)) scratch
  | ready (transition : PetriTransition) (scratch : Slice Std.U64)
      (selected : state.net.transitions.val[action.val]? = some transition)
      (available : Available (row state.state.marking) transition.pre)
      (budget : state.state.remaining ≠ 0#u64)
      (written : WrittenPrefix (row state.state.marking) transition.pre transition.post
        (row state.state.candidate) scratch state.state.marking.val.length) :
      Preparation state action (.Ok ()) scratch

inductive HandoffSpec (state : State) (action : Std.Usize) :
    handoff.Decision → State → handoff.Handoff → Prop where
  | refused (decision : handoff.Decision) (error : execution.PetriSelectionError)
      (scratch : Slice Std.U64) (prepared : Preparation state action (.Err error) scratch) :
      HandoffSpec state action decision (withScratch state scratch) (.Refused error)
  | cancelled (scratch : Slice Std.U64)
      (prepared : Preparation state action (.Ok ()) scratch) :
      HandoffSpec state action .Cancel (withScratch state scratch) .Cancelled
  | failed (scratch : Slice Std.U64)
      (prepared : Preparation state action (.Ok ()) scratch) :
      HandoffSpec state action (.Apply (.Err ())) (withScratch state scratch) .ProviderFailed
  | committed (scratch : Slice Std.U64) (replacement : affine.AffineContent) (remaining : Std.U64)
      (prepared : Preparation state action (.Ok ()) scratch)
      (charged : remaining.val + 1 = state.state.remaining.val) :
      HandoffSpec state action (.Apply (.Ok replacement)) (committed state scratch replacement remaining)
        (.Committed state.state.«local»)

theorem dense_preparation (state : State) (action : Std.Usize)
    (transition : PetriTransition)
    (selected : state.net.transitions.val[action.val]? = some transition)
    (preWidth : transition.pre.val.length = state.state.marking.val.length)
    (postWidth : transition.post.val.length = state.state.marking.val.length)
    (scratchWidth : state.state.candidate.val.length = state.state.marking.val.length) :
    ∃ result scratch,
      firing.prepare (row state.state.marking) transition.pre transition.post
        state.state.remaining (row state.state.candidate) = ok (result, scratch) ∧
      Preparation state action result scratch := by
  obtain ⟨⟨result, scratch⟩, returned, disabled, exhausted, prepared⟩ :=
    Petri.prepare_spec (row state.state.marking) transition.pre transition.post
      (row state.state.candidate) state.state.remaining preWidth postWidth scratchWidth
  by_cases available : Available (row state.state.marking) transition.pre
  · by_cases budget : state.state.remaining = 0#u64
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (exhausted available budget)
      exact ⟨_, _, returned, .budget transition selected available budget⟩
    · have specification := prepared available budget
      cases result with
      | Ok value =>
        cases value
        exact ⟨_, _, returned, .ready transition scratch selected available budget specification⟩
      | Err error =>
        cases error <;> simp only [FiringResult] at specification
        case Overflow place =>
          exact ⟨_, _, returned, .overflow transition scratch place selected available budget
            specification.1 specification.2.1 specification.2.2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (disabled available)
    exact ⟨_, _, returned, .disabled transition selected available⟩

theorem execute_spec (state : State) (shape : Shape state) (action : Std.Usize)
    (decision : handoff.Decision) :
    ∃ target outcome, handoff.execute state action decision = ok (target, outcome) ∧
      HandoffSpec state action decision target outcome := by
  by_cases inside : action.val < state.net.transitions.val.length
  · let transition := state.net.transitions.val[action.val]
    have selected : state.net.transitions.val[action.val]? = some transition :=
      List.getElem?_eq_getElem inside
    obtain ⟨_, indexed, rfl⟩ := spec_imp_exists
      (Slice.index_usize_spec state.net.transitions action inside)
    have allowed : ¬action >= Slice.len state.net.transitions := by simpa using inside
    have lookup : PetriNet.transition state.net action = ok (.Ok transition) := by
      simp [PetriNet.transition, allowed, indexed, transition]
    obtain ⟨result, scratch, returned, prepared⟩ := dense_preparation state action transition
      selected (shape.arcs action.val inside).1 (shape.arcs action.val inside).2 shape.scratch
    unfold handoff.execute execution.PetriExecution.prepare
    simp only [lookup, bind_tc_ok, deref_mut_eq, lift, uncurry_apply_pair]
    erw [returned]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases result with
    | Err error =>
      exact ⟨_, _, rfl, .refused decision error scratch prepared⟩
    | Ok value =>
      cases value
      have budget : state.state.remaining ≠ 0#u64 := by cases prepared; assumption
      cases decision with
      | Cancel => exact ⟨_, _, rfl, .cancelled scratch prepared⟩
      | Apply result =>
        simp only [execution.PetriFiring.apply, execution.ExecutionState.commit_firing,
          handoff.execute.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64SharedAffineContentUsizeResultAffineContentTuple.call_once,
          bind_tc_ok, uncurry_apply_pair]
        cases result with
        | Err error =>
          cases error
          exact ⟨_, _, rfl, .failed scratch prepared⟩
        | Ok replacement =>
          have positive : 1 ≤ state.state.remaining.val := by scalar_tac
          obtain ⟨remaining, decremented, amount⟩ := spec_imp_exists
            (U64.sub_spec (x := state.state.remaining) (y := 1#u64) (by simpa using positive))
          simp only [core.mem.replace, core.mem.swap]
          rw [decremented]
          exact ⟨_, _, rfl, .committed scratch replacement remaining prepared (by scalar_tac)⟩
  · have outside : action >= Slice.len state.net.transitions := by simpa using not_lt.mp inside
    refine ⟨state, .Refused .Action, ?_, ?_⟩
    · simp [handoff.execute, execution.PetriExecution.prepare, PetriNet.transition, outside]
    · simpa [withScratch, vector, row, alloc.vec.Vec.deref] using
        (HandoffSpec.refused (state := state) (action := action) decision .Action (row state.state.candidate)
          (.action (not_lt.mp inside)))

theorem execute_result (state target : State) (shape : Shape state) (action : Std.Usize)
    (decision : handoff.Decision) (outcome : handoff.Handoff)
    (returned : handoff.execute state action decision = ok (target, outcome)) :
    HandoffSpec state action decision target outcome := by
  obtain ⟨target', outcome', actual, specification⟩ := execute_spec state shape action decision
  rw [returned] at actual
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.inj actual)
  exact specification

theorem Preparation.width {state : State} {action : Std.Usize}
    {result : core.result.Result Unit execution.PetriSelectionError} {scratch : Slice Std.U64}
    (prepared : Preparation state action result scratch) (shape : Shape state) :
    scratch.val.length = state.state.marking.val.length := by
  cases prepared with
  | action _ | disabled _ _ _ | budget _ _ _ _ => exact shape.scratch
  | overflow _ _ _ _ _ _ _ _ written | ready _ _ _ _ _ written => exact written.width

theorem HandoffSpec.shape {state target : State} {action : Std.Usize}
    {decision : handoff.Decision} {outcome : handoff.Handoff}
    (specification : HandoffSpec state action decision target outcome) (shape : Shape state) :
    Shape target := by
  cases specification with
  | refused _ _ _ prepared | cancelled _ prepared | failed _ prepared =>
    exact ⟨shape.marking, prepared.width shape, shape.arcs⟩
  | committed scratch replacement remaining prepared charged =>
    have width := prepared.width shape
    refine ⟨width.trans shape.marking, width.symm, ?_⟩
    intro i h
    exact ⟨(shape.arcs i h).1.trans width.symm, (shape.arcs i h).2.trans width.symm⟩

def CommittedFrame (source target : State) : Prop :=
  target.net = source.net ∧ target.state.marking = source.state.marking ∧
    target.state.«local» = source.state.«local» ∧ target.state.remaining = source.state.remaining

theorem HandoffSpec.refusal_frame {source target : State} {action : Std.Usize}
    {decision : handoff.Decision} {outcome : handoff.Handoff}
    (specification : HandoffSpec source action decision target outcome)
    (notCommitted : ∀ retired, outcome ≠ .Committed retired) : CommittedFrame source target := by
  cases specification <;> simp_all [CommittedFrame, withScratch]

theorem execute_shape (source target : State) (shape : Shape source) (action : Std.Usize)
    (decision : handoff.Decision) (outcome : handoff.Handoff)
    (returned : handoff.execute source action decision = ok (target, outcome)) : Shape target :=
  (execute_result source target shape action decision outcome returned).shape shape

theorem execute_context (source target : State) (shape : Shape source) (action : Std.Usize)
    (decision : handoff.Decision) (outcome : handoff.Handoff)
    (returned : handoff.execute source action decision = ok (target, outcome)) :
    target.net = source.net ∧ target.state.marking.val.length = source.state.marking.val.length := by
  have specification := execute_result source target shape action decision outcome returned
  have sameNet : target.net = source.net := by cases specification <;> rfl
  exact ⟨sameNet, (specification.shape shape).marking.trans
    (by rw [sameNet, ← shape.marking])⟩

theorem execute_refusal_frame (source target : State) (shape : Shape source) (action : Std.Usize)
    (decision : handoff.Decision) (outcome : handoff.Handoff)
    (returned : handoff.execute source action decision = ok (target, outcome))
    (notCommitted : ∀ retired, outcome ≠ .Committed retired) : CommittedFrame source target :=
  (execute_result source target shape action decision outcome returned).refusal_frame notCommitted

theorem execute_committed (source target : State) (shape : Shape source) (action : Std.Usize)
    (decision : handoff.Decision) (retired : affine.AffineContent)
    (returned : handoff.execute source action decision = ok (target, .Committed retired)) :
    target.net = source.net ∧ target.state.candidate = source.state.marking ∧
      retired = source.state.«local» ∧ target.state.remaining.val + 1 = source.state.remaining.val ∧
      decision = .Apply (.Ok target.state.«local») ∧
      ∃ transition, source.net.transitions.val[action.val]? = some transition ∧
        Available (row source.state.marking) transition.pre ∧
        WrittenPrefix (row source.state.marking) transition.pre transition.post
          (row source.state.candidate) (row target.state.marking) source.state.marking.val.length := by
  have specification := execute_result source target shape action decision (.Committed retired) returned
  cases specification with
  | committed scratch replacement remaining prepared charged =>
    cases prepared with
    | ready transition scratch selected available budget written =>
      exact ⟨rfl, rfl, rfl, charged, rfl, transition, selected, available, written⟩

theorem execute_then_spec (source : State) (shape : Shape source) (action : Std.Usize)
    (decision : handoff.Decision) (nextAction : State → Std.Usize)
    (nextDecision : State → handoff.Decision) :
    ∃ middle first target last,
      handoff.execute source action decision = ok (middle, first) ∧
      handoff.execute middle (nextAction middle) (nextDecision middle) = ok (target, last) ∧
      HandoffSpec source action decision middle first ∧
      HandoffSpec middle (nextAction middle) (nextDecision middle) target last ∧ Shape target := by
  obtain ⟨middle, first, firstReturned, firstSpec⟩ := execute_spec source shape action decision
  have middleShape := firstSpec.shape shape
  obtain ⟨target, last, lastReturned, lastSpec⟩ :=
    execute_spec middle middleShape (nextAction middle) (nextDecision middle)
  exact ⟨middle, first, target, last, firstReturned, lastReturned, firstSpec, lastSpec,
    lastSpec.shape middleShape⟩

end Petri.Execution

/-- info: 'Petri.Execution.dense_preparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.dense_preparation

/-- info: 'Petri.Execution.execute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.execute_spec

/-- info: 'Petri.Execution.execute_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.execute_result

/-- info: 'Petri.Execution.Preparation.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.Preparation.width

/-- info: 'Petri.Execution.HandoffSpec.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.HandoffSpec.shape

/-- info: 'Petri.Execution.HandoffSpec.refusal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.HandoffSpec.refusal_frame

/-- info: 'Petri.Execution.execute_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.execute_shape

/-- info: 'Petri.Execution.execute_context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.execute_context

/-- info: 'Petri.Execution.execute_refusal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.execute_refusal_frame

/-- info: 'Petri.Execution.execute_committed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.execute_committed

/-- info: 'Petri.Execution.execute_then_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.execute_then_spec
