import Petri.Execution
import Minerva.Verification.PetriPreparation
import Minerva.Verification.PetriScratchUniformity
import Minerva.Transition.Calibration

/-! Scratch erasure for actual generated preparation and owned handoff calls.
The observation retains the net, complete marking, actual local content and
allowance; candidate scratch remains physically in each generated owner.
Uniformity covers arbitrary generated Decision inputs and legal histories with
the same inputs. It asserts no native or provider-world behavior, LLBC adequacy,
finite quotient, or full public caller correspondence. -/

namespace Minerva.Verification.PetriPreparationUniformity

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Petri
open Minerva.Verification.PetriPreparation

abbrev State := execution.PetriExecution affine.AffineContent

/-- Complete committed fields; scratch remains in the actual owner. -/
def project (source : State) :
    PetriNet × alloc.vec.Vec Std.U64 × affine.AffineContent × Std.U64 :=
  (source.net, source.state.marking, source.state.«local», source.state.remaining)

theorem project_withScratch (source : State) (scratch : Slice Std.U64) :
    project (withScratch source scratch) = project source := rfl

theorem withScratch_shape (source : State) (shape : Petri.Execution.Shape source)
    (scratch : Slice Std.U64) (width : scratch.val.length = source.state.marking.val.length) :
    Petri.Execution.Shape (withScratch source scratch) :=
  ⟨shape.marking, width, shape.arcs⟩

/-- Successful preparation equates the entire returned firing and callback. -/
theorem prepare_ready_equal (source : State) (action : Std.Usize)
    (old₁ old₂ next : Slice Std.U64) (row : PetriTransition)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (left : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining old₁ = ok (.Ok (), next))
    (right : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining old₂ = ok (.Ok (), next)) :
    execution.PetriExecution.prepare (withScratch source old₁) action =
      execution.PetriExecution.prepare (withScratch source old₂) action := by
  have leftReady := prepare_ready (withScratch source old₁) action row next selected left
  have rightReady := prepare_ready (withScratch source old₂) action row next selected right
  rw [leftReady, rightReady]
  congr 2

/-- Refusal restores each real scratch, with equal committed observations. -/
theorem prepare_refused_projection (source : State) (action : Std.Usize)
    (old₁ old₂ next₁ next₂ : Slice Std.U64) (row : PetriTransition)
    (error : execution.PetriSelectionError)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (left : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining old₁ = ok (.Err error, next₁))
    (right : firing.prepare (alloc.vec.Vec.deref source.state.marking)
      row.pre row.post source.state.remaining old₂ = ok (.Err error, next₂)) :
    ∃ back₁ back₂,
      execution.PetriExecution.prepare (withScratch source old₁) action =
        ok (.Err error, back₁) ∧
      execution.PetriExecution.prepare (withScratch source old₂) action =
        ok (.Err error, back₂) ∧
      (∀ returned₁ returned₂, project (back₁ returned₁) = project (back₂ returned₂)) := by
  refine ⟨fun _ => withScratch (withScratch source old₁) next₁,
    fun _ => withScratch (withScratch source old₂) next₂,
    prepare_refused _ action row next₁ error selected left,
    prepare_refused _ action row next₂ error selected right, ?_⟩
  intro returned₁ returned₂
  rfl

/-- Actual owned calls agree on typed outcome and all committed fields. -/
theorem handoff_scratch_uniform (source : State) (shape : Petri.Execution.Shape source)
    (old₁ old₂ : Slice Std.U64)
    (width₁ : old₁.val.length = source.state.marking.val.length)
    (width₂ : old₂.val.length = source.state.marking.val.length)
    (action : Std.Usize) (decision : handoff.Decision) :
    ∃ target₁ target₂ outcome,
      handoff.execute (withScratch source old₁) action decision = ok (target₁, outcome) ∧
      handoff.execute (withScratch source old₂) action decision = ok (target₂, outcome) ∧
      project target₁ = project target₂ ∧
      Petri.Execution.Shape target₁ ∧ Petri.Execution.Shape target₂ := by
  by_cases inside : action.val < source.net.transitions.val.length
  · let row := source.net.transitions.val[action.val]
    have selected : PetriNet.transition source.net action = ok (.Ok row) :=
      transition_inside source.net action inside
    obtain ⟨result, next₁, next₂, left, right, success⟩ :=
      Minerva.Verification.PetriScratchUniformity.prepare_scratch_uniform
        (alloc.vec.Vec.deref source.state.marking) row.pre row.post old₁ old₂
        source.state.remaining (shape.arcs action.val inside).1
        (shape.arcs action.val inside).2 width₁ width₂
    cases result with
    | Err error =>
      have leftRefused := prepare_refused (withScratch source old₁) action row next₁ error selected left
      have rightRefused := prepare_refused (withScratch source old₂) action row next₂ error selected right
      have leftCall : handoff.execute (withScratch source old₁) action decision =
          ok (withScratch (withScratch source old₁) next₁, .Refused error) := by
        simp only [handoff.execute, leftRefused, bind_tc_ok, uncurry_apply_pair]
      have rightCall : handoff.execute (withScratch source old₂) action decision =
          ok (withScratch (withScratch source old₂) next₂, .Refused error) := by
        simp only [handoff.execute, rightRefused, bind_tc_ok, uncurry_apply_pair]
      exact ⟨_, _, .Refused error, leftCall, rightCall, rfl,
        Petri.Execution.execute_shape _ _ (withScratch_shape source shape old₁ width₁)
          action decision _ leftCall,
        Petri.Execution.execute_shape _ _ (withScratch_shape source shape old₂ width₂)
          action decision _ rightCall⟩
    | Ok value =>
      cases value
      have equalNext := success rfl
      subst next₂
      have equalPrepare := prepare_ready_equal source action old₁ old₂ next₁ row selected left right
      have equalCall : handoff.execute (withScratch source old₁) action decision =
          handoff.execute (withScratch source old₂) action decision := by
        unfold handoff.execute
        rw [equalPrepare]
      obtain ⟨target, outcome, returned, specification⟩ :=
        Petri.Execution.execute_spec (withScratch source old₁)
          (withScratch_shape source shape old₁ width₁) action decision
      have returned₂ := equalCall.symm.trans returned
      exact ⟨target, target, outcome, returned, returned₂, rfl,
        specification.shape (withScratch_shape source shape old₁ width₁),
        Petri.Execution.execute_shape _ _ (withScratch_shape source shape old₂ width₂)
          action decision _ returned₂⟩
  · have outside : source.net.transitions.val.length ≤ action.val := Nat.le_of_not_gt inside
    have leftRefused := prepare_outside (withScratch source old₁) action outside
    have rightRefused := prepare_outside (withScratch source old₂) action outside
    have leftCall : handoff.execute (withScratch source old₁) action decision =
        ok (withScratch source old₁, .Refused .Action) := by
      simp only [handoff.execute, leftRefused, bind_tc_ok, uncurry_apply_pair]
    have rightCall : handoff.execute (withScratch source old₂) action decision =
        ok (withScratch source old₂, .Refused .Action) := by
      simp only [handoff.execute, rightRefused, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, _, .Refused .Action, leftCall, rightCall, rfl,
      withScratch_shape source shape old₁ width₁, withScratch_shape source shape old₂ width₂⟩

theorem source_of_project_equal (left right : State) (same : project left = project right) :
    withScratch left (alloc.vec.Vec.deref right.state.candidate) = right := by
  cases left with
  | mk net₁ state₁ =>
    cases right with
    | mk net₂ state₂ =>
      cases state₁ with
      | mk marking₁ candidate₁ local₁ remaining₁ =>
        cases state₂ with
        | mk marking₂ candidate₂ local₂ remaining₂ =>
          simp only [project, Prod.mk.injEq] at same
          rcases same with ⟨rfl, rfl, rfl, rfl⟩
          rfl

/-- Events retain actual typed replies, separate from their invocation keys. -/
abbrev Event := (Std.Usize × handoff.Decision) × handoff.Handoff

def calls : MinervaOrder.Spine.LTS State Event where
  step first event last := handoff.execute first event.1.1 event.1.2 = ok (last, event.2)

/-- This compares legal generated calls; it establishes no native availability. -/
theorem calls_uniform : Minerva.Transition.Calibration.Uniform calls Petri.Execution.Shape
    project Prod.fst Prod.snd := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ shape₁ shape₂ sameStart left right sameInput
  rcases event₁ with ⟨⟨action₁, decision₁⟩, outcome₁⟩
  rcases event₂ with ⟨⟨action₂, decision₂⟩, outcome₂⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj sameInput
  have sameOwner := source_of_project_equal first₁ first₂ sameStart
  have markingEqual : first₁.state.marking = first₂.state.marking :=
    congrArg (fun value => value.2.1) sameStart
  have width₂ : (alloc.vec.Vec.deref first₂.state.candidate).val.length =
      first₁.state.marking.val.length := shape₂.scratch.trans (congrArg (fun v => v.val.length) markingEqual).symm
  obtain ⟨target₁, target₂, outcome, returned₁, returned₂, sameTarget, _, _⟩ :=
    handoff_scratch_uniform first₁ shape₁ (alloc.vec.Vec.deref first₁.state.candidate)
      (alloc.vec.Vec.deref first₂.state.candidate) shape₁.scratch width₂ action₁ decision₁
  change handoff.execute first₁ action₁ decision₁ = ok (last₁, outcome₁) at left
  change handoff.execute first₂ action₁ decision₁ = ok (last₂, outcome₂) at right
  have original : withScratch first₁ (alloc.vec.Vec.deref first₁.state.candidate) = first₁ := rfl
  rw [original, left] at returned₁
  rw [sameOwner, right] at returned₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.inj returned₁)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.inj returned₂)
  exact ⟨sameTarget, rfl⟩

theorem calls_closed {first last : State} {event : Event}
    (shape : Petri.Execution.Shape first) (legal : calls.step first event last) :
    Petri.Execution.Shape last :=
  Petri.Execution.execute_shape first last shape event.1.1 event.1.2 event.2 legal

/-- Scratch erasure survives every legal generated history under this interface. -/
theorem histories_agree {first₁ last₁ first₂ last₂ : State} {word₁ word₂ : List Event}
    (left : calls.Path word₁ first₁ last₁) (right : calls.Path word₂ first₂ last₂)
    (shape₁ : Petri.Execution.Shape first₁) (shape₂ : Petri.Execution.Shape first₂)
    (sameStart : project first₁ = project first₂)
    (sameInputs : word₁.map Prod.fst = word₂.map Prod.fst) :
    word₁.map Prod.snd = word₂.map Prod.snd ∧ project last₁ = project last₂ :=
  Minerva.Transition.Calibration.paths_agree calls Petri.Execution.Shape project Prod.fst Prod.snd
    calls_uniform calls_closed left right shape₁ shape₂ sameStart sameInputs

/-- Actual refusal callbacks may return different complete owners. -/
theorem disabled_restores_distinct_owners (source : State) (action : Std.Usize)
    (row : PetriTransition) (old₁ old₂ : Slice Std.U64)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (preWidth : row.pre.val.length = source.state.marking.val.length)
    (postWidth : row.post.val.length = source.state.marking.val.length)
    (width₁ : old₁.val.length = source.state.marking.val.length)
    (width₂ : old₂.val.length = source.state.marking.val.length)
    (disabled : ¬Available (alloc.vec.Vec.deref source.state.marking) row.pre)
    (different : old₁ ≠ old₂) :
    ∃ back₁ back₂,
      execution.PetriExecution.prepare (withScratch source old₁) action = ok (.Err .Disabled, back₁) ∧
      execution.PetriExecution.prepare (withScratch source old₂) action = ok (.Err .Disabled, back₂) ∧
      project (back₁ (.Err .Disabled)) = project (back₂ (.Err .Disabled)) ∧
      back₁ (.Err .Disabled) ≠ back₂ (.Err .Disabled) := by
  obtain ⟨left, right, _⟩ :=
    Minerva.Verification.PetriScratchUniformity.disabled_scratch_not_erased
      (alloc.vec.Vec.deref source.state.marking) row.pre row.post old₁ old₂ source.state.remaining
      preWidth postWidth width₁ width₂ disabled different
  refine ⟨fun _ => withScratch source old₁, fun _ => withScratch source old₂,
    prepare_refused _ action row old₁ .Disabled selected left,
    prepare_refused _ action row old₂ .Disabled selected right, rfl, ?_⟩
  intro equalOwners
  apply different
  exact congrArg (fun owner : State => alloc.vec.Vec.deref owner.state.candidate) equalOwners

/-- Retaining the allowance is necessary even when the input only cancels. -/
theorem allowance_changes_handoff (source : State) (action : Std.Usize) (row : PetriTransition)
    (selected : PetriNet.transition source.net action = ok (.Ok row))
    (preWidth : row.pre.val.length = source.state.marking.val.length)
    (postWidth : row.post.val.length = source.state.marking.val.length)
    (scratchWidth : source.state.candidate.val.length = source.state.marking.val.length)
    (available : Available (alloc.vec.Vec.deref source.state.marking) row.pre)
    (fits : ∀ i, i < source.state.marking.val.length →
      balance (alloc.vec.Vec.deref source.state.marking) row.pre row.post i ≤ U64.max) :
    ∃ target₀ target₁,
      handoff.execute { source with state := { source.state with remaining := 0#u64 } }
        action .Cancel = ok (target₀, .Refused .Budget) ∧
      handoff.execute { source with state := { source.state with remaining := 1#u64 } }
        action .Cancel = ok (target₁, .Cancelled) := by
  obtain ⟨exhausted, next, ready⟩ :=
    Minerva.Verification.PetriScratchUniformity.budget_changes_outcome
      (alloc.vec.Vec.deref source.state.marking) row.pre row.post
      (alloc.vec.Vec.deref source.state.candidate) preWidth postWidth scratchWidth available fits
  let source₀ : State := { source with state := { source.state with remaining := 0#u64 } }
  let source₁ : State := { source with state := { source.state with remaining := 1#u64 } }
  have refused := prepare_refused source₀ action row
    (alloc.vec.Vec.deref source.state.candidate) .Budget selected exhausted
  have prepared := prepare_ready source₁ action row next selected ready
  refine ⟨withScratch source₀ (alloc.vec.Vec.deref source.state.candidate),
    withScratch source₁ next, ?_, ?_⟩
  · change handoff.execute source₀ action .Cancel = _
    simp only [handoff.execute, refused, bind_tc_ok, uncurry_apply_pair]
  · change handoff.execute source₁ action .Cancel = _
    simp only [handoff.execute, prepared, bind_tc_ok, uncurry_apply_pair, restore]
    rfl

end Minerva.Verification.PetriPreparationUniformity

/-- info: 'Minerva.Verification.PetriPreparationUniformity.prepare_ready_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.prepare_ready_equal
/-- info: 'Minerva.Verification.PetriPreparationUniformity.prepare_refused_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.prepare_refused_projection
/-- info: 'Minerva.Verification.PetriPreparationUniformity.handoff_scratch_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.handoff_scratch_uniform
/-- info: 'Minerva.Verification.PetriPreparationUniformity.calls_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.calls_uniform
/-- info: 'Minerva.Verification.PetriPreparationUniformity.calls_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.calls_closed
/-- info: 'Minerva.Verification.PetriPreparationUniformity.histories_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.histories_agree
/-- info: 'Minerva.Verification.PetriPreparationUniformity.disabled_restores_distinct_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.disabled_restores_distinct_owners
/-- info: 'Minerva.Verification.PetriPreparationUniformity.allowance_changes_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.allowance_changes_handoff


/-- info: 'Minerva.Verification.PetriPreparationUniformity.project_withScratch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.project_withScratch

/-- info: 'Minerva.Verification.PetriPreparationUniformity.withScratch_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.withScratch_shape

/-- info: 'Minerva.Verification.PetriPreparationUniformity.source_of_project_equal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformity.source_of_project_equal
