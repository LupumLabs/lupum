import Petri.AffineExecution
import MinervaOrder.PetriSacrumFusion

/-! Typed requests retain the generated owner and the shared controller/plant history. -/

namespace Petri.Fusion

open Aeneas Aeneas.Std Result WP
open minerva.metis.petri
open MinervaOrder.PetriNet
open Petri.Execution Petri.AffineExecution

abbrev State := fusion.Execution

def index : fusion.ControllerAction → Std.Usize
  | .Grant => 0#usize
  | .Acknowledge => 2#usize

inductive ControllerSpec (source : Petri.Execution.State) (command : fusion.ControllerAction) :
    Bool → Petri.Execution.State → hybrid.Handoff → Prop where
  | refused (commit : Bool) (error : execution.PetriSelectionError) (scratch : Slice Std.U64)
      (prepared : Preparation source (index command) (.Err error) scratch) :
      ControllerSpec source command commit (withScratch source scratch) (.Refused (.Selection error))
  | cancelled (scratch : Slice Std.U64)
      (prepared : Preparation source (index command) (.Ok ()) scratch) :
      ControllerSpec source command false (withScratch source scratch) .Cancelled
  | committed (scratch : Slice Std.U64) (remaining : Std.U64)
      (prepared : Preparation source (index command) (.Ok ()) scratch)
      (charged : remaining.val + 1 = source.state.remaining.val) :
      ControllerSpec source command true (committed source scratch source.state.«local» remaining)
        (.Committed source.state.«local»)

theorem controller_spec (source : Petri.Execution.State) (shape : Shape source)
    (command : fusion.ControllerAction) (commit : Bool) :
    ∃ target outcome, fusion.controller source command commit = ok (target, outcome) ∧
      ControllerSpec source command commit target outcome := by
  have indexed : fusion.ControllerAction.index command = ok (index command) := by cases command <;> rfl
  by_cases inside : (index command).val < source.net.transitions.val.length
  · let transition := source.net.transitions.val[(index command).val]
    have selected : source.net.transitions.val[(index command).val]? = some transition :=
      List.getElem?_eq_getElem inside
    obtain ⟨_, lookedUp, rfl⟩ := spec_imp_exists
      (Slice.index_usize_spec source.net.transitions (index command) inside)
    have allowed : ¬index command >= Slice.len source.net.transitions := by simpa using inside
    have lookup : PetriNet.transition source.net (index command) = ok (.Ok transition) := by
      simp [PetriNet.transition, allowed, lookedUp, transition]
    obtain ⟨result, scratch, returned, prepared⟩ := dense_preparation source (index command) transition
      selected (shape.arcs _ inside).1 (shape.arcs _ inside).2 shape.scratch
    unfold fusion.controller execution.PetriExecution.prepare
    simp only [indexed, lookup, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
    erw [returned]
    simp only [bind_tc_ok, uncurry_apply_pair]
    cases result with
    | Err error => exact ⟨_, _, rfl, .refused commit error scratch prepared⟩
    | Ok value =>
      cases value
      cases commit with
      | false => exact ⟨_, _, rfl, .cancelled scratch prepared⟩
      | true =>
        have budget : source.state.remaining ≠ 0#u64 := by cases prepared; assumption
        have positive : 1 ≤ source.state.remaining.val := by scalar_tac
        obtain ⟨remaining, decremented, amount⟩ := spec_imp_exists
          (U64.sub_spec (x := source.state.remaining) (y := 1#u64) (by simpa using positive))
        refine ⟨_, _, ?_, .committed scratch remaining prepared (by scalar_tac)⟩
        simp [execution.PetriFiring.preserve, execution.ExecutionState.commit_firing,
          core.mem.replace, core.mem.swap, decremented, committed, vector]
  · refine ⟨source, .Refused (.Selection .Action), ?_, ?_⟩
    · simp [fusion.controller, indexed, execution.PetriExecution.prepare, PetriNet.transition, not_lt.mp inside]
    · simpa [withScratch, vector, row, alloc.vec.Vec.deref] using
        (ControllerSpec.refused (source := source) (command := command) commit .Action
          (row source.state.candidate) (.action (not_lt.mp inside)))

def RequestValid : fusion.Request → Prop
  | .Controller _ | .Reset => True
  | .Delay duration => DurationValid duration

inductive Dispatch (source : State) : fusion.Request → Bool → State → hybrid.Handoff → Prop where
  | controller {command commit target outcome}
      (specification : ControllerSpec source.inner command commit target outcome) :
      Dispatch source (.Controller command) commit ⟨target⟩ outcome
  | reset {commit target outcome}
      (specification : Petri.AffineExecution.HandoffSpec source.inner (.Reset 1#usize) commit target outcome) :
      Dispatch source .Reset commit ⟨target⟩ outcome
  | delay {duration commit target outcome}
      (specification : Petri.AffineExecution.HandoffSpec source.inner (.Delay duration) commit target outcome) :
      Dispatch source (.Delay duration) commit ⟨target⟩ outcome

theorem execute_spec (source : State) (shape : Shape source.inner)
    (valid : ContentValid source.inner.state.«local») (request : fusion.Request)
    (requestValid : RequestValid request) (commit : Bool) :
    ∃ target outcome, fusion.Execution.execute source request commit =
      ok (target, ⟨request, commit, outcome⟩) ∧ Dispatch source request commit target outcome := by
  cases request with
  | Controller command =>
    obtain ⟨target, outcome, returned, specification⟩ := controller_spec source.inner shape command commit
    exact ⟨⟨target⟩, outcome, by simp [fusion.Execution.execute, returned], .controller specification⟩
  | Reset =>
    obtain ⟨target, outcome, returned, specification⟩ := execute_reset_spec source.inner shape 1#usize commit
    exact ⟨⟨target⟩, outcome, by simp [fusion.Execution.execute, returned], .reset specification⟩
  | Delay duration =>
    obtain ⟨target, outcome, returned, specification⟩ :=
      execute_delay_spec source.inner valid duration requestValid.denominator commit
    exact ⟨⟨target⟩, outcome, by simp [fusion.Execution.execute, returned], .delay specification⟩

theorem execute_result (source target : State) (shape : Shape source.inner)
    (valid : ContentValid source.inner.state.«local») (request : fusion.Request)
    (requestValid : RequestValid request) (commit : Bool) (record : fusion.Record)
    (returned : fusion.Execution.execute source request commit = ok (target, record)) :
    record.request = request ∧ record.commit = commit ∧
      Dispatch source request commit target record.outcome := by
  obtain ⟨actual, outcome, computed, specification⟩ := execute_spec source shape valid request requestValid commit
  rw [returned] at computed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.inj computed)
  exact ⟨rfl, rfl, specification⟩

theorem ControllerSpec.shape {source target : Petri.Execution.State} {command commit outcome}
    (specification : ControllerSpec source command commit target outcome) (shape : Shape source) :
    Shape target := by
  cases specification with
  | refused _ _ _ prepared | cancelled _ prepared =>
    exact ⟨shape.marking, prepared.width shape, shape.arcs⟩
  | committed scratch remaining prepared charged =>
    have width := prepared.width shape
    exact ⟨width.trans shape.marking, width.symm,
      fun i h => ⟨(shape.arcs i h).1.trans width.symm, (shape.arcs i h).2.trans width.symm⟩⟩

theorem Dispatch.shape {source target : State} {request commit outcome}
    (specification : Dispatch source request commit target outcome) (shape : Shape source.inner) :
    Shape target.inner := by
  cases specification with
  | controller specification => exact specification.shape shape
  | reset specification | delay specification => exact specification.shape shape

theorem Dispatch.content {source target : State} {request commit outcome}
    (specification : Dispatch source request commit target outcome)
    (valid : ContentValid source.inner.state.«local») (requestValid : RequestValid request) :
    ContentValid target.inner.state.«local» := by
  cases specification with
  | controller specification => cases specification <;> exact valid
  | reset specification => exact specification.content valid trivial
  | delay specification => exact specification.content valid requestValid

theorem Dispatch.refusal_frame {source target : State} {request commit outcome}
    (specification : Dispatch source request commit target outcome)
    (notCommitted : ∀ retired, outcome ≠ .Committed retired) : CommittedFrame source.inner target.inner := by
  cases specification with
  | controller specification => cases specification <;> simp_all [CommittedFrame, withScratch]
  | reset specification | delay specification => exact specification.refusal_frame notCommitted

def firings (request : fusion.Request) (outcome : hybrid.Handoff) : ℕ :=
  match outcome, request with
  | .Committed _, .Controller _ | .Committed _, .Reset => 1
  | _, _ => 0

theorem Dispatch.budget {source target : State} {request commit outcome}
    (specification : Dispatch source request commit target outcome) :
    target.inner.state.remaining.val + firings request outcome = source.inner.state.remaining.val := by
  cases specification with
  | controller specification => cases specification <;> simp_all [firings, withScratch, committed]
  | reset specification | delay specification =>
    cases specification <;> simp_all [firings, withScratch, committed, withLocal]

end Petri.Fusion

/-- info: 'Petri.Fusion.controller_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.controller_spec
/-- info: 'Petri.Fusion.execute_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.execute_spec
/-- info: 'Petri.Fusion.execute_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.execute_result
/-- info: 'Petri.Fusion.ControllerSpec.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.ControllerSpec.shape
/-- info: 'Petri.Fusion.Dispatch.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Dispatch.shape
/-- info: 'Petri.Fusion.Dispatch.content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Dispatch.content
/-- info: 'Petri.Fusion.Dispatch.refusal_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Dispatch.refusal_frame
/-- info: 'Petri.Fusion.Dispatch.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Fusion.Dispatch.budget
