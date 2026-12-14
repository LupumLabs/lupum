import Minerva.Verification.PetriPreparationUniformity
import Minerva.Verification.PetriAffinePassage.Fixtures

/-! Concrete generated owners inhabit the refusal and allowance controls and
execute a shared cancellation/commit history from different candidate scratch.
These examples use generated Decision inputs, with no native or provider-world
claim. They are built separately from aggregate imports. -/

namespace Minerva.Verification.PetriPreparationUniformityExamples

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Petri
open Minerva.Verification.PetriPreparation
open Minerva.Verification.PetriPreparationUniformity
open Minerva.Verification.PetriAffinePassage.Fixtures

abbrev scratchLeft : Slice Std.U64 := alloc.vec.Vec.deref scratchZero
abbrev scratchRight : Slice Std.U64 := alloc.vec.Vec.deref scratchOne
abbrev selectedRow : PetriTransition := ⟨initial, finalMarking⟩

private theorem selected : PetriNet.transition net 0#usize = ok (.Ok selectedRow) :=
  transition_inside net 0#usize (by decide)

private theorem scratch_different : scratchLeft ≠ scratchRight := by
  intro same
  have atOne := congrArg (fun scratch : Slice Std.U64 => count scratch 1) same
  change 0 = 1 at atOne
  omega

private theorem available : Available initial initial := fun _ _ => Nat.le_refl _

private theorem fits : ∀ i, i < initial.val.length → balance initial initial finalMarking i ≤ U64.max := by
  intro i _
  simp only [balance, Nat.sub_self, Nat.zero_add]
  have bound := (finalMarking.val[i]?.getD 0#u64).hBounds
  unfold count
  scalar_tac

def disabledSource : State :=
  { sourceA with state := { sourceA.state with marking := Petri.Execution.vector finalMarking } }

theorem disabled_control_inhabited :
    Petri.Execution.Shape disabledSource ∧
      ∃ backLeft backRight,
        execution.PetriExecution.prepare (withScratch disabledSource scratchLeft) 0#usize =
          ok (.Err .Disabled, backLeft) ∧
        execution.PetriExecution.prepare (withScratch disabledSource scratchRight) 0#usize =
          ok (.Err .Disabled, backRight) ∧
        project (backLeft (.Err .Disabled)) = project (backRight (.Err .Disabled)) ∧
        backLeft (.Err .Disabled) ≠ backRight (.Err .Disabled) := by
  have disabled : ¬Available (alloc.vec.Vec.deref disabledSource.state.marking) initial := by
    intro enabled
    have atZero := enabled 0 (by decide)
    change 1 ≤ 0 at atZero
    omega
  exact ⟨⟨rfl, rfl, admittedA.shape.arcs⟩,
    disabled_restores_distinct_owners disabledSource 0#usize selectedRow scratchLeft scratchRight
      selected rfl rfl rfl rfl disabled scratch_different⟩

theorem allowance_control_inhabited :
    Petri.Execution.Shape sourceA ∧
      ∃ targetZero targetOne,
        handoff.execute (owner quarter scratchZero 0#u64) 0#usize .Cancel =
          ok (targetZero, .Refused .Budget) ∧
        handoff.execute sourceA 0#usize .Cancel = ok (targetOne, .Cancelled) :=
  ⟨admittedA.shape, allowance_changes_handoff sourceA 0#usize selectedRow
    selected rfl rfl rfl available fits⟩

private theorem ready (scratch : Slice Std.U64) (width : scratch.val.length = 2) :
    firing.prepare initial initial finalMarking 1#u64 scratch = ok (.Ok (), finalMarking) := by
  obtain ⟨next, returned, written⟩ :=
    prepare_success initial initial finalMarking scratch 1#u64
      rfl rfl width available (by decide) fits
  have same : next = finalMarking := by
    apply (Slice.eq_iff _ _).mpr
    apply List.ext_getElem (written.width.trans
      (show initial.val.length = finalMarking.val.length from rfl))
    intro i hi hj
    apply UScalar.eq_of_val_eq
    have atPlace := written.before i hj
    simpa only [balance, Nat.sub_self, Nat.zero_add, count,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using atPlace
  simpa only [same] using returned

abbrev cancelledOwner : State := sourceB

def committedOwner : State :=
  ⟨net, ⟨Petri.Execution.vector finalMarking, Petri.Execution.vector initial, half, 0#u64⟩⟩

def cancelCommitWord : List Event :=
  [((0#usize, .Cancel), .Cancelled), ((0#usize, .Apply (.Ok half)), .Committed quarter)]

private theorem cancelled (candidate : alloc.vec.Vec Std.U64) (width : candidate.val.length = 2) :
    handoff.execute (owner quarter candidate 1#u64) 0#usize .Cancel =
      ok (cancelledOwner, .Cancelled) := by
  have prepared := prepare_ready (owner quarter candidate 1#u64) 0#usize selectedRow finalMarking
    selected (ready (alloc.vec.Vec.deref candidate) width)
  simp only [handoff.execute, prepared, bind_tc_ok, uncurry_apply_pair, restore]
  rfl

private theorem committed :
    handoff.execute cancelledOwner 0#usize (.Apply (.Ok half)) =
      ok (committedOwner, .Committed quarter) := by
  have prepared := prepare_ready cancelledOwner 0#usize selectedRow finalMarking
    selected (ready scratchRight rfl)
  simp only [handoff.execute, prepared, bind_tc_ok, uncurry_apply_pair,
    execution.PetriFiring.apply, execution.ExecutionState.commit_firing,
    handoff.execute.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU64SharedAffineContentUsizeResultAffineContentTuple.call_once,
    core.mem.replace, core.mem.swap, restore]
  rfl

theorem cancel_then_commit_histories :
    sourceA ≠ sourceB ∧ project sourceA = project sourceB ∧
      calls.Path cancelCommitWord sourceA committedOwner ∧
      calls.Path cancelCommitWord sourceB committedOwner ∧
      cancelCommitWord.map Prod.snd = [.Cancelled, .Committed quarter] ∧
      project committedOwner = (net, Petri.Execution.vector finalMarking, half, 0#u64) := by
  have different : sourceA ≠ sourceB := by
    intro same
    exact scratch_different (congrArg (fun source : State => alloc.vec.Vec.deref source.state.candidate) same)
  have left : calls.Path cancelCommitWord sourceA committedOwner :=
    .cons (cancelled scratchZero rfl) (.cons committed (.nil _))
  have right : calls.Path cancelCommitWord sourceB committedOwner :=
    .cons (cancelled scratchOne rfl) (.cons committed (.nil _))
  have uniform := histories_agree left right admittedA.shape admittedB.shape rfl rfl
  exact ⟨different, rfl, left, right, rfl, uniform.2.trans rfl⟩

end Minerva.Verification.PetriPreparationUniformityExamples

/-- info: 'Minerva.Verification.PetriPreparationUniformityExamples.disabled_control_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformityExamples.disabled_control_inhabited

/-- info: 'Minerva.Verification.PetriPreparationUniformityExamples.allowance_control_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformityExamples.allowance_control_inhabited

/-- info: 'Minerva.Verification.PetriPreparationUniformityExamples.cancel_then_commit_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriPreparationUniformityExamples.cancel_then_commit_histories
