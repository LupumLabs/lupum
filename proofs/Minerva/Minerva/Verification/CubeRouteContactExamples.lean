import Minerva.Verification.CubeRouteContact
import Minerva.Verification.CubeSubstitutionExamples

/-! Duplicate the first or second of two copies. Both generated compositions
return the three-copy table, and their pulled-back owned programs retain the
existing generated refusal and cursor-dependent fault observations. -/

namespace Minerva.Verification.CubeRouteContactExamples

open Aeneas Aeneas.Std Result affectus affectio vav_core AffectusProof
open CubeOwnedSubstitution (widen)
open CubeRouteContact (pullback)

private def copyPair : AdmittedCube (widen 1#u8) (widen 2#u8) :=
  encodeCube (fun _ => .inr ⟨0, by decide⟩)

private def copyFirst : AdmittedCube (widen 2#u8) (widen 3#u8) :=
  encodeCube (fun axis => .inr (if axis.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩))

private def copySecond : AdmittedCube (widen 2#u8) (widen 3#u8) :=
  encodeCube (fun axis => .inr (if axis.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩))

private def copyTriple : AdmittedCube (widen 1#u8) (widen 3#u8) :=
  encodeCube (fun _ => .inr ⟨0, by decide⟩)

private theorem first_composes :
    cube.CubeMap.then copyPair.val copyFirst.val = ok copyTriple.val :=
  then_correct (source := widen 1#u8) (target := widen 2#u8) (finish := widen 3#u8)
    (fun _ => .inr ⟨0, by decide⟩)
    (fun axis => .inr (if axis.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩))

private theorem second_composes :
    cube.CubeMap.then copyPair.val copySecond.val = ok copyTriple.val :=
  then_correct (source := widen 1#u8) (target := widen 2#u8) (finish := widen 3#u8)
    (fun _ => .inr ⟨0, by decide⟩)
    (fun axis => .inr (if axis.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩))

theorem three_copy_factorizations :
    cube.CubeMap.then copyPair.val copyFirst.val = ok copyTriple.val ∧
      cube.CubeMap.then copyPair.val copySecond.val = ok copyTriple.val ∧
      copyFirst ≠ copySecond ∧
      (CubeOwnedSubstitution.table (source := 1#u8) (target := 3#u8) copyTriple).val.map
        CubeOwnedSubstitution.toDesc = [.Axis 0#usize, .Axis 0#usize, .Axis 0#usize] := by
  refine ⟨first_composes, second_composes, ?_, ?_⟩
  · intro same
    have coordinates := congrArg
      (fun cube : AdmittedCube (widen 2#u8) (widen 3#u8) => cube.val.coordinates.val) same
    change ([.Axis 0#usize, .Axis 0#usize, .Axis 1#usize] : List cube.Coordinate) =
      [.Axis 0#usize, .Axis 1#usize, .Axis 1#usize] at coordinates
    simp at coordinates
  · rw [CubeOwnedSubstitution.table_toDesc]
    rfl

private def program (refuse : Bool) : owned.Program :=
  { arity := 3#u8, first := if refuse then .RefuseAfterAppend else .Append,
    argument := .Parameter 2#u8, «then» := .FaultAfterAppend, body := .CursorParity }

private def checked (refuse : Bool) : Desc.Source.Checked (Vav.Owned.quote (program refuse)) :=
  ⟨program refuse, Vav.Owned.admit_quote _ (by
    simp [program, Vav.Owned.Scoped, Vav.Owned.PureScoped, Vav.Owned.BodyScoped])⟩

private abbrev left (refuse : Bool) :=
  pullback (source := 1#u8) (pullback (source := 2#u8) (checked refuse) copyFirst (by decide))
    copyPair (by decide)

private abbrev right (refuse : Bool) :=
  pullback (source := 1#u8) (pullback (source := 2#u8) (checked refuse) copySecond (by decide))
    copyPair (by decide)

private def input : Array Bool (widen 1#u8) := ⟨[false], by decide⟩

private theorem route_runs (refuse : Bool) (before : desc.Store) (owner : desc.Handle) :
    Desc.Source.run (left refuse) (read input) before owner =
        Desc.Source.run (checked refuse) (read (CubeSubstitution.applied copyTriple input)) before owner ∧
      Desc.Source.run (right refuse) (read input) before owner =
        Desc.Source.run (checked refuse) (read (CubeSubstitution.applied copyTriple input)) before owner := by
  have first := CubeRouteContact.run_then (source := 1#u8) (middle := 2#u8) (checked refuse)
    copyPair copyFirst copyTriple first_composes (by decide) (by decide) input before owner
  have second := CubeRouteContact.run_then (source := 1#u8) (middle := 2#u8) (checked refuse)
    copyPair copySecond copyTriple second_composes (by decide) (by decide) input before owner
  rw [CubeSubstitution.apply_exact, bind_tc_ok] at first second
  exact ⟨first, second⟩

/-- The actual first refusal keeps its committed write, its renewed handle and its store. -/
theorem three_copy_refusal :
    ∃ before owner outcome renewed after state,
      Desc.Source.run (left true) (read input) before owner =
        ok (.Ok (outcome, some renewed), after) ∧
      Desc.Source.run (right true) (read input) before owner =
        ok (.Ok (outcome, some renewed), after) ∧
      after.trace.val = [.Write 0#usize false, .RefuseDomain] ∧ outcome.tag = .Refusal ∧
      outcome.resource = some state ∧ after.resources.val = [state] ∧ state.prefix.val = [false] ∧
      Desc.resourceId renewed = Desc.resourceId owner ∧ owner.lease = 0#u64 ∧ renewed.lease = 1#u64 ∧
      Desc.Current before owner ∧ Desc.Current after renewed := by
  have first (before : desc.Store) (owner : desc.Handle) := (route_runs true before owner).1
  have second (before : desc.Store) (owner : desc.Handle) := (route_runs true before owner).2
  simp only [first, second]
  obtain ⟨_, returned, trace, stored, tag⟩ := CubeSubstitutionExamples.first_stage_refusal
  exact ⟨_, _, _, _, _, _, returned, returned, trace, tag, rfl, stored, rfl,
    rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The first write comes from the sole input. The returned one-cell cursor gives the second,
true bit before the fault. Both results retain the stored writes and return no handle. -/
theorem three_copy_cursor_fault :
    ∃ before owner outcome after state,
      Desc.Source.run (left false) (read input) before owner = ok (.Ok (outcome, none), after) ∧
      Desc.Source.run (right false) (read input) before owner = ok (.Ok (outcome, none), after) ∧
      after.trace.val = [.Write 0#usize false, .Write 0#usize true, .Fault] ∧ outcome.tag = .Fault ∧
      after.resources.val = [state] ∧ state.prefix.val = [false, true] ∧
      after.leases.val = [2#u64] ∧ outcome.resource = none := by
  have first (before : desc.Store) (owner : desc.Handle) := (route_runs false before owner).1
  have second (before : desc.Store) (owner : desc.Handle) := (route_runs false before owner).2
  simp only [first, second]
  obtain ⟨_, returned, trace, stored, prefixEq, _, _, leases, resource⟩ :=
    CubeSubstitutionExamples.later_fault_private_state
  exact ⟨_, _, _, _, _, returned, returned, trace, rfl, stored, prefixEq, leases, resource⟩

end Minerva.Verification.CubeRouteContactExamples

/-- info: 'Minerva.Verification.CubeRouteContactExamples.three_copy_factorizations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContactExamples.three_copy_factorizations

/-- info: 'Minerva.Verification.CubeRouteContactExamples.three_copy_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContactExamples.three_copy_refusal

/-- info: 'Minerva.Verification.CubeRouteContactExamples.three_copy_cursor_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.CubeRouteContactExamples.three_copy_cursor_fault
