import SemanticBridge.Funs
import ResultModel.StateDependent

open Aeneas Aeneas.Std Result ControlFlow
open semantic_bridge

namespace SemanticBridge

/-- Finite evidence about the actual generated loop body. -/
inductive Scan (slots : alloc.vec.Vec Bool) (attempt : U8) :
    Usize → (core.result.Result Usize Full × alloc.vec.Vec Bool) → Prop
  | done {index out}
      (step : reserve_first_loop.body slots attempt index = ok (.done out)) :
      Scan slots attempt index out
  | next {index next out}
      (step : reserve_first_loop.body slots attempt index = ok (.cont next))
      (tail : Scan slots attempt next out) : Scan slots attempt index out

theorem scan_exact {slots : alloc.vec.Vec Bool} {attempt : U8} {index : Usize}
    {out : core.result.Result Usize Full × alloc.vec.Vec Bool}
    (run : Scan slots attempt index out) : reserve_first_loop slots attempt index = ok out := by
  induction run with
  | done step =>
      unfold reserve_first_loop
      rw [loop]
      simp [step]
  | next step _ ih =>
      unfold reserve_first_loop at *
      rw [loop]
      simpa [step] using ih

private theorem add_exact (x y z : Usize) (sum : x.val + y.val = z.val) :
    x + y = ok z := by
  have h := UScalar.add_spec (x := x) (y := y) (by have := z.hmax; scalar_tac)
  obtain ⟨value, returned, val⟩ := WP.spec_imp_exists h
  have same : value = z := UScalar.val_eq_imp _ _ (by scalar_tac)
  simpa [same] using returned

def initial : State := ⟨⟨[true, false, true], by simp; scalar_tac⟩, 254#u8⟩
def filled : State := ⟨⟨[true, true, true], by simp; scalar_tac⟩, 255#u8⟩
def fullInput : State := ⟨⟨[true, true], by simp; scalar_tac⟩, 7#u8⟩
def fullOutput : State := ⟨⟨[true, true], by simp; scalar_tac⟩, 8#u8⟩

theorem allocated : reserve_owned initial = ok (.Ok 1#usize, filled) := by
  have one := add_exact 0#usize 1#usize 1#usize (by simp)
  have run : reserve_first_loop initial.occupied 255#u8 0#usize =
      ok (.Ok 1#usize, filled.occupied) := by
    apply scan_exact
    apply Scan.next (next := 1#usize)
    · simp [reserve_first_loop.body, initial, alloc.vec.Vec.index_usize, one]
    · apply Scan.done
      simp [reserve_first_loop.body, initial, filled, alloc.vec.Vec.index_usize,
        alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.set]
  have bump : U8.checked_add initial.attempts 1#u8 = some 255#u8 := by rfl
  simp only [reserve_owned, reserve_first, bump, lift, bind_tc_ok, run]
  rfl

theorem refused : reserve_owned fullInput =
    ok (.Err ⟨2#usize, 8#u8⟩, fullOutput) := by
  have one := add_exact 0#usize 1#usize 1#usize (by simp)
  have two := add_exact 1#usize 1#usize 2#usize (by simp)
  have run : reserve_first_loop fullInput.occupied 8#u8 0#usize =
      ok (.Err ⟨2#usize, 8#u8⟩, fullOutput.occupied) := by
    apply scan_exact
    apply Scan.next (next := 1#usize)
    · simp [reserve_first_loop.body, fullInput, alloc.vec.Vec.index_usize, one]
    · apply Scan.next (next := 2#usize)
      · simp [reserve_first_loop.body, fullInput, alloc.vec.Vec.index_usize, two]
      · apply Scan.done
        simp [reserve_first_loop.body, fullInput, fullOutput]
        rfl
  have bump : U8.checked_add fullInput.attempts 1#u8 = some 8#u8 := by rfl
  simp only [reserve_owned, reserve_first, bump, lift, bind_tc_ok, run]
  rfl

theorem overflow : reserve_owned filled = fail .panic := by rfl

def emptyInput : State := ⟨⟨[], by simp⟩, 0#u8⟩
def emptyOutput : State := ⟨⟨[], by simp⟩, 1#u8⟩

theorem empty_refused : reserve_owned emptyInput =
    ok (.Err ⟨0#usize, 1#u8⟩, emptyOutput) := by
  have run : reserve_first_loop emptyInput.occupied 1#u8 0#usize =
      ok (.Err ⟨0#usize, 1#u8⟩, emptyOutput.occupied) := by
    apply scan_exact
    apply Scan.done
    simp [reserve_first_loop.body, emptyInput, emptyOutput]
    rfl
  have bump : U8.checked_add emptyInput.attempts 1#u8 = some 1#u8 := by rfl
  simp only [reserve_owned, reserve_first, bump, lift, bind_tc_ok, run]
  rfl

theorem second_overflows :
    MinervaExtract.ResultModel.State.chain (reserve_owned initial)
      (fun _ state => reserve_owned state) = fail .panic := by
  rw [allocated, MinervaExtract.ResultModel.State.chain_return, overflow]

theorem refusal_short_circuits :
    MinervaExtract.ResultModel.State.chain (reserve_owned fullInput)
      (fun _ state => reserve_owned state) = ok (.Err ⟨2#usize, 8#u8⟩, fullOutput) := by
  rw [refused, MinervaExtract.ResultModel.State.chain_refusal]

end SemanticBridge

/-- info: 'SemanticBridge.scan_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.scan_exact
/-- info: 'SemanticBridge.allocated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.allocated
/-- info: 'SemanticBridge.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.refused
/-- info: 'SemanticBridge.overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.overflow
/-- info: 'SemanticBridge.empty_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.empty_refused
/-- info: 'SemanticBridge.second_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.second_overflows
/-- info: 'SemanticBridge.refusal_short_circuits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.refusal_short_circuits
