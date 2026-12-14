import Desc.Vave.Funs
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Types.Basic

/-! Cursor parity observes a completed snapshot; execution may produce a different snapshot. -/

open Aeneas Aeneas.Std Result affectio

namespace Desc.Vave

def cursorReadout (endpoint : vave.Endpoint) : Bool :=
  endpoint.state.prefix.val.length % 2 == 1

theorem cursor_readout (endpoint : vave.Endpoint) :
    vave.Endpoint.cursor_is_odd endpoint = ok (cursorReadout endpoint) := by
  simp only [vave.Endpoint.cursor_is_odd, vave.Endpoint.cursor,
    core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
  by_cases even : endpoint.state.prefix.val.length % 2 = 0
  · simp [cursorReadout, even]
  · have odd : endpoint.state.prefix.val.length % 2 = 1 := by omega
    simp [cursorReadout, odd]

open CategoryTheory

/-- World transport preserves the entire endpoint in this concrete snapshot carrier. -/
def snapshotReadout {C : Type} [Category.{0} C] :
    (Functor.const C).obj vave.Endpoint ⟶ (Functor.const C).obj (ULift Bool) where
  app _ := ↾fun endpoint => ULift.up (cursorReadout endpoint)

theorem snapshot_readout {C : Type} [Category.{0} C] (world : C) (endpoint : vave.Endpoint) :
    vave.Endpoint.cursor_is_odd endpoint = ok ((snapshotReadout.app world endpoint).down) :=
  cursor_readout endpoint

end Desc.Vave

/-- info: 'Desc.Vave.cursorReadout' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.cursorReadout

/-- info: 'Desc.Vave.cursor_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.cursor_readout

/-- info: 'Desc.Vave.snapshotReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.snapshotReadout

/-- info: 'Desc.Vave.snapshot_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.snapshot_readout
