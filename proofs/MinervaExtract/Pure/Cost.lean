/- Exact semantic cost of the generated flat decoder value. -/
import ScalarSaturation
import Pure.Frame

open Aeneas Aeneas.Std Result ControlFlow Error WP
open MinervaExtract.CanonicalRows

namespace pure

private theorem rowWireCost (runs : List (Run Std.U64.max)) :
    (runs.map fun run => run.toWire.len).sum = Row.cost runs := by
  rw [Row.cost_eq_sum]
  simp only [Run.toWire_len]

/-- The flat wire view retains the typed frame's exact exceptional cost. -/
theorem CanonicalFrame.flatRuns_cost (frame : CanonicalFrame) :
    (frame.flatRuns.map fun run => run.2.2).sum = frame.cost := by
  unfold CanonicalFrame.flatRuns CanonicalFrame.cost
  induction frame.rows with
  | nil => rfl
  | cons row rest induction =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_map, List.map_cons, List.sum_cons, induction]
      change (row.row.runs.map fun run => run.toWire.len).sum +
          (rest.map fun other => Row.cost other.row.runs).sum =
        Row.cost row.row.runs +
          (rest.map fun other => Row.cost other.row.runs).sum
      rw [rowWireCost]

/-- A flat generated run list with canonical erasure has the frame's exact cost. -/
theorem CanonicalFrame.blockCost_eq {runs : List FlatRun} (frame : CanonicalFrame)
    (runsExact : flatRunValues runs = frame.flatRuns) :
    blockCost runs = frame.cost := by
  have erasure := congrArg
    (fun flatRuns => (flatRuns.map fun run => run.2.2).sum) runsExact
  unfold flatRunValues at erasure
  simp only [List.map_map] at erasure
  change (runs.map fun run => run.2.2.val).sum =
    (frame.flatRuns.map fun run => run.2.2).sum at erasure
  simpa [blockCost, CanonicalFrame.flatRuns_cost] using erasure

@[simp]
private theorem blockCost_take_succ (runs : List FlatRun) (index : Nat)
    (within : index < runs.length) :
    blockCost (runs.take (index + 1)) =
      blockCost (runs.take index) + runs[index].2.2.val := by
  have step := List.sum_take_succ
    (runs.map fun run => run.2.2.val) index (by simpa using within)
  simpa [blockCost] using step

/-- The generated saturating fold is exact whenever the canonical charge fits
    in the wire budget domain. -/
theorem PureDecoded.admission_cost_exact (decoded : PureDecoded)
    (within : blockCost decoded.runs.val ≤ Std.U64.max) :
    decoded.admission_cost
      ⦃ cost => cost.val = blockCost decoded.runs.val ⦄ := by
  unfold PureDecoded.admission_cost PureDecoded.admission_cost_loop
  apply loop.spec_decr_nat
    (measure := fun state : Std.U64 × Std.Usize =>
      decoded.runs.length - state.2.val)
    (inv := fun state =>
      state.2.val ≤ decoded.runs.length ∧
        state.1.val = blockCost (decoded.runs.val.take state.2.val))
    (post := fun cost => cost.val = blockCost decoded.runs.val)
    (body := fun state =>
      PureDecoded.admission_cost_loop.body decoded state.1 state.2)
    (x := (0#u64, 0#usize))
  · intro state invariant
    rcases state with ⟨cost, next⟩
    simp only at invariant ⊢
    unfold PureDecoded.admission_cost_loop.body
    simp only [alloc.vec.Vec.deref, core.slice.Slice.get,
      core.slice.index.Usize.get, Slice.getElem?_Usize_eq, bind_tc_ok]
    by_cases hasRun : next.val < decoded.runs.length
    · rw [List.getElem?_eq_getElem hasRun]
      rcases runEq : decoded.runs.val[next.val] with ⟨station, start, len⟩
      simp only [lift, bind_tc_ok]
      have prefixCost :
          blockCost (decoded.runs.val.take (next.val + 1)) =
            cost.val + len.val := by
        rw [blockCost_take_succ decoded.runs.val next.val hasRun, runEq,
          invariant.2]
      have prefixWithin :
          blockCost (decoded.runs.val.take (next.val + 1)) ≤
            blockCost decoded.runs.val := by
        have decomposition :
            blockCost decoded.runs.val =
              blockCost (decoded.runs.val.take (next.val + 1)) +
                blockCost (decoded.runs.val.drop (next.val + 1)) := by
          rw [← blockCost_append, List.take_append_drop]
        omega
      have costExact :=
        MinervaExtract.ScalarSaturation.u64_saturating_add_exact
          cost len (by omega)
      step*
    · have atEnd : next.val = decoded.runs.length := by omega
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hasRun)]
      simp only
      simpa [atEnd] using invariant.2
  · simp [blockCost]

/-- Canonical flat erasure couples the generated helper to frame cost. -/
theorem PureDecoded.admission_cost_frame (decoded : PureDecoded)
    (frame : CanonicalFrame)
    (runsExact : flatRunValues decoded.runs.val = frame.flatRuns)
    (within : frame.cost ≤ Std.U64.max) :
    decoded.admission_cost ⦃ cost => cost.val = frame.cost ⦄ := by
  have costExact := frame.blockCost_eq runsExact
  rw [← costExact]
  exact decoded.admission_cost_exact (by omega)

/-- info: 'pure.PureDecoded.admission_cost_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.admission_cost_exact

/-- info: 'pure.CanonicalFrame.flatRuns_cost' depends on axioms: [propext] -/
#guard_msgs in #print axioms pure.CanonicalFrame.flatRuns_cost

/-- info: 'pure.CanonicalFrame.blockCost_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pure.CanonicalFrame.blockCost_eq

/-- info: 'pure.PureDecoded.admission_cost_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.admission_cost_frame

/-- info: 'pure.PureDecoded.admission_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.PureDecoded.admission_cost

end pure
