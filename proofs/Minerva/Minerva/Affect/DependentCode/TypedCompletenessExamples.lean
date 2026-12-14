import Minerva.Affect.DependentCode.TypedCompleteness
import Minerva.Affect.DependentCode.TypedNormalFormExamples

/-! Opt-in pins for the level realization. For each nonidentity of the normal-form pins, the
constructed witness moves its start, its rows are a partial injection per key, and the row
count equals the count of the audit's literal level realization (`rq536i/mine/levels.py`,
`realize_and_check`; data `rq536dev4/oracle/levels_pins.py`). The moving model is the
completion of these rows (`witness_moves`), not the result of a search.
-/

namespace Minerva.Affect.DependentCode.TypedCompleteness.Examples

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Minerva.Affect.DependentCode.TypedWitness
open Minerva.Affect.DependentCode.TypedWitness.Examples (v w3 cE c0 swapKeys)
open Minerva.Affect.DependentCode.TypedNormalForm.Examples (g gconj gcomm kL deepComm)

theorem c2_witness : (witness (v)).start ≠ (witness (v)).finish ∧
    Generic.RowsInjective (witness (v)).rows ∧ (witness (v)).rows.length = 3 := by decide

theorem c3_witness : (witness (w3)).start ≠ (witness (w3)).finish ∧
    Generic.RowsInjective (witness (w3)).rows ∧ (witness (w3)).rows.length = 3 := by decide

theorem cE_witness : (witness (cE)).start ≠ (witness (cE)).finish ∧
    Generic.RowsInjective (witness (cE)).rows ∧ (witness (cE)).rows.length = 8 := by decide

theorem c0_witness : (witness (c0)).start ≠ (witness (c0)).finish ∧
    Generic.RowsInjective (witness (c0)).rows ∧ (witness (c0)).rows.length = 10 := by decide

theorem swapKeys_witness : (witness (swapKeys)).start ≠ (witness (swapKeys)).finish ∧
    Generic.RowsInjective (witness (swapKeys)).rows ∧ (witness (swapKeys)).rows.length = 2 := by decide

theorem g_witness : (witness (g)).start ≠ (witness (g)).finish ∧
    Generic.RowsInjective (witness (g)).rows ∧ (witness (g)).rows.length = 3 := by decide

theorem gconj_witness : (witness (gconj)).start ≠ (witness (gconj)).finish ∧
    Generic.RowsInjective (witness (gconj)).rows ∧ (witness (gconj)).rows.length = 5 := by decide

theorem gcomm_witness : (witness (gcomm)).start ≠ (witness (gcomm)).finish ∧
    Generic.RowsInjective (witness (gcomm)).rows ∧ (witness (gcomm)).rows.length = 10 := by decide

theorem kL3_witness : (witness (kL 3)).start ≠ (witness (kL 3)).finish ∧
    Generic.RowsInjective (witness (kL 3)).rows ∧ (witness (kL 3)).rows.length = 9 := by decide

theorem deepComm_witness : (witness (deepComm)).start ≠ (witness (deepComm)).finish ∧
    Generic.RowsInjective (witness (deepComm)).rows ∧ (witness (deepComm)).rows.length = 14 := by decide

/-- The completed witness model moves `v`. -/
theorem c2_moves : ∃ fit inj, (Model.ofRows (witness (v)).rows fit inj).eval (v)
    (toVal _ (witness (v)).start) ≠ toVal _ (witness (v)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `w3`. -/
theorem c3_moves : ∃ fit inj, (Model.ofRows (witness (w3)).rows fit inj).eval (w3)
    (toVal _ (witness (w3)).start) ≠ toVal _ (witness (w3)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `cE`. -/
theorem cE_moves : ∃ fit inj, (Model.ofRows (witness (cE)).rows fit inj).eval (cE)
    (toVal _ (witness (cE)).start) ≠ toVal _ (witness (cE)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `c0`. -/
theorem c0_moves : ∃ fit inj, (Model.ofRows (witness (c0)).rows fit inj).eval (c0)
    (toVal _ (witness (c0)).start) ≠ toVal _ (witness (c0)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `swapKeys`. -/
theorem swapKeys_moves : ∃ fit inj, (Model.ofRows (witness (swapKeys)).rows fit inj).eval (swapKeys)
    (toVal _ (witness (swapKeys)).start) ≠ toVal _ (witness (swapKeys)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `g`. -/
theorem g_moves : ∃ fit inj, (Model.ofRows (witness (g)).rows fit inj).eval (g)
    (toVal _ (witness (g)).start) ≠ toVal _ (witness (g)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `gconj`. -/
theorem gconj_moves : ∃ fit inj, (Model.ofRows (witness (gconj)).rows fit inj).eval (gconj)
    (toVal _ (witness (gconj)).start) ≠ toVal _ (witness (gconj)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `gcomm`. -/
theorem gcomm_moves : ∃ fit inj, (Model.ofRows (witness (gcomm)).rows fit inj).eval (gcomm)
    (toVal _ (witness (gcomm)).start) ≠ toVal _ (witness (gcomm)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `kL 3`. -/
theorem kL3_moves : ∃ fit inj, (Model.ofRows (witness (kL 3)).rows fit inj).eval (kL 3)
    (toVal _ (witness (kL 3)).start) ≠ toVal _ (witness (kL 3)).start :=
  witness_moves _ (by decide)

/-- The completed witness model moves `deepComm`. -/
theorem deepComm_moves : ∃ fit inj, (Model.ofRows (witness (deepComm)).rows fit inj).eval (deepComm)
    (toVal _ (witness (deepComm)).start) ≠ toVal _ (witness (deepComm)).start :=
  witness_moves _ (by decide)

/-- `gconj`: `Radix[1,1]` has a root row and a nested row; their sources differ by level. -/
theorem gconj_levels : (witness gconj).rows.map (fun ρ => ρ.key) =
    [.radix 1 1, .radix 1 1, .swapProduct (.fin 1) (.fin 1), .radix 1 1, .radix 1 1] := by decide

end Minerva.Affect.DependentCode.TypedCompleteness.Examples

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.c2_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.c2_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.c3_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.c3_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.cE_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.cE_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.c0_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.c0_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.swapKeys_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.swapKeys_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.g_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.g_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.gconj_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.gconj_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.gcomm_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.gcomm_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.kL3_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.kL3_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.deepComm_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.deepComm_witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.c2_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.c2_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.c3_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.c3_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.cE_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.cE_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.c0_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.c0_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.swapKeys_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.swapKeys_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.g_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.g_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.gconj_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.gconj_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.gcomm_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.gcomm_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.kL3_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.kL3_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.deepComm_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.deepComm_moves

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Examples.gconj_levels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Examples.gconj_levels
