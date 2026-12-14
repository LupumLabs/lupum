import Minerva.Verification.StationAbsorption.FiniteExecution

set_option maxHeartbeats 200000
set_option maxRecDepth 8192
set_option autoImplicit false

namespace Minerva.Verification.StationAbsorption.Examples
open Aeneas Aeneas.Std Result ControlFlow AeneasFiniteRun
open MinervaExtract.ScalarLiterals

/- Finite controls use the actual generated body and existing Station carriers. -/
def two : U64 := U64.ofNatCore 2 (by decide)
def empty : Station.SetModel := ⟨[]⟩
def emptyState : Station.State := ⟨zeroU64, empty⟩
def dense : Station.State := ⟨zeroU64, ⟨[oneU64, two]⟩⟩
def afterOne : Station.State := ⟨oneU64, ⟨[two]⟩⟩
def afterTwo : Station.State := ⟨two, empty⟩
def gap : Station.State := ⟨zeroU64, ⟨[two]⟩⟩
def ceiling : Station.State := ⟨maxU64, empty⟩
def bad : Station.State := ⟨zeroU64, ⟨[zeroU64]⟩⟩

theorem empty_absorbable : Station.Absorbable emptyState := by
  constructor
  · intro counter member
    cases member
  · exact List.Pairwise.nil

theorem dense_absorbable : Station.Absorbable dense := by
  constructor
  · intro counter member
    cases List.mem_cons.mp member with
    | inl same => subst counter; decide
    | inr member =>
        have same := List.mem_singleton.mp member
        subst counter
        decide
  · change [oneU64, two].Pairwise (fun left right => left.val < right.val)
    decide

theorem gap_absorbable : Station.Absorbable gap := by
  constructor
  · intro counter member
    have same := List.mem_singleton.mp member
    subst counter
    decide
  · change [two].Pairwise (fun left right => left.val < right.val)
    decide

theorem ceiling_absorbable : Station.Absorbable ceiling := by
  constructor
  · intro counter member
    cases member
  · exact List.Pairwise.nil

theorem empty_terminal :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body emptyState =
      .ok (.done (zeroU64, empty)) := by rfl

theorem dense_first :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body dense = .ok (.cont afterOne) := by rfl

theorem dense_second :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body afterOne = .ok (.cont afterTwo) := by rfl

theorem dense_terminal :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body afterTwo = .ok (.done (two, empty)) := by rfl

theorem missing_next :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body gap = .ok (.done (gap.floor, gap.above)) := by rfl

theorem ceiling_terminal :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body ceiling = .ok (.done (maxU64, empty)) := by rfl

theorem bad_terminal :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body bad = .ok (.done (bad.floor, bad.above)) := by rfl

def denseTrace : List (Station.State × Result (ControlFlow Station.State (U64 × Station.SetModel))) :=
  [(dense, .ok (.cont afterOne)), (afterOne, .ok (.cont afterTwo)),
    (afterTwo, .ok (.done (two, empty)))]

theorem dense_run :
    FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body dense denseTrace (.ok (two, empty)) :=
  .continued dense_first (.continued dense_second (.done dense_terminal))

theorem dense_bound_counts_terminal : denseTrace.length = dense.above.entries.length + 1 := by rfl

theorem truncated_dense_rejected :
    ¬ FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body dense
      [(dense, .ok (.cont afterOne))] (.ok (two, empty)) := by
  intro run
  cases run with
  | continued _ tail => exact trace_nonempty tail rfl

theorem changed_continuation_rejected :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body dense ≠ .ok (.done (oneU64, afterOne.above)) := by
  intro same
  cases same

theorem retained_removed_entry_rejected :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body dense ≠
      .ok (.cont { floor := oneU64, above := dense.above }) := by
  intro same
  have impossible : ([two] : List U64) = [oneU64, two] := by
    have row := ControlFlow.cont.inj (Result.ok.inj same)
    exact congrArg (fun state : Station.State => state.above.entries) row
  have lengths := congrArg List.length impossible
  cases lengths

theorem maximum_is_not_outer_failure (error : Error) :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body ceiling ≠ .fail error := by
  intro same
  rw [ceiling_terminal] at same
  cases same

theorem bad_not_absorbable : ¬ Station.Absorbable bad := by
  intro input
  have below := input.1 zeroU64 (by exact List.mem_cons_self)
  change (0 : Nat) < 0 at below
  exact Nat.lt_irrefl 0 below

theorem bad_not_canonical : ¬ Station.Canonical bad := by
  intro input
  have below := input.1 zeroU64 (by exact List.mem_cons_self)
  change (1 : Nat) < 0 at below
  exact Nat.not_lt_zero 1 below

theorem unconditional_canonicality_rejected :
    ¬ ∀ (state : Station.State)
      (trace : List (Station.State × Result (ControlFlow Station.State (U64 × Station.SetModel))))
      (final : Station.State),
      FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body state trace
        (.ok (final.floor, final.above)) → Station.Canonical final := by
  intro claim
  exact bad_not_canonical (claim bad _ bad (.done bad_terminal))

theorem finite_divergence_rejected
    (trace : List (Station.State × Result (ControlFlow Station.State (U64 × Station.SetModel)))) :
    ¬ FiniteRun minerva.metis.dot_set.station.StationDots.absorb_loop.body dense trace .div := by
  intro run
  exact result_ne_div run rfl

end Minerva.Verification.StationAbsorption.Examples

/-- info: 'Minerva.Verification.StationAbsorption.Examples.two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.two

/-- info: 'Minerva.Verification.StationAbsorption.Examples.empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.empty

/-- info: 'Minerva.Verification.StationAbsorption.Examples.emptyState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.emptyState

/-- info: 'Minerva.Verification.StationAbsorption.Examples.dense' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.dense

/-- info: 'Minerva.Verification.StationAbsorption.Examples.afterOne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.afterOne

/-- info: 'Minerva.Verification.StationAbsorption.Examples.afterTwo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.afterTwo

/-- info: 'Minerva.Verification.StationAbsorption.Examples.gap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.gap

/-- info: 'Minerva.Verification.StationAbsorption.Examples.ceiling' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.ceiling

/-- info: 'Minerva.Verification.StationAbsorption.Examples.bad' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.bad

/-- info: 'Minerva.Verification.StationAbsorption.Examples.empty_absorbable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.empty_absorbable

/-- info: 'Minerva.Verification.StationAbsorption.Examples.dense_absorbable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.dense_absorbable

/-- info: 'Minerva.Verification.StationAbsorption.Examples.gap_absorbable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.gap_absorbable

/-- info: 'Minerva.Verification.StationAbsorption.Examples.ceiling_absorbable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.ceiling_absorbable

/-- info: 'Minerva.Verification.StationAbsorption.Examples.empty_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.empty_terminal

/-- info: 'Minerva.Verification.StationAbsorption.Examples.dense_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.dense_first

/-- info: 'Minerva.Verification.StationAbsorption.Examples.dense_second' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.dense_second

/-- info: 'Minerva.Verification.StationAbsorption.Examples.dense_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.dense_terminal

/-- info: 'Minerva.Verification.StationAbsorption.Examples.missing_next' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.missing_next

/-- info: 'Minerva.Verification.StationAbsorption.Examples.ceiling_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.ceiling_terminal

/-- info: 'Minerva.Verification.StationAbsorption.Examples.bad_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.bad_terminal

/-- info: 'Minerva.Verification.StationAbsorption.Examples.denseTrace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.denseTrace

/-- info: 'Minerva.Verification.StationAbsorption.Examples.dense_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.dense_run

/-- info: 'Minerva.Verification.StationAbsorption.Examples.dense_bound_counts_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.dense_bound_counts_terminal

/-- info: 'Minerva.Verification.StationAbsorption.Examples.truncated_dense_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.truncated_dense_rejected

/-- info: 'Minerva.Verification.StationAbsorption.Examples.changed_continuation_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.changed_continuation_rejected

/-- info: 'Minerva.Verification.StationAbsorption.Examples.retained_removed_entry_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.retained_removed_entry_rejected

/-- info: 'Minerva.Verification.StationAbsorption.Examples.maximum_is_not_outer_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.maximum_is_not_outer_failure

/-- info: 'Minerva.Verification.StationAbsorption.Examples.bad_not_absorbable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.bad_not_absorbable

/-- info: 'Minerva.Verification.StationAbsorption.Examples.bad_not_canonical' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.bad_not_canonical

/-- info: 'Minerva.Verification.StationAbsorption.Examples.unconditional_canonicality_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.unconditional_canonicality_rejected

/-- info: 'Minerva.Verification.StationAbsorption.Examples.finite_divergence_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.StationAbsorption.Examples.finite_divergence_rejected
