import ExactHistory.PhysicalRefinement
import MinervaOrder.CommunicationBatch

/-!
Physical cubes for accepted generated tables. The selected matching fixes the
configuration; available cross-Pair opportunities are not additional steps.
No ledger comparison determines which physical boundaries may commute.
-/

namespace ExactHistory.Physical

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder
open CommunicationHistory

variable (tables : Tables) (valid : Valid tables)

def frontier (done : Finset (Fin (space tables).events.val)) :
    Batch (configuration tables valid) done where
  events := Finset.univ.filter ((configuration tables valid).Enabled done)
  enabled _ member := (Finset.mem_filter.mp member).2

theorem frontier_exact (done : Finset (Fin (space tables).events.val))
    (b : Fin (space tables).events.val) :
    b ∈ (frontier tables valid done).events ↔ (configuration tables valid).Enabled done b := by
  simp [frontier]

/-- The generated event address is the occurrence identity within these tables. -/
def boundary {done : Finset (Fin (space tables).events.val)}
    (step : (configuration tables valid).occurrences.Step done) : Std.Usize :=
  Communication.index step.1

theorem boundary_injective (done : Finset (Fin (space tables).events.val)) :
    Function.Injective (boundary tables valid (done := done)) := by
  intro left right same
  exact Subtype.ext (Communication.index_injective same)

theorem residual_boundary (done : Finset (Fin (space tables).events.val))
    (cut : (frontier tables valid done).Cut) (b : (frontier tables valid done).Pending cut) :
    boundary tables valid ((frontier tables valid done).residual cut b) =
      Communication.index b.1 := rfl

theorem frontier_complete (done : Finset (Fin (space tables).events.val))
    (word : List (Fin (space tables).events.val)) (unique : word.Nodup)
    (support : word.toFinset = (frontier tables valid done).events)
    (ledger : Ledger (configuration tables valid)) :
    ∃ result, (configuration tables valid).replay word (done, ledger) =
      some (done ∪ (frontier tables valid done).events, result) :=
  (frontier tables valid done).complete_replay word unique support ledger

theorem selected_partners_disjoint {b c : Fin (space tables).events.val}
    {o p : Fin (space tables).outputs.val} {i j : Fin (space tables).inputs.val}
    (left : (configuration tables valid).selected b = some (o, i))
    (right : (configuration tables valid).selected c = some (p, j)) (different : b ≠ c) :
    o ≠ p ∧ i ≠ j := by
  constructor
  · intro same
    subst p
    exact different ((configuration tables valid).output_once b c o i j left right)
  · intro same
    subst j
    exact different ((configuration tables valid).input_once b c o p i left right)

theorem accepted_frontier {tables : Tables} {budget : Std.Usize} {raw : physical.Configuration}
    {remaining : Std.Usize} (accepted : Tables.check tables budget = ok (.Ok (raw, remaining)))
    (done : Finset (Fin (space raw.tables).events.val))
    (word : List (Fin (space raw.tables).events.val)) (unique : word.Nodup)
    (support : word.toFinset = (frontier raw.tables (check_valid accepted).2.1 done).events)
    (ledger : Ledger (configuration raw.tables (check_valid accepted).2.1)) :
    ∃ result, (configuration raw.tables (check_valid accepted).2.1).replay word (done, ledger) =
      some (done ∪ (frontier raw.tables (check_valid accepted).2.1 done).events, result) :=
  frontier_complete raw.tables (check_valid accepted).2.1 done word unique support ledger

end ExactHistory.Physical

/-- info: 'ExactHistory.Physical.frontier_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.frontier_exact

/-- info: 'ExactHistory.Physical.boundary_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.boundary_injective

/-- info: 'ExactHistory.Physical.residual_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.residual_boundary

/-- info: 'ExactHistory.Physical.frontier_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.frontier_complete

/-- info: 'ExactHistory.Physical.selected_partners_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.selected_partners_disjoint

/-- info: 'ExactHistory.Physical.accepted_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.accepted_frontier
