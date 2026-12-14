import Minerva.Experiments.FutureEvidence.FutureEvidenceCallableEvidence

/-!
# Endpoint masks, sharing, and later identity merging
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples

open CategoryTheory

def environment : Environment (Fin 4) 0 2 where
  data := Fin.elim0
  rows i := if i = 0 then {1, 2, 3} else {1, 3}
  call value bit := if value = 0 then true else if value = 3 then false else bit

def oneApp : Graph (Fin 4) 0 2 2 :=
  Graph.empty.snoc (.constant true) |>.snoc (.app (.inter (.var 0) (.var 1)) 0)

def sharedApp : Graph (Fin 4) 0 2 3 := oneApp.snoc (.union 1 1)

theorem shared_app_count : sharedApp.appCount = 1 := rfl

theorem original_intersection_true : sharedApp.eval environment 2 = true := by decide

theorem retaining_the_full_mask :
    sharedApp.eval (environment.prune {0, 1}) = sharedApp.eval environment := by decide

theorem same_table_wrong_mask_fails :
    sharedApp.eval (environment.prune {0, 2}) 2 = false := by decide

theorem unnamed_tables_agree (bit : Bool) : environment.call 1 bit = environment.call 2 bit := rfl

def emptyGraph : Graph (Fin 4) 0 2 0 := .empty

theorem empty_graph_needs_no_witness : emptyGraph.appCount = 0 := rfl

namespace Native

open Unrestricted.Callable

theorem same_current_table :
    Unit.current (Unit.delayed (∅ : Finset Nat) true 0) = Unit.current (Unit.delayed ∅ true 1) := by
  funext bit
  rw [Unit.current_delayed true bit (by simp), Unit.current_delayed true bit (by simp)]

theorem different_whole_identities :
    Unit.delayed (∅ : Finset Nat) true 0 ≠ Unit.delayed ∅ true 1 := by
  intro same
  have atoms : (⟨0, by simp⟩ : {a : Nat // a ∉ (∅ : Finset Nat)}) = ⟨1, by simp⟩ :=
    Unit.delayed_injective true same
  have impossible : (0 : Nat) = 1 := congrArg Subtype.val atoms
  exact Nat.zero_ne_one impossible

theorem later_merging :
    (Unit.delayed (∅ : Finset Nat) true 0).restrict
        (homOfLE (Finset.empty_subset ({0, 1} : Finset Nat))) =
      (Unit.delayed (∅ : Finset Nat) true 1).restrict
        (homOfLE (Finset.empty_subset ({0, 1} : Finset Nat))) := by
  rw [Unit.delayed_restrict_top true _ (by simp), Unit.delayed_restrict_top true _ (by simp)]

end Native
end MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.shared_app_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.shared_app_count

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.original_intersection_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.original_intersection_true

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.retaining_the_full_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.retaining_the_full_mask

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.same_table_wrong_mask_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.same_table_wrong_mask_fails

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.unnamed_tables_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.unnamed_tables_agree

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.empty_graph_needs_no_witness' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.empty_graph_needs_no_witness

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.Native.same_current_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.Native.same_current_table

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.Native.different_whole_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.Native.different_whole_identities

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.Native.later_merging' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Examples.Native.later_merging
