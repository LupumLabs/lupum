import Minerva.Experiments.OfflineRetention

namespace Minerva.Experiments.OfflineRetention.Controls

/-- Rivals spend the same number even when neither edit allocates a dot. -/
theorem same_spend_different_winner :
    (compact 1 [(false, ())]).spent = (compact 1 [(true, ())]).spent ∧
    (compact 1 [(false, ())]).lookup 0 false = .replay () ∧
    (compact 1 [(true, ())]).lookup 0 false = .conflict ∧
    (compact 0 [(false, ())]).lookup 0 false = .expired ∧
    (compact 0 [(true, ())]).lookup 0 false = .expired ∧
    (compact 0 [(true, ())]).lookup 1 false = .absent := by decide

private inductive Edit where
  | insert | delete | skip
  deriving DecidableEq

private def journal (revision cursor : Nat) : List Edit → List ((Nat × Edit) × (Nat × Nat))
  | [] => []
  | edit :: tail =>
    let after := if edit = .insert then cursor + 1 else cursor
    ((revision, edit), cursor, after) :: journal (revision + 1) after tail

/-- The single inserted scalar is deleted immediately. Both logs end at
cursor one. At the shared skip the two empty allocations compare unequal. -/
theorem zero_debit_needs_cursor :
    let early := journal 0 0 [.insert, .delete, .skip, .skip, .skip]
    let late := journal 0 0 [.skip, .skip, .skip, .insert, .delete]
    (early.getLast?.map Prod.snd).map Prod.snd = some 1 ∧
    (late.getLast?.map Prod.snd).map Prod.snd = some 1 ∧
    (compact 3 early).lookup 2 (2, .skip) = .replay (1, 1) ∧
    (compact 3 late).lookup 2 (2, .skip) = .replay (0, 0) := by decide

/-- A hole below a high-water mark is still undecided. -/
theorem holes_defeat_frontier :
    let dense := [some true, some true]
    let sparse := [none, some true]
    dense.length = sparse.length ∧ dense[0]? = some (some true) ∧
      sparse[0]? = some none := by decide

end Minerva.Experiments.OfflineRetention.Controls

/-- info: 'Minerva.Experiments.OfflineRetention.Controls.same_spend_different_winner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.Controls.same_spend_different_winner

/-- info: 'Minerva.Experiments.OfflineRetention.Controls.zero_debit_needs_cursor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.Controls.zero_debit_needs_cursor

/-- info: 'Minerva.Experiments.OfflineRetention.Controls.holes_defeat_frontier' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.Controls.holes_defeat_frontier
