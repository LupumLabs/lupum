import Intuit.Frontier

namespace Intuit.FrontierExamples

open Aeneas Aeneas.Std Result intuit

private def point (closed : Bool) : presentation.Presentation :=
  ⟨⟨⟨⟨[⟨0#usize, closed⟩], by scalar_tac⟩, ⟨[], by simp⟩⟩,
    ⟨1#usize, ⟨[true], by scalar_tac⟩⟩⟩,
    2#usize, ⟨[false, true], by scalar_tac⟩⟩

theorem pending_profile_allows_new_truth :
    Frontier.Profile (point false) ⟨0, by decide⟩ (fun _ => true) := by
  unfold Frontier.Profile
  decide

theorem pending_profile_keeps_every_true_atom :
    ¬Frontier.Profile (point false) ⟨0, by decide⟩ (fun _ => false) := by
  unfold Frontier.Profile
  decide

theorem sealed_profile_rejects_changed_false_atom :
    ¬Frontier.Profile (point true) ⟨0, by decide⟩ (fun _ => true) := by
  unfold Frontier.Profile
  decide

theorem sealed_profile_accepts_exact_values :
    Frontier.Profile (point true) ⟨0, by decide⟩ (fun atom => atom.val == 1) := by
  unfold Frontier.Profile
  decide

private def cycle (closed : Bool) : presentation.Presentation :=
  ⟨⟨⟨⟨[⟨1#usize, true⟩, ⟨2#usize, closed⟩], by scalar_tac⟩,
      ⟨[some 1#usize, some 0#usize], by scalar_tac⟩⟩,
    ⟨2#usize, ⟨[true, true, true, true], by scalar_tac⟩⟩⟩,
    1#usize, ⟨[false, false], by scalar_tac⟩⟩

theorem terminal_cycle_with_pending_row_allows_growth :
    Frontier.Profile (cycle false) ⟨0, by decide⟩ (fun _ => true) := by
  unfold Frontier.Profile
  decide

theorem sealed_cycle_rejects_growth :
    ¬Frontier.Profile (cycle true) ⟨0, by decide⟩ (fun _ => true) := by
  unfold Frontier.Profile
  decide

theorem sealed_cycle_accepts_exact_values :
    Frontier.Profile (cycle true) ⟨0, by decide⟩ (fun _ => false) := by
  unfold Frontier.Profile
  decide

-- Generated construction cannot certify another presentation or formula.
example (P other : presentation.Presentation) (_valid : Presentation.Valid P)
    (_otherValid : Presentation.Valid other) (F otherFormula : formula.Formula) (world : Std.Usize)
    (_nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (_nonempty : F.nodes.val.length ≠ 0)
    (_otherNodes : Intuit.Formula.Valid otherFormula.atoms.val otherFormula.nodes)
    (_otherNonempty : otherFormula.nodes.val.length ≠ 0) (Q : query.Query)
    (_constructed : query.Model.query (Presentation.rawModel P) F world = ok (.Ok Q)) : True := by
  obtain ⟨_subject, _matched, _frontier⟩ :=
    Frontier.constructed_query P _valid F world _nodes _nonempty Q _constructed
  fail_if_success
    have wrong := Frontier.constructed_query other _otherValid F world _nodes _nonempty Q _constructed
  fail_if_success
    have wrong := Frontier.constructed_query P _valid otherFormula world _otherNodes _otherNonempty Q _constructed
  trivial

end Intuit.FrontierExamples

/-- info: 'Intuit.FrontierExamples.pending_profile_allows_new_truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.FrontierExamples.pending_profile_allows_new_truth

/-- info: 'Intuit.FrontierExamples.pending_profile_keeps_every_true_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.FrontierExamples.pending_profile_keeps_every_true_atom

/-- info: 'Intuit.FrontierExamples.sealed_profile_rejects_changed_false_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.FrontierExamples.sealed_profile_rejects_changed_false_atom

/-- info: 'Intuit.FrontierExamples.sealed_profile_accepts_exact_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.FrontierExamples.sealed_profile_accepts_exact_values

/-- info: 'Intuit.FrontierExamples.terminal_cycle_with_pending_row_allows_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.FrontierExamples.terminal_cycle_with_pending_row_allows_growth

/-- info: 'Intuit.FrontierExamples.sealed_cycle_rejects_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.FrontierExamples.sealed_cycle_rejects_growth

/-- info: 'Intuit.FrontierExamples.sealed_cycle_accepts_exact_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.FrontierExamples.sealed_cycle_accepts_exact_values
