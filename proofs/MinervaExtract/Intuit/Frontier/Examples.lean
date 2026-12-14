import Intuit.Frontier.Soundness

/-! Returned witnesses cannot be reassigned to another observation or profile. -/

namespace Intuit.Frontier.Examples

open Aeneas Aeneas.Std Result intuit

theorem retained_profile (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (values scratch : Slice Bool) (limits : error.Limits)
    (witness : frontier.FrontierWitness) (updated : Slice Bool)
    (success : frontier.FrontierQuery.check Q source values scratch limits = ok (.Ok (some witness), updated)) :
    witness.subject = Q ∧ witness.source = source ∧ witness.values = values := by
  have checked := Check.sound Q valid source values scratch limits witness updated success
  exact ⟨checked.1, checked.2.1, checked.2.2.1⟩

theorem insufficient_capacity_has_no_witness (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (values scratch : Slice Bool) (limits : error.Limits)
    (capacity : ¬Capacity Q scratch limits) :
    ¬∃ witness updated, frontier.FrontierQuery.check Q source values scratch limits =
      ok (.Ok (some witness), updated) := by
  rw [Check.accepts_iff Q valid]
  exact fun ready => capacity ready.1

example (P other : presentation.Presentation) (_valid : Presentation.Valid P)
    (_otherValid : Presentation.Valid other) (F otherFormula : formula.Formula)
    (_nodes : Intuit.Formula.Valid F.atoms.val F.nodes) (_nonempty : F.nodes.val.length ≠ 0)
    (_otherNodes : Intuit.Formula.Valid otherFormula.atoms.val otherFormula.nodes)
    (_otherNonempty : otherFormula.nodes.val.length ≠ 0) (world _otherWorld : Std.Usize)
    (Q _otherQuery : frontier.FrontierQuery) (source _otherSource : Std.Usize)
    (values _otherValues scratch : Slice Bool) (limits : error.Limits)
    (witness : frontier.FrontierWitness) (updated : Slice Bool)
    (_constructed : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (_checked : frontier.FrontierQuery.check Q source values scratch limits = ok (.Ok (some witness), updated)) :
    True := by
  have _sound := Check.sound_of_construction P _valid F _nodes _nonempty world Q _constructed
    source values scratch limits witness updated _checked
  fail_if_success
    have wrong := Check.sound_of_construction other _otherValid F _nodes _nonempty world Q _constructed
      source values scratch limits witness updated _checked
  fail_if_success
    have wrong := Check.sound_of_construction P _valid otherFormula _otherNodes _otherNonempty world Q _constructed
      source values scratch limits witness updated _checked
  fail_if_success
    have wrong := Check.sound_of_construction P _valid F _nodes _nonempty _otherWorld Q _constructed
      source values scratch limits witness updated _checked
  fail_if_success
    have wrong := Check.sound_of_construction P _valid F _nodes _nonempty world _otherQuery _constructed
      source values scratch limits witness updated _checked
  fail_if_success
    have wrong := Check.sound_of_construction P _valid F _nodes _nonempty world Q _constructed
      _otherSource values scratch limits witness updated _checked
  fail_if_success
    have wrong := Check.sound_of_construction P _valid F _nodes _nonempty world Q _constructed
      source _otherValues scratch limits witness updated _checked
  trivial

end Intuit.Frontier.Examples

/-- info: 'Intuit.Frontier.Examples.retained_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Examples.retained_profile

/-- info: 'Intuit.Frontier.Examples.insufficient_capacity_has_no_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Examples.insufficient_capacity_has_no_witness
