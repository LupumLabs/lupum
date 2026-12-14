import Intuit.Frontier.Check
import Intuit.Frontier.Materialize.Layout

/-! The table writers recover their bounds from the checked witness's exact subject. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result intuit

structure Input (witness : frontier.FrontierWitness) : Prop where
  rows : Rows.Valid witness.subject.observation.reachability.rows
  source : witness.source.val < witness.subject.observation.reachability.rows.prefixes.val.length
  valuation : witness.subject.observation.values.val.length =
    witness.subject.observation.reachability.rows.prefixes.val.length * witness.subject.observation.atoms.val
  profile : witness.values.val.length = witness.subject.observation.atoms.val

theorem input (witness : frontier.FrontierWitness) (valid : Query.Valid witness.subject)
    (candidate : Check.Candidate witness.subject witness.source witness.values) : Input witness := by
  obtain ⟨classical, inside, _⟩ := candidate
  have worlds := valid.observation.built.worlds
  have vocabulary := valid.query.subject.vocabulary
  rw [valid.model] at vocabulary inside
  refine ⟨valid.observation.rows, ?_, ?_, ?_⟩
  · simpa only [Presentation.rawModel, worlds, Slice.len_val] using inside
  · have shape := valid.observation.model.2.1
    simpa only [Presentation.rawModel, worlds, Slice.len_val] using shape
  · exact classical.length.trans (congrArg UScalar.val vocabulary)

theorem input_of_check (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (source : Std.Usize)
    (values scratch : Slice Bool) (limits : error.Limits) (witness : frontier.FrontierWitness)
    (updated : Slice Bool)
    (success : frontier.FrontierQuery.check Q source values scratch limits = ok (.Ok (some witness), updated)) :
    Input witness := by
  obtain ⟨_, ⟨_, classical, inside, admissible, positive, _⟩, subject, origin, profile, _⟩ :=
    Check.returned Q valid source values scratch limits witness updated success
  apply input witness
  · exact subject ▸ valid
  · rw [subject, origin, profile]
    exact ⟨classical, inside, admissible, positive⟩

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.Input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.Input

/-- info: 'Intuit.Frontier.Materialize.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.input

/-- info: 'Intuit.Frontier.Materialize.input_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.input_of_check
