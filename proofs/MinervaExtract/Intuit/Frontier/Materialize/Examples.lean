import Intuit.Frontier.Materialize.Soundness

/-! Refusal preserves all storage; successful evidence remains bound to its inputs. -/

namespace Intuit.Frontier.Materialize

open Aeneas Aeneas.Std Result intuit

theorem refusal_preserves (witness : frontier.FrontierWitness) (input : Input witness)
    (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (valuation : Slice Bool) (embedding : Slice Std.Usize) (limits : error.Limits)
    (error : frontier.materialize.MaterializationError) (after : Buffers)
    (refused : frontier.materialize.FrontierWitness.materialize witness prefixes entries valuation embedding limits =
      ok (.Err error, after)) : after = (prefixes, entries, valuation, embedding) := by
  obtain ⟨pair, run, outcome⟩ := construct witness input prefixes entries valuation embedding limits
  have same : pair = (.Err error, after) := Result.ok.inj (run.symm.trans refused)
  subst pair
  exact outcome.1

example (witness other : frontier.FrontierWitness) (input : Input witness) (_otherInput : Input other)
    (prefixes _otherPrefixes : Slice rows.RowPrefix) (entries _otherEntries : Slice (Option Std.Usize))
    (valuation _otherValuation : Slice Bool) (embedding _otherEmbedding : Slice Std.Usize) (limits : error.Limits)
    (tables _otherTables : frontier.materialize.FrontierTables) (after _otherAfter : Buffers)
    (success : frontier.materialize.FrontierWitness.materialize witness prefixes entries valuation embedding limits =
      ok (.Ok tables, after)) : True := by
  have _sound := returned witness input prefixes entries valuation embedding limits tables after success
  fail_if_success
    have wrong := returned other _otherInput prefixes entries valuation embedding limits tables after success
  fail_if_success
    have wrong := returned witness input _otherPrefixes entries valuation embedding limits tables after success
  fail_if_success
    have wrong := returned witness input prefixes _otherEntries valuation embedding limits tables after success
  fail_if_success
    have wrong := returned witness input prefixes entries _otherValuation embedding limits tables after success
  fail_if_success
    have wrong := returned witness input prefixes entries valuation _otherEmbedding limits tables after success
  fail_if_success
    have wrong := returned witness input prefixes entries valuation embedding limits _otherTables after success
  fail_if_success
    have wrong := returned witness input prefixes entries valuation embedding limits tables _otherAfter success
  trivial

end Intuit.Frontier.Materialize

/-- info: 'Intuit.Frontier.Materialize.refusal_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Materialize.refusal_preserves
