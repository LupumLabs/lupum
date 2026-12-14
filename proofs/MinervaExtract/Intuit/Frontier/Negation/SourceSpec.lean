import Intuit.Frontier.Negation.Availability
import Intuit.Frontier.Negation.Evidence
import Intuit.Frontier.Soundness

/-! Source-local readiness, discharge, and the three returned scratch regions. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

abbrev sourceSubject (Q : frontier.FrontierQuery) (valid : Query.Valid Q) := Check.subject Q valid

abbrev root (Q : frontier.FrontierQuery) (valid : Query.Valid Q) : Encoding.World Q.observation :=
  ⟨Q.query.world.val, (sourceSubject Q valid).world⟩

def entry (proofs : frontier.negation.FrontierProofs) (position : Std.Usize) : frontier.negation.FrontierProof :=
  proofs.entries.val.getD position.val ⟨0#usize, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩⟩

def NamedEvidence (proofs : frontier.negation.FrontierProofs) (source position : Std.Usize) : Prop :=
  position.val < proofs.entries.val.length ∧ (entry proofs position).source = source ∧
    EvidenceRanges proofs (entry proofs position)

def sourceUsed : frontier.negation.SourceOutcome → Std.Usize
  | .Skipped used | .Refuted used | .Sealed _ used => used

def SourceReady (encoding : cnf.Cnf) (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (proofs : frontier.negation.FrontierProofs) (position : Std.Usize)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits) : Prop :=
  0 < limits.work.val ∧
    (Intuit.Frame.access Q.observation.reachability.frame Q.query.world.val source.val = true →
      if (Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted = true then
        1 + Q.observation.reachability.frame.worlds.val ≤ limits.work.val ∧
          (Scan.Sealed Q.observation source.val → ∀ values (bound : Rup.SourceAssumptions Q.observation ⟨source.val, inside⟩ values),
            Evaluation.Capacity (Classical.query Q.query.formula values) scratch.evaluation limits ∧
              1 + Q.observation.reachability.frame.worlds.val +
                Classical.work Q.query.formula values (profile_input (sourceSubject Q valid) bound) ≤ limits.work.val)
      else
        NamedEvidence proofs source position ∧
          ∀ values (_ : Rup.SourceAssumptions Q.observation ⟨source.val, inside⟩ values) selected,
            SelectedEvidence proofs (entry proofs position) selected → ∀ remaining : Std.Usize,
              remaining.val + 1 = limits.work.val →
              PendingReady encoding selected values scratch.assignments scratch.trail { limits with work := remaining })

def SourceReturned (encoding : cnf.Cnf) (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (proofs : frontier.negation.FrontierProofs) (position : Std.Usize)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits)
    (afterAssignments : Intuit.Rup.Assignments) (afterTrail : Slice Std.Usize) : frontier.negation.SourceOutcome → Prop
  | .Skipped used =>
      ¬Encoding.Pending Q.observation (root Q valid) ⟨source.val, inside⟩ ∧
      ¬Encoding.Sealed Q.observation (root Q valid) ⟨source.val, inside⟩ ∧
      used.val = 1 + if Intuit.Frame.access Q.observation.reachability.frame Q.query.world.val source.val = true
        then Q.observation.reachability.frame.worlds.val else 0
  | .Refuted used =>
      Encoding.Pending Q.observation (root Q valid) ⟨source.val, inside⟩ ∧ NamedEvidence proofs source position ∧
      CNF.Unsatisfiable (Encoding.pendingCNF (sourceSubject Q valid) ⟨source.val, inside⟩) ∧
      ∃ values, Rup.SourceAssumptions Q.observation ⟨source.val, inside⟩ values ∧ ∃ selected remaining leafUsed,
        SelectedEvidence proofs (entry proofs position) selected ∧ remaining.val + 1 = limits.work.val ∧
        PendingReturned encoding selected values scratch.assignments scratch.trail
          { limits with work := remaining } leafUsed afterAssignments afterTrail ∧
        used.val = 1 + leafUsed.val
  | .Sealed forced used =>
      Encoding.Sealed Q.observation (root Q valid) ⟨source.val, inside⟩ ∧
      forced = (Evaluation.rootFormula (sourceSubject Q valid)).classicalValue (Encoding.known Q.observation ⟨source.val, inside⟩) ∧
      ∃ values, ∃ bound : Rup.SourceAssumptions Q.observation ⟨source.val, inside⟩ values,
        used.val = 1 + Q.observation.reachability.frame.worlds.val +
          Classical.work Q.query.formula values (profile_input (sourceSubject Q valid) bound)

def SourceFrame (encoding : cnf.Cnf) (Q : frontier.FrontierQuery)
    (before afterAssignments afterTrail afterEvaluation : frontier.negation.NegationScratch) : Prop :=
  Intuit.Rup.Frame none before.assignments afterAssignments.assignments encoding.«variables».val ∧
    Intuit.Rup.Frame 0#usize before.trail afterTrail.trail encoding.«variables».val ∧
    Preserves before.evaluation afterEvaluation.evaluation 0 Q.query.formula.nodes.val.length

def SourcePost (encoding : cnf.Cnf) (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (proofs : frontier.negation.FrontierProofs) (position : Std.Usize)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits)
    (result : core.result.Result frontier.negation.SourceOutcome frontier.negation.NegationError)
    (afterAssignments afterTrail afterEvaluation : frontier.negation.NegationScratch) : Prop :=
  SourceFrame encoding Q scratch afterAssignments afterTrail afterEvaluation ∧
    match result with
    | .Err _ => ¬SourceReady encoding Q valid source inside proofs position scratch limits
    | .Ok checked =>
        0 < (sourceUsed checked).val ∧ (sourceUsed checked).val ≤ limits.work.val ∧
        SourceReturned encoding Q valid source inside proofs position scratch limits
          afterAssignments.assignments afterTrail.trail checked

theorem source_frame_refl (encoding : cnf.Cnf) (Q : frontier.FrontierQuery) (scratch : frontier.negation.NegationScratch) :
    SourceFrame encoding Q scratch scratch scratch scratch :=
  ⟨Intuit.Rup.frame_refl .., Intuit.Rup.frame_refl .., preserves_refl ..⟩

theorem source_work (result : frontier.negation.SourceOutcome) :
    frontier.negation.SourceOutcome.work result = ok (sourceUsed result) := by
  cases result <;> rfl

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.source_frame_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.source_frame_refl

/-- info: 'Intuit.Frontier.Negation.source_work' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.source_work
