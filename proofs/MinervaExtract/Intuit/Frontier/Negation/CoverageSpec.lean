import Intuit.Frontier.Negation.Source

/-! Ordered evidence consumption and the obligations discharged before a cursor. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

def pendingSources (Q : frontier.FrontierQuery) (stop : ℕ) : List ℕ :=
  (List.range stop).filter fun source =>
    Intuit.Frame.access Q.observation.reachability.frame Q.query.world.val source &&
      !(Intuit.Rows.header Q.observation.reachability.rows source).exhausted

def consumedSources (proofs : frontier.negation.FrontierProofs) (position : ℕ) : List ℕ :=
  (proofs.entries.val.take position).map fun evidence => evidence.source.val

def Discharged (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (source : Encoding.World Q.observation) : Prop :=
  (Encoding.Pending Q.observation (root Q valid) source →
    CNF.Unsatisfiable (Encoding.pendingCNF (sourceSubject Q valid) source)) ∧
  (Encoding.Sealed Q.observation (root Q valid) source →
    (Evaluation.rootFormula (sourceSubject Q valid)).classicalValue (Encoding.known Q.observation source) = false)

def DischargedBefore (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (stop : ℕ) : Prop :=
  ∀ source : Encoding.World Q.observation, source.val < stop → Discharged Q valid source

theorem pending_sealed_disjoint (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Encoding.World Q.observation)
    (pending : Encoding.Pending Q.observation (root Q valid) source)
    (sealed : Encoding.Sealed Q.observation (root Q valid) source) : False := by
  have closed := sealed_exhausted Q.observation valid.observation (root Q valid) source sealed
  exact Bool.false_ne_true (pending.2.symm.trans closed)

theorem pending_sources_step (Q : frontier.FrontierQuery) (source : ℕ) :
    pendingSources Q (source + 1) = pendingSources Q source ++
      if Intuit.Frame.access Q.observation.reachability.frame Q.query.world.val source &&
        !(Intuit.Rows.header Q.observation.reachability.rows source).exhausted then [source] else [] := by
  simp only [pendingSources, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]

theorem pending_at_iff (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val) :
    (Intuit.Frame.access Q.observation.reachability.frame Q.query.world.val source.val &&
      !(Intuit.Rows.header Q.observation.reachability.rows source.val).exhausted) = true ↔
      Encoding.Pending Q.observation (root Q valid) ⟨source.val, inside⟩ := by
  simp [Encoding.Pending]

theorem consumed_sources_step (proofs : frontier.negation.FrontierProofs) (position : Std.Usize)
    (inside : position.val < proofs.entries.val.length) :
    consumedSources proofs (position.val + 1) =
      consumedSources proofs position.val ++ [(entry proofs position).source.val] := by
  simp only [consumedSources, List.take_succ_eq_append_getElem inside, List.map_append, List.map_cons, List.map_nil]
  rw [entry, List.getD_eq_getElem _ _ inside]

theorem discharged_step (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (source : Std.Usize) (inside : source.val < Q.observation.reachability.frame.worlds.val)
    (prior : DischargedBefore Q valid source.val) (current : Discharged Q valid ⟨source.val, inside⟩) :
    DischargedBefore Q valid (source.val + 1) := by
  intro world before
  change world.val < source.val + 1 at before
  by_cases earlier : world.val < source.val
  · exact prior world earlier
  · have same : world = ⟨source.val, inside⟩ := Fin.ext (by change world.val = source.val; omega)
    subst world
    exact current

theorem discharged_complete (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (covered : DischargedBefore Q valid Q.observation.reachability.frame.worlds.val) :
    Encoding.Obligations (sourceSubject Q valid) :=
  ⟨fun source => (covered source source.isLt).1, fun source => (covered source source.isLt).2⟩

theorem source_frame_trans (encoding : cnf.Cnf) (Q : frontier.FrontierQuery)
    (before assignments trail evaluation finalAssignments finalTrail finalEvaluation : frontier.negation.NegationScratch)
    (first : SourceFrame encoding Q before assignments trail evaluation)
    (second : SourceFrame encoding Q ⟨assignments.assignments, trail.trail, evaluation.evaluation⟩
      finalAssignments finalTrail finalEvaluation) :
    SourceFrame encoding Q before finalAssignments finalTrail finalEvaluation :=
  ⟨Intuit.Rup.frame_trans first.1 second.1, Intuit.Rup.frame_trans first.2.1 second.2.1,
    preserves_trans first.2.2 second.2.2⟩

def CoveragePost (encoding : cnf.Cnf) (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (proofs : frontier.negation.FrontierProofs) (scratch : frontier.negation.NegationScratch)
    (limits : error.Limits) (result : core.result.Result frontier.negation.Coverage frontier.negation.NegationError)
    (afterAssignments afterTrail afterEvaluation : frontier.negation.NegationScratch) : Prop :=
  SourceFrame encoding Q scratch afterAssignments afterTrail afterEvaluation ∧
    match result with
    | .Err _ => True
    | .Ok (.Complete used) => used.val ≤ limits.work.val ∧ Encoding.Obligations (sourceSubject Q valid) ∧
        consumedSources proofs proofs.entries.val.length = pendingSources Q Q.observation.reachability.frame.worlds.val
    | .Ok (.Witness source used) => used.val ≤ limits.work.val ∧
        ∃ inside : source.val < Q.observation.reachability.frame.worlds.val,
          Encoding.Sealed Q.observation (root Q valid) ⟨source.val, inside⟩ ∧
            (Evaluation.rootFormula (sourceSubject Q valid)).classicalValue
              (Encoding.known Q.observation ⟨source.val, inside⟩) = true

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.pending_sealed_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.pending_sealed_disjoint

/-- info: 'Intuit.Frontier.Negation.pending_sources_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.pending_sources_step

/-- info: 'Intuit.Frontier.Negation.pending_at_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.pending_at_iff

/-- info: 'Intuit.Frontier.Negation.consumed_sources_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.consumed_sources_step

/-- info: 'Intuit.Frontier.Negation.discharged_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.discharged_step

/-- info: 'Intuit.Frontier.Negation.discharged_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.discharged_complete

/-- info: 'Intuit.Frontier.Negation.source_frame_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.source_frame_trans
