import Minerva.Experiments.RunKoszul.TwoJobCreditQuery

namespace Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples

private def unitJobs : Footprints :=
  ⟨(1, 1), (1, 1), by decide, by decide⟩

private def fullSummary (charges : List Load) : {s : CreditSummary // s.ValidFor charges} :=
  ⟨CreditSummary.ofCharges charges, CreditSummary.ofCharges_valid charges⟩

private def simultaneous : List Load := [(-1, 0), (0, -1), (1, 0), (0, 1)]
private def delayed : List Load := [(1, 1), (-1, -1), (-1, -1), (1, 1)]

theorem verdict_controls :
    query (fullSummary simultaneous) unitJobs (1, 1) = .connected ⟨2, ⟨(0, 0), (-1, -1)⟩⟩ ∧
      query (fullSummary delayed) unitJobs (1, 1) = .disconnected ∧
      query (fullSummary simultaneous) unitJobs (0, 1) = .endpointInadmissible := by
  decide

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples.verdict_controls' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms verdict_controls

end Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Examples
