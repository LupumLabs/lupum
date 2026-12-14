import MinervaOrder.IntuitionisticTableAdmission
import MinervaOrder.IntuitionisticCertificateCompleteness
import Intuit.Frontier.Soundness
import Intuit.Refutation

/-! Executable semantic table checking for existing generated query types. -/

namespace Intuit.BoundaryCoverage

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic
open MinervaOrder.Intuitionistic.Finite
open BoundaryAssignment

abbrev program (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) :=
  Intuit.Formula.program Q.query.formula.nodes (Frontier.Check.subject Q valid).nodes
    Q.query.formula.nodes.val.length le_rfl

abbrev point (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) :=
  (⟨Q.query.world.val, (Frontier.Check.subject Q valid).world⟩ : Fin Q.observation.reachability.frame.worlds.val)

def request : RootClaim → completion.query.Claim
  | .forced => .Forced
  | .notForced => .NotForced

abbrev Accepted (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) (claim : RootClaim)
    (records : Signature.Exclusions (program Q valid)) {count : ℕ}
    (table : Cases (Presentation.semantic valid.observation) (program Q valid) count) :=
  BoundaryAssignment.Valid (Presentation.semantic valid.observation)
    (Intuit.Model.semantic (Presentation.rawModel Q.observation) valid.observation.model)
    (program Q valid) (point Q valid) (Evaluation.root (Frontier.Check.subject Q valid)) claim records table

theorem accepted_sound (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) (claim : RootClaim)
    (records : Signature.Exclusions (program Q valid)) {count : ℕ}
    (table : Cases (Presentation.semantic valid.observation) (program Q valid) count)
    (accepted : Accepted Q valid claim records table) (C : Completion (Frontier.exploration valid.observation)) :
    (Refutation.claim (request claim)).Holds C.model ⟨C.embed (point Q valid)⟩
      (Evaluation.rootFormula (Frontier.Check.subject Q valid)) := by
  have sound := BoundaryAssignment.sound (Presentation.semantic valid.observation)
    (Intuit.Model.semantic (Presentation.rawModel Q.observation) valid.observation.model)
    (program Q valid) (point Q valid) (Evaluation.root (Frontier.Check.subject Q valid)) claim records table accepted C
  cases claim <;> exact sound

theorem constructed_subject (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (returned : frontier.Presentation.frontier_query P F world = ok (.Ok Q)) :
    ∃ checked : Frontier.Query.Valid Q, Q.observation = P ∧
      Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧
      ∀ claim records count (table : Cases (Presentation.semantic checked.observation) (program Q checked) count),
        Accepted Q checked claim records table → ∀ C : Completion (Frontier.exploration checked.observation),
          (Refutation.claim (request claim)).Holds C.model ⟨C.embed (point Q checked)⟩
            (Evaluation.rootFormula (Frontier.Check.subject Q checked)) := by
  obtain ⟨same, matched, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q returned
  exact ⟨checked, same, matched, fun claim records _ table accepted =>
    accepted_sound Q checked claim records table accepted⟩

abbrev Certificate (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) :=
  CertificateCheck.Certificate (Presentation.semantic valid.observation) (program Q valid)

def check (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) (claim : RootClaim)
    (certificate : Certificate Q valid) (limits : TableAdmission.Limits) : TableAdmission.Outcome :=
  TableAdmission.check (Presentation.semantic valid.observation)
    (Intuit.Model.semantic (Presentation.rawModel Q.observation) valid.observation.model)
    (program Q valid) (point Q valid) (Evaluation.root (Frontier.Check.subject Q valid)) claim certificate limits

theorem checked_sound (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) (claim : RootClaim)
    (certificate : Certificate Q valid) (limits : TableAdmission.Limits)
    (accepted : check Q valid claim certificate limits = .accepted)
    (C : Completion (Frontier.exploration valid.observation)) :
    (Refutation.claim (request claim)).Holds C.model ⟨C.embed (point Q valid)⟩
      (Evaluation.rootFormula (Frontier.Check.subject Q valid)) := by
  have sound := TableAdmission.accepted_sound (Presentation.semantic valid.observation)
    (Intuit.Model.semantic (Presentation.rawModel Q.observation) valid.observation.model)
    (program Q valid) (point Q valid) (Evaluation.root (Frontier.Check.subject Q valid)) claim certificate limits accepted C
  cases claim <;> exact sound

theorem constructed_checked_subject (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (returned : frontier.Presentation.frontier_query P F world = ok (.Ok Q)) :
    ∃ checked : Frontier.Query.Valid Q, Q.observation = P ∧
      Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧
      ∀ claim (certificate : Certificate Q checked) limits,
        check Q checked claim certificate limits = .accepted → ∀ C : Completion (Frontier.exploration checked.observation),
          (Refutation.claim (request claim)).Holds C.model ⟨C.embed (point Q checked)⟩
            (Evaluation.rootFormula (Frontier.Check.subject Q checked)) := by
  obtain ⟨same, matched, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q returned
  exact ⟨checked, same, matched, fun claim certificate limits accepted =>
    checked_sound Q checked claim certificate limits accepted⟩

theorem checked_iff_universal (Q : frontier.FrontierQuery) (valid : Frontier.Query.Valid Q) (claim : RootClaim)
    (limits : TableAdmission.Limits)
    (ready : ∃ layout, TableAdmission.prepare (Presentation.semantic valid.observation) (program Q valid)
      limits = .ok layout) :
    (∃ certificate : Certificate Q valid, check Q valid claim certificate limits = .accepted) ↔
      ∀ C : Completion (Frontier.exploration valid.observation),
        (Refutation.claim (request claim)).Holds C.model ⟨C.embed (point Q valid)⟩
          (Evaluation.rootFormula (Frontier.Check.subject Q valid)) := by
  constructor
  · rintro ⟨certificate, accepted⟩
    exact checked_sound Q valid claim certificate limits accepted
  · intro universal
    apply (TableAdmission.accepted_iff_universal (Presentation.semantic valid.observation)
      (Intuit.Model.semantic (Presentation.rawModel Q.observation) valid.observation.model)
      (program Q valid) (point Q valid) (Evaluation.root (Frontier.Check.subject Q valid)) claim limits ready).mpr
    intro C
    cases claim <;> exact universal C

theorem constructed_complete_subject (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (returned : frontier.Presentation.frontier_query P F world = ok (.Ok Q)) :
    ∃ checked : Frontier.Query.Valid Q, Q.observation = P ∧
      Intuit.Query.Matches (Presentation.rawModel P) F world Q.query ∧
      ∀ claim limits,
        (∃ layout, TableAdmission.prepare (Presentation.semantic checked.observation) (program Q checked)
          limits = .ok layout) →
        ((∃ certificate : Certificate Q checked, check Q checked claim certificate limits = .accepted) ↔
          ∀ C : Completion (Frontier.exploration checked.observation),
            (Refutation.claim (request claim)).Holds C.model ⟨C.embed (point Q checked)⟩
              (Evaluation.rootFormula (Frontier.Check.subject Q checked))) := by
  obtain ⟨same, matched, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q returned
  exact ⟨checked, same, matched, fun claim limits ready => checked_iff_universal Q checked claim limits ready⟩

end Intuit.BoundaryCoverage

/-- info: 'Intuit.BoundaryCoverage.accepted_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.BoundaryCoverage.accepted_sound

/-- info: 'Intuit.BoundaryCoverage.constructed_subject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.BoundaryCoverage.constructed_subject

/-- info: 'Intuit.BoundaryCoverage.checked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.BoundaryCoverage.checked_sound

/-- info: 'Intuit.BoundaryCoverage.constructed_checked_subject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.BoundaryCoverage.constructed_checked_subject

/-- info: 'Intuit.BoundaryCoverage.checked_iff_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.BoundaryCoverage.checked_iff_universal

/-- info: 'Intuit.BoundaryCoverage.constructed_complete_subject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.BoundaryCoverage.constructed_complete_subject
