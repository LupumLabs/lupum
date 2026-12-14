import Intuit.Dense.Admission
import Intuit.Dense.Positions
import Intuit.Dense.Semantics

/-! Actual admitted rows determine a semantic certificate without validating its assertions. -/

namespace Intuit.Dense.Admission

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

noncomputable def semanticExclusion (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (raw : Option dense.certificate.DenseExclusion) (valid : ExclusionValid Q.query.formula raw) :
    Option (Signature.Exclusion (BoundaryCoverage.program Q checked)) :=
  match raw with
  | none => none
  | some entry => some {
      reason := (implicationPositions Q.query.formula.nodes (Frontier.Check.subject Q checked).nodes).symm
        ⟨⟨entry.implication.val, valid.2.1⟩, by
          simpa only [List.getD_eq_getElem (hn := valid.2.1)] using valid.2.2⟩
      rank := ⟨entry.rank.val, valid.1⟩ }

def ExclusionRepresents (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (raw : Option dense.certificate.DenseExclusion) : Option (Signature.Exclusion (BoundaryCoverage.program Q checked)) → Prop
  | none => raw = none
  | some entry => ∃ source, raw = some source ∧ entry.rank.val = source.rank.val ∧
      ((BoundaryCoverage.program Q checked).implicationAt entry.reason).position.val = source.implication.val

theorem exclusion_represents (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (raw : Option dense.certificate.DenseExclusion) (valid : ExclusionValid Q.query.formula raw) :
    ExclusionRepresents Q checked raw (semanticExclusion Q checked raw valid) := by
  cases raw with
  | none => rfl
  | some entry =>
    refine ⟨entry, rfl, rfl, ?_⟩
    rw [← implication_position]
    simp only [Equiv.apply_symm_apply]

theorem world_carrier (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q) :
    Q.query.model.frame.worlds = Q.observation.reachability.frame.worlds ∧
      Q.query.model.frame.worlds.val = Q.observation.reachability.rows.prefixes.val.length := by
  have carrier : Q.query.model.frame.worlds = Q.observation.reachability.frame.worlds :=
    congrArg (fun M : model.Model => M.frame.worlds) checked.model
  exact ⟨carrier, congrArg (fun u : Std.Usize => u.val) (carrier.trans checked.observation.built.worlds)⟩

def semanticReason (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (raw : dense.certificate.DenseReason) (valid : ReasonValid Q.query.model.frame.worlds.val raw) :
    BoundaryAssignment.CaseReason Q.observation.reachability.frame.worlds.val :=
  match raw with
  | .Conclusion => .conclusion
  | .InvalidLocal world => .invalidLocal ⟨world.val, by rw [←(world_carrier Q checked).1]; exact valid⟩
  | .Nonpersistent source target => .nonpersistent
      ⟨source.val, by rw [←(world_carrier Q checked).1]; exact valid.1⟩
      ⟨target.val, by rw [←(world_carrier Q checked).1]; exact valid.2⟩
  | .Excluded world => .excluded ⟨world.val, by rw [←(world_carrier Q checked).1]; exact valid⟩

def ReasonRepresents {n : ℕ} (raw : dense.certificate.DenseReason) : BoundaryAssignment.CaseReason n → Prop
  | .conclusion => raw = .Conclusion
  | .invalidLocal world => ∃ source, raw = .InvalidLocal source ∧ source.val = world.val
  | .nonpersistent source target => ∃ left right, raw = .Nonpersistent left right ∧
      left.val = source.val ∧ right.val = target.val
  | .excluded world => ∃ source, raw = .Excluded source ∧ source.val = world.val

theorem reason_represents (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q)
    (raw : dense.certificate.DenseReason) (valid : ReasonValid Q.query.model.frame.worlds.val raw) :
    ReasonRepresents raw (semanticReason Q checked raw valid) := by
  cases raw with
  | Conclusion => rfl
  | InvalidLocal world | Excluded world => exact ⟨world, rfl, rfl⟩
  | Nonpersistent source target => exact ⟨source, target, rfl, rfl, rfl⟩

theorem table_dimensions (layout : dense.DenseLayout) (checked : Frontier.Query.Valid layout.subject)
    (sized : Matches layout.subject layout) (excluded : Exclusions) (cases : Reasons)
    (valid : TablesValid layout excluded cases) :
    excluded.val.length = 2 ^ (layout.subject.observation.atoms.val + (BoundaryCoverage.program layout.subject checked).impCount) ∧
      cases.val.length = 2 ^ (Fintype.card (BoundaryAssignment.PendingWorld (Presentation.semantic checked.observation)) *
        (BoundaryCoverage.program layout.subject checked).impCount) := by
  exact ⟨valid.exclusionsLength.trans (sized.signatures.trans (congrArg (fun n : ℕ => 2 ^ n) (signature_width layout.subject checked).symm)),
    valid.reasonsLength.trans (sized.cases.trans (congrArg (fun n : ℕ => 2 ^ n) (assignment_width layout.subject checked).symm))⟩

noncomputable def semantic (layout : dense.DenseLayout) (checked : Frontier.Query.Valid layout.subject)
    (sized : Matches layout.subject layout) (excluded : Exclusions) (cases : Reasons)
    (valid : TablesValid layout excluded cases) : BoundaryCoverage.Certificate layout.subject checked where
  exclusions := Vector.ofFn fun i => semanticExclusion layout.subject checked (excluded.val.getD i.val none)
    (valid.exclusions i.val (by rw [(table_dimensions layout checked sized excluded cases valid).1]; exact i.isLt))
  reasons := Vector.ofFn fun i => semanticReason layout.subject checked (cases.val.getD i.val .Conclusion)
    (valid.reasons i.val (by rw [(table_dimensions layout checked sized excluded cases valid).2]; exact i.isLt))

def Represents (Q : frontier.FrontierQuery) (checked : Frontier.Query.Valid Q) (excluded : Exclusions) (cases : Reasons)
    (certificate : BoundaryCoverage.Certificate Q checked) : Prop :=
  (∀ i : Fin certificate.exclusions.size, ExclusionRepresents Q checked (excluded.val.getD i.val none) certificate.exclusions[i.val]) ∧
    (∀ i : Fin certificate.reasons.size, ReasonRepresents (cases.val.getD i.val .Conclusion) certificate.reasons[i.val])

theorem semantic_represents (layout : dense.DenseLayout) (checked : Frontier.Query.Valid layout.subject)
    (sized : Matches layout.subject layout) (excluded : Exclusions) (cases : Reasons)
    (valid : TablesValid layout excluded cases) :
    Represents layout.subject checked excluded cases (semantic layout checked sized excluded cases valid) := by
  constructor
  · intro i
    simp only [semantic, Vector.getElem_ofFn]
    exact exclusion_represents layout.subject checked _ _
  · intro i
    simp only [semantic, Vector.getElem_ofFn]
    exact reason_represents layout.subject checked _ _

theorem returned_tables (layout : dense.DenseLayout) (excluded : Exclusions) (cases : Reasons) (limits : error.Limits)
    (admitted : dense.certificate.DenseCertificate)
    (accepted : dense.certificate.DenseLayout.certificate layout excluded cases limits = ok (.Ok admitted)) :
    admitted.layout = layout ∧ admitted.exclusions = excluded ∧ admitted.reasons = cases ∧
      TablesValid admitted.layout admitted.exclusions admitted.reasons := by
  obtain ⟨_, valid, _, retained, exclusions, reasons, _⟩ := returned layout excluded cases limits admitted accepted
  exact ⟨retained, exclusions, reasons, by simpa only [retained, exclusions, reasons] using valid⟩

theorem constructed (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (excluded : Exclusions) (cases : Reasons) (limits : error.Limits) (admitted : dense.certificate.DenseCertificate)
    (accepted : intuit_dense_certificate_extraction_root layout excluded cases limits = ok (.Ok admitted)) :
    admitted.layout.subject = Q ∧ admitted.exclusions = excluded ∧ admitted.reasons = cases ∧
      admitted.admission_work.val = layout.signatures.val + layout.cases.val ∧
      ∃ checked : Frontier.Query.Valid admitted.layout.subject,
      ∃ certificate : BoundaryCoverage.Certificate admitted.layout.subject checked,
        Represents admitted.layout.subject checked admitted.exclusions admitted.reasons certificate := by
  obtain ⟨_, _, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q queried
  have dimensions := (layout_sound Q sizing layout sized).1
  obtain ⟨_, tables, _, retained, exclusions, reasons, work⟩ := returned layout excluded cases limits admitted accepted
  have subject : admitted.layout.subject = Q := by rw [retained, dimensions.retained]
  have admittedChecked : Frontier.Query.Valid admitted.layout.subject := subject ▸ checked
  have admittedSized : Matches admitted.layout.subject admitted.layout := by
    rw [subject, retained]
    exact dimensions
  have admittedTables : TablesValid admitted.layout admitted.exclusions admitted.reasons := by
    simpa only [retained, exclusions, reasons] using tables
  exact ⟨subject, exclusions, reasons, by rw [work, tables.exclusionsLength, tables.reasonsLength], admittedChecked,
    semantic admitted.layout admittedChecked admittedSized admitted.exclusions admitted.reasons admittedTables,
    semantic_represents admitted.layout admittedChecked admittedSized admitted.exclusions admitted.reasons admittedTables⟩

end Intuit.Dense.Admission

/-- info: 'Intuit.Dense.Admission.exclusion_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.exclusion_represents

/-- info: 'Intuit.Dense.Admission.world_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.world_carrier

/-- info: 'Intuit.Dense.Admission.reason_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.reason_represents

/-- info: 'Intuit.Dense.Admission.table_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.table_dimensions

/-- info: 'Intuit.Dense.Admission.semantic_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.semantic_represents

/-- info: 'Intuit.Dense.Admission.returned_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.returned_tables

/-- info: 'Intuit.Dense.Admission.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.constructed

/-- info: 'Intuit.Dense.Admission.semanticExclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.semanticExclusion

/-- info: 'Intuit.Dense.Admission.semanticReason' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.semanticReason

/-- info: 'Intuit.Dense.Admission.semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.semantic
