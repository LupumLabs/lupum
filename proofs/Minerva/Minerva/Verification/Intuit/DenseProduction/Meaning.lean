import Minerva.Verification.Intuit.DenseProduction.Selection

/-! The deterministic selected reason refers to the numbered assignment and exact exclusion table. -/

namespace Minerva.Verification.Intuit.DenseProduction

open Aeneas Aeneas.Std Result intuit
open _root_.Intuit _root_.Intuit.Dense
open MinervaOrder.Intuitionistic.Finite

/-- Canonical payloads reconstruct the semantic profile without asserting a work-field view. -/
theorem canonical_profile (selected : dense.access.DenseAssignment)
    (valid : Access.ValidAssignment selected)
    (checked : Frontier.Query.Valid selected.layout.subject)
    (world : Fin (Reconstruct.frame selected).worlds.val) (raw : Std.Usize)
    (position : raw.val = world.val) :
    Profile.rowProfile (canonicalRows selected checked) checked raw = BoundaryAssignment.profile
      (Intuit.Presentation.semantic checked.observation)
      (Reconstruct.interpretation selected checked)
      (BoundaryCoverage.program selected.layout.subject checked)
      ((StorageNumbering.assignmentIndex (Intuit.Presentation.semantic checked.observation)
        (BoundaryCoverage.program selected.layout.subject checked)).symm
        (Access.assignmentIndex selected valid checked)) world := by
  apply Prod.ext
  · funext atom
    simp only [canonicalRows, Profile.rowProfile, Profile.subject, BoundaryAssignment.profile,
      Reconstruct.interpretation, Intuit.Model.semantic, Intuit.Model.value,
      checked.model, Intuit.Presentation.rawModel, position]
  · funext i
    have content := canonicalValues_content selected checked
      ((BoundaryCoverage.program selected.layout.subject checked).implicationAt i).position world
    rw [Reconstruct.semantic_values selected valid checked] at content
    simpa only [canonicalRows, Profile.rowProfile, Profile.worlds, checked.model,
      Intuit.Presentation.rawModel, position, BoundaryAssignment.profile,
      Program.encode, Reconstruct.frame] using content

/-- The physical slice represents exactly the recorded semantic immediate edges. -/
theorem rowSlots_step_iff (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows))
    (source target : Fin (Profile.subject rows).observation.reachability.frame.worlds.val)
    (first second : Std.Usize) (sourcePosition : first.val = source.val)
    (targetPosition : second.val = target.val) :
    (∃ position < (rowSlots rows first).val.length,
      (rowSlots rows first).val.getD position none = some second) ↔
      (Intuit.Presentation.semantic checked.observation).system.step source () target := by
  have sourceWorld : first.val < (Profile.worlds rows).val := by
    simpa only [Profile.worlds, checked.model, Intuit.Presentation.rawModel,
      sourcePosition] using source.isLt
  have targetWorld : second.val < (Profile.worlds rows).val := by
    simpa only [Profile.worlds, checked.model, Intuit.Presentation.rawModel,
      targetPosition] using target.isLt
  have sourceInside : first.val < (Cases.recorded rows).prefixes.val.length := by
    rw [Cases.recorded_worlds rows checked]; exact sourceWorld
  have targetInside : second.val < (Cases.recorded rows).prefixes.val.length := by
    rw [Cases.recorded_worlds rows checked]; exact targetWorld
  exact (Cases.selected_membership (Cases.recorded rows) checked.observation.rows
    first second sourceInside targetInside (rowSlots rows first) rfl
    (rowSlots_selected rows checked first sourceWorld).2).trans
      (Cases.recorded_step (Profile.subject rows).observation checked.observation
        source target first second sourcePosition targetPosition sourceInside targetInside)

/-- Exclusion presence uses the exact storage number of this profile. -/
theorem profileNumber_record (rows : dense.reconstruct.DenseRows)
    (basis : Exclusions.Basis rows.assignment.layout) {raw : Admission.Exclusions}
    (meaning : Exclusions.TableMeaning basis raw) (world : Std.Usize)
    (localRules : Signature.Local basis.code (Profile.rowProfile rows basis.checked world)) :
    raw.val.getD (profileNumber rows basis.checked world) none ≠ none ↔
      CertificateCheck.records basis.code meaning.table
        ⟨Profile.rowProfile rows basis.checked world, localRules⟩ ≠ none := by
  let index : Fin rows.assignment.layout.signatures.val :=
    ⟨profileNumber rows basis.checked world, by
      rw [basis.count]
      exact ((StorageNumbering.signatureIndex basis.code)
        (Profile.rowProfile rows basis.checked world)).isLt⟩
  simpa only [profileNumber, CertificateCheck.records, Exclusions.Basis.index, index] using
    Cases.exclusion_present meaning index

theorem worldPlan_none_iff (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions)
    (source : Std.Usize) :
    (worldPlan rows checked exclusions source).2 = none ↔
      Signature.Local (BoundaryCoverage.program (Profile.subject rows) checked)
        (Profile.rowProfile rows checked source) ∧
      exclusions.val.getD (profileNumber rows checked source) none = none ∧
      (targetPlan rows checked source (rowSlots rows source)).2 = none := by
  classical
  unfold worldPlan
  split
  · rename_i localRules
    cases exclusions.val.getD (profileNumber rows checked source) none <;> simp [localRules]
  · rename_i invalid
    simp [invalid]

theorem worldsPlan_none_at (rows : dense.reconstruct.DenseRows)
    (checked : Frontier.Query.Valid (Profile.subject rows)) (exclusions : Admission.Exclusions)
    (absent : (worldsPlan rows checked exclusions).2 = none)
    (source : Std.Usize) (inside : source.val < (Profile.worlds rows).val) :
    (worldPlan rows checked exclusions source).2 = none := by
  have all := (search_none_iff (worldEntry rows checked exclusions)
    (Profile.worlds rows).val 0).mp absent
  have atSource := all source.val (Nat.zero_le _) (by omega)
  rw [worldEntry_at rows checked exclusions source inside] at atSource
  exact atSource

/-- Every productive branch returns a reason about the same numbered reconstruction. -/
theorem worldPlan_some_meaning (selected : dense.access.DenseAssignment)
    (basis : Exclusions.Basis selected.layout)
    (inside : selected.index.val < selected.layout.cases.val)
    (exclusions : Admission.Exclusions) (meaning : Exclusions.TableMeaning basis exclusions)
    (claim : dense.universal.DenseClaim) (source : Std.Usize)
    (sourceInside : source.val < (Profile.worlds (canonicalRows selected basis.checked)).val)
    (raw : dense.certificate.DenseReason)
    (chosen : (worldPlan (canonicalRows selected basis.checked) basis.checked exclusions source).2 = some raw) :
    ∃ reason, Admission.ReasonRepresents raw reason ∧
      Cases.Law selected ⟨basis.sized, inside⟩ basis.checked meaning.table claim reason := by
  classical
  let rows := canonicalRows selected basis.checked
  change (worldPlan rows basis.checked exclusions source).2 = some raw at chosen
  let world : Fin (Reconstruct.frame selected).worlds.val :=
    ⟨source.val, by
      simpa only [canonicalRows, Profile.worlds, basis.checked.model,
        Intuit.Presentation.rawModel, Reconstruct.frame] using sourceInside⟩
  have profile := canonical_profile selected ⟨basis.sized, inside⟩ basis.checked world source rfl
  by_cases localRules : Signature.Local (BoundaryCoverage.program (Profile.subject rows) basis.checked)
      (Profile.rowProfile rows basis.checked source)
  · by_cases present : (exclusions.val.getD (profileNumber rows basis.checked source) none).isSome
    · have same : raw = .Excluded source := by
        have hit : some (.Excluded source) = some raw := by
          simpa only [worldPlan, if_pos localRules, if_pos present] using chosen
        exact (Option.some.inj hit).symm
      subst raw
      refine ⟨.excluded world, ⟨source, rfl, rfl⟩, ?_⟩
      have rawPresent : exclusions.val.getD (profileNumber rows basis.checked source) none ≠ none := by
        intro empty
        simp only [empty, Option.isSome_none, Bool.false_eq_true] at present
      have record := (profileNumber_record rows basis meaning source localRules).mp rawPresent
      simp only [Cases.Law, BoundaryAssignment.ValidCase]
      rw [←profile]
      exact ⟨localRules, record⟩
    · have mapped : (targetPlan rows basis.checked source (rowSlots rows source)).2.map
          (.Nonpersistent source) = some raw := by
        simpa only [worldPlan, if_pos localRules, if_neg present] using chosen
      obtain ⟨target, targetChosen, same⟩ := Option.map_eq_some_iff.mp mapped
      subst raw
      obtain ⟨member, targetInside, notIncluded⟩ :=
        targetPlan_some rows basis.checked source (rowSlots rows source) target targetChosen
      let next : Fin (Reconstruct.frame selected).worlds.val :=
        ⟨target.val, by
          simpa only [rows, canonicalRows, Profile.worlds, basis.checked.model,
            Intuit.Presentation.rawModel, Reconstruct.frame] using targetInside⟩
      have targetProfile := canonical_profile selected ⟨basis.sized, inside⟩ basis.checked next target rfl
      have step := (rowSlots_step_iff rows basis.checked world next source target rfl rfl).mp member
      refine ⟨.nonpersistent world next, ⟨source, target, rfl, rfl, rfl⟩, ?_⟩
      simp only [Cases.Law, BoundaryAssignment.ValidCase]
      rw [←profile, ←targetProfile]
      exact ⟨step, notIncluded⟩
  · have same : raw = .InvalidLocal source := by
      have hit : some (.InvalidLocal source) = some raw := by
        simpa only [worldPlan, if_neg localRules] using chosen
      exact (Option.some.inj hit).symm
    subst raw
    refine ⟨.invalidLocal world, ⟨source, rfl, rfl⟩, ?_⟩
    simp only [Cases.Law, BoundaryAssignment.ValidCase]
    rw [←profile]
    exact localRules

theorem worldsPlan_some_meaning (selected : dense.access.DenseAssignment)
    (basis : Exclusions.Basis selected.layout)
    (inside : selected.index.val < selected.layout.cases.val)
    (exclusions : Admission.Exclusions) (meaning : Exclusions.TableMeaning basis exclusions)
    (claim : dense.universal.DenseClaim) (raw : dense.certificate.DenseReason)
    (chosen : (worldsPlan (canonicalRows selected basis.checked) basis.checked exclusions).2 = some raw) :
    ∃ reason, Admission.ReasonRepresents raw reason ∧
      Cases.Law selected ⟨basis.sized, inside⟩ basis.checked meaning.table claim reason := by
  let rows := canonicalRows selected basis.checked
  obtain ⟨position, _, before, hit, _⟩ := search_some
    (worldEntry rows basis.checked exclusions) (Profile.worlds rows).val 0 raw chosen
  let source : Std.Usize := ⟨position, by have := (Profile.worlds rows).hmax; omega⟩
  have sourceInside : source.val < (Profile.worlds rows).val := by
    change position < (Profile.worlds rows).val
    omega
  have selectedAt : (worldPlan rows basis.checked exclusions source).2 = some raw := by
    have atSource : (worldEntry rows basis.checked exclusions source.val).2 = some raw := hit
    rw [worldEntry_at rows basis.checked exclusions source sourceInside] at atSource
    exact atSource
  exact worldPlan_some_meaning selected basis inside exclusions meaning claim source sourceInside raw selectedAt

/-- The producer selects a represented semantic reason rather than checking a supplied reason. -/
theorem casePlan_some_meaning (selected : dense.access.DenseAssignment)
    (basis : Exclusions.Basis selected.layout)
    (inside : selected.index.val < selected.layout.cases.val)
    (exclusions : Admission.Exclusions) (meaning : Exclusions.TableMeaning basis exclusions)
    (claim : dense.universal.DenseClaim) (raw : dense.certificate.DenseReason)
    (chosen : (casePlan selected basis.checked exclusions claim).2 = some raw) :
    ∃ reason, Admission.ReasonRepresents raw reason ∧
      Cases.Law selected ⟨basis.sized, inside⟩ basis.checked meaning.table claim reason := by
  classical
  by_cases conclusion : Reconstruct.values selected basis.checked
      (Evaluation.root (Frontier.Check.subject selected.layout.subject basis.checked))
      (BoundaryCoverage.point selected.layout.subject basis.checked) = (Cases.request claim).value
  · have same : raw = .Conclusion := by
      have hit : some dense.certificate.DenseReason.Conclusion = some raw := by
        simpa only [casePlan, selectPlan, canonicalRows, if_pos conclusion] using chosen
      exact (Option.some.inj hit).symm
    subst raw
    refine ⟨.conclusion, rfl, ?_⟩
    simp only [Cases.Law, BoundaryAssignment.ValidCase]
    rw [←Reconstruct.semantic_values selected ⟨basis.sized, inside⟩ basis.checked]
    exact conclusion
  · apply worldsPlan_some_meaning selected basis inside exclusions meaning claim raw
    simpa only [casePlan, selectPlan, canonicalRows, if_neg conclusion] using chosen

/-- Exhaustion is exactly absence of every semantic case reason for this assignment. -/
theorem casePlan_none_iff_meaning (selected : dense.access.DenseAssignment)
    (basis : Exclusions.Basis selected.layout)
    (inside : selected.index.val < selected.layout.cases.val)
    (exclusions : Admission.Exclusions) (meaning : Exclusions.TableMeaning basis exclusions)
    (claim : dense.universal.DenseClaim) :
    (casePlan selected basis.checked exclusions claim).2 = none ↔
      ∀ reason, ¬Cases.Law selected ⟨basis.sized, inside⟩ basis.checked meaning.table claim reason := by
  classical
  constructor
  · intro absent
    have notConclusion : ¬Reconstruct.values selected basis.checked
        (Evaluation.root (Frontier.Check.subject selected.layout.subject basis.checked))
        (BoundaryCoverage.point selected.layout.subject basis.checked) = (Cases.request claim).value := by
      intro conclusion
      have conflict : some dense.certificate.DenseReason.Conclusion = none := by
        simpa only [casePlan, selectPlan, canonicalRows, if_pos conclusion] using absent
      cases conflict
    let rows := canonicalRows selected basis.checked
    have exhausted : (worldsPlan rows basis.checked exclusions).2 = none := by
      simpa only [casePlan, selectPlan, rows, canonicalRows, if_neg notConclusion] using absent
    intro reason law
    cases reason with
    | conclusion =>
        simp only [Cases.Law, BoundaryAssignment.ValidCase] at law
        rw [←Reconstruct.semantic_values selected ⟨basis.sized, inside⟩ basis.checked] at law
        exact notConclusion law
    | invalidLocal world =>
        let source : Std.Usize := ⟨world.val, by
          have := selected.layout.subject.observation.reachability.frame.worlds.hmax
          have := world.isLt
          omega⟩
        have sourceInside : source.val < (Profile.worlds rows).val := by
          change world.val < selected.layout.subject.query.model.frame.worlds.val
          rw [(Admission.world_carrier selected.layout.subject basis.checked).1]
          exact world.isLt
        have atSource := (worldPlan_none_iff rows basis.checked exclusions source).mp
          (worldsPlan_none_at rows basis.checked exclusions exhausted source sourceInside)
        have profile := canonical_profile selected ⟨basis.sized, inside⟩ basis.checked world source rfl
        simp only [Cases.Law, BoundaryAssignment.ValidCase] at law
        rw [←profile] at law
        exact law atSource.1
    | excluded world =>
        let source : Std.Usize := ⟨world.val, by
          have := selected.layout.subject.observation.reachability.frame.worlds.hmax
          have := world.isLt
          omega⟩
        have sourceInside : source.val < (Profile.worlds rows).val := by
          change world.val < selected.layout.subject.query.model.frame.worlds.val
          rw [(Admission.world_carrier selected.layout.subject basis.checked).1]
          exact world.isLt
        have atSource := (worldPlan_none_iff rows basis.checked exclusions source).mp
          (worldsPlan_none_at rows basis.checked exclusions exhausted source sourceInside)
        have profile := canonical_profile selected ⟨basis.sized, inside⟩ basis.checked world source rfl
        simp only [Cases.Law, BoundaryAssignment.ValidCase] at law
        rw [←profile] at law
        obtain ⟨localRules, present⟩ := law
        have rawPresent := (profileNumber_record rows basis meaning source localRules).mpr present
        exact rawPresent atSource.2.1
    | nonpersistent world next =>
        let source : Std.Usize := ⟨world.val, by
          have := selected.layout.subject.observation.reachability.frame.worlds.hmax
          have := world.isLt
          omega⟩
        let target : Std.Usize := ⟨next.val, by
          have := selected.layout.subject.observation.reachability.frame.worlds.hmax
          have := next.isLt
          omega⟩
        have sourceInside : source.val < (Profile.worlds rows).val := by
          change world.val < selected.layout.subject.query.model.frame.worlds.val
          rw [(Admission.world_carrier selected.layout.subject basis.checked).1]
          exact world.isLt
        have targetInside : target.val < (Profile.worlds rows).val := by
          change next.val < selected.layout.subject.query.model.frame.worlds.val
          rw [(Admission.world_carrier selected.layout.subject basis.checked).1]
          exact next.isLt
        have atSource := (worldPlan_none_iff rows basis.checked exclusions source).mp
          (worldsPlan_none_at rows basis.checked exclusions exhausted source sourceInside)
        have profile := canonical_profile selected ⟨basis.sized, inside⟩ basis.checked world source rfl
        have targetProfile := canonical_profile selected ⟨basis.sized, inside⟩ basis.checked next target rfl
        simp only [Cases.Law, BoundaryAssignment.ValidCase] at law
        rw [←profile, ←targetProfile] at law
        obtain ⟨step, notIncluded⟩ := law
        obtain ⟨position, before, entry⟩ :=
          (rowSlots_step_iff rows basis.checked world next source target rfl rfl).mpr step
        have included := (targetPlan_none_iff rows basis.checked source (rowSlots rows source)).mp
          atSource.2.2 position before target entry targetInside
        exact notIncluded included
  · intro absent
    cases answer : (casePlan selected basis.checked exclusions claim).2 with
    | none => rfl
    | some raw =>
        obtain ⟨reason, _, law⟩ := casePlan_some_meaning selected basis inside exclusions meaning claim raw answer
        exact False.elim (absent reason law)

end Minerva.Verification.Intuit.DenseProduction

/-- info: 'Minerva.Verification.Intuit.DenseProduction.canonical_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.canonical_profile

/-- info: 'Minerva.Verification.Intuit.DenseProduction.rowSlots_step_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.rowSlots_step_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.profileNumber_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.profileNumber_record

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldPlan_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldPlan_none_iff

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldsPlan_none_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldsPlan_none_at

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldPlan_some_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldPlan_some_meaning

/-- info: 'Minerva.Verification.Intuit.DenseProduction.worldsPlan_some_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.worldsPlan_some_meaning

/-- info: 'Minerva.Verification.Intuit.DenseProduction.casePlan_some_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.casePlan_some_meaning

/-- info: 'Minerva.Verification.Intuit.DenseProduction.casePlan_none_iff_meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.DenseProduction.casePlan_none_iff_meaning
