/- Reachable retained-report states for generated stability transitions. -/
import Epoch.CollectionInvariant
import Epoch.StabilityMembership
import Epoch.StabilityOrder

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Epoch.StabilityReachability

abbrev Vector := minerva.metis.version_vector.VersionVector
abbrev Stability := minerva.metis.stability.Stability
abbrev UnknownStation := minerva.metis.stability.unknown.UnknownStation
abbrev Abandoned := minerva.metis.stability.abandonment.Abandoned
abbrev AbandonRefusal :=
  minerva.metis.stability.abandonment.AbandonRefusal
abbrev AttestationsAbandoned :=
  StabilityMembership.AttestationsAbandoned

/-- The invariants established by generated construction and preserved by
    every admitted lifecycle transition. -/
def LifecycleValid (stability : Stability) : Prop :=
  StabilityOrder.ReportsOrdered stability ∧
    AttestationsAbandoned stability

/-- A report transition preserves lifecycle validity and leaves the state
    exact on refusal. -/
def ReportResultValid (before : Stability)
    (output : Stability × core.result.Result Unit UnknownStation) : Prop :=
  StabilityOrder.ReportsOrdered output.1 ∧
    (∀ error, output.2 = .Err error → output.1 = before) ∧
    (AttestationsAbandoned before → AttestationsAbandoned output.1)

/-- An abandonment transition preserves lifecycle validity, retains the report
    map, and refuses without mutating any state. -/
def AbandonResultValid (before : Stability)
    (output : Stability × core.result.Result Abandoned AbandonRefusal) : Prop :=
  StabilityOrder.ReportsOrdered output.1 ∧
    output.1.reports = before.reports ∧
    (∀ error, output.2 = .Err error → output.1 = before) ∧
    (AttestationsAbandoned before → AttestationsAbandoned output.1)

private def NarrowResultValid (before : Stability)
    (station : VersionVector.Key)
    (output : core.result.Result Vector AbandonRefusal × Stability) : Prop :=
  output.2.reports = before.reports ∧
    (∀ error, output.1 = .Err error → output.2 = before) ∧
    (AttestationsAbandoned before → AttestationsAbandoned output.2) ∧
    ∀ bound, output.1 = .Ok bound → station ∈ output.2.abandoned.entries

private theorem narrow_result_valid (stability : Stability)
    (station : VersionVector.Key)
    (installing : Option minerva.metis.stability.departure.Departed)
    (output : core.result.Result Vector AbandonRefusal × Stability)
    (run : minerva.metis.stability.Stability.narrow
      stability station installing = ok output) :
    NarrowResultValid stability station output := by
  unfold minerva.metis.stability.Stability.narrow at run
  generalize containsEq :
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket VersionVector.Key)
        core.cmp.OrdU32 core.cmp.OrdU32 stability.reports station =
      contains at run
  cases contains with
  | fail error => simp at run
  | div => simp at run
  | ok present =>
      simp at run
      cases present with
      | false => cases run; simp [NarrowResultValid]
      | true =>
          simp at run
          generalize survivorEq :
              minerva.metis.stability.Stability.has_other_survivor
                stability station = survivor at run
          cases survivor with
          | fail error => simp at run
          | div => simp at run
          | ok survives =>
              simp at run
              cases survives with
              | false => cases run; simp [NarrowResultValid]
              | true =>
                  simp at run
                  cases installing with
                  | none =>
                      simp at run
                      generalize strandedEq :
                          minerva.metis.stability.Stability.stranded_attestation_after
                            stability station = strandedResult at run
                      cases strandedResult with
                      | fail error => simp at run
                      | div => simp at run
                      | ok stranded =>
                          simp at run
                          cases stranded with
                          | some member =>
                              cases run
                              simp [NarrowResultValid]
                          | none =>
                              generalize boundEq :
                                  minerva.metis.stability.Stability.abandonment_bound
                                    stability station = boundResult at run
                              cases boundResult with
                              | fail error => simp at run
                              | div => simp at run
                              | ok bound =>
                                  simp at run
                                  rw [CollectionInvariant.set_insert_u32_eq]
                                    at run
                                  rcases insertedEq :
                                      CollectionInvariant.insertU32 station
                                        stability.abandoned.entries with
                                    ⟨wasNew, abandoned⟩
                                  simp [insertedEq] at run
                                  cases run
                                  refine ⟨rfl, by simp, ?_, by
                                    intro accepted _
                                    simpa [insertedEq] using
                                      CollectionInvariant.mem_insertU32_self
                                        station stability.abandoned.entries⟩
                                  intro coherent entry member
                                  simpa [insertedEq] using
                                    CollectionInvariant.mem_insertU32_of_mem
                                      station entry.1 stability.abandoned.entries
                                      (coherent entry member)
                  | some departed =>
                      simp at run
                      generalize bindsEq :
                          minerva.metis.stability.Stability.attestation_binds_remaining
                            stability station departed = bindsResult at run
                      cases bindsResult with
                      | fail error => simp at run
                      | div => simp at run
                      | ok binds =>
                          simp at run
                          cases binds with
                          | false => cases run; simp [NarrowResultValid]
                          | true =>
                              simp at run
                              generalize strandedEq :
                                  minerva.metis.stability.Stability.stranded_attestation_after
                                    stability station = strandedResult at run
                              cases strandedResult with
                              | fail error => simp at run
                              | div => simp at run
                              | ok stranded =>
                                  simp at run
                                  cases stranded with
                                  | some member =>
                                      cases run
                                      simp [NarrowResultValid]
                                  | none =>
                                      generalize boundEq :
                                          minerva.metis.stability.Stability.abandonment_bound
                                            stability station = boundResult at run
                                      cases boundResult with
                                      | fail error => simp at run
                                      | div => simp at run
                                      | ok bound =>
                                          simp at run
                                          rw [CollectionInvariant.set_insert_u32_eq]
                                            at run
                                          rcases insertedEq :
                                              CollectionInvariant.insertU32
                                                station
                                                stability.abandoned.entries with
                                            ⟨wasNew, abandoned⟩
                                          simp [insertedEq] at run
                                          cases run
                                          refine ⟨rfl, by simp, ?_, by
                                            intro accepted _
                                            simpa [insertedEq] using
                                              CollectionInvariant.mem_insertU32_self
                                                station
                                                stability.abandoned.entries⟩
                                          intro coherent entry member
                                          simpa [insertedEq] using
                                            CollectionInvariant.mem_insertU32_of_mem
                                              station entry.1
                                              stability.abandoned.entries
                                              (coherent entry member)

private def finishAttested (station : VersionVector.Key)
    (departed : minerva.metis.stability.departure.Departed)
    (decision : core.result.Result Vector AbandonRefusal)
    (after : Stability) :
    Result (core.result.Result Abandoned AbandonRefusal × Stability) := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch decision
  match flow with
  | .Continue bound =>
      let copied ←
        minerva.metis.stability.departure.Departed.Insts.CoreCloneClone.clone
          departed
      let (_, attested) ← alloc.collections.btree.map.BTreeMap.insert
        core.core.clone.CloneGlobal core.cmp.OrdU32 after.attested station copied
      let abandoned ←
        minerva.metis.stability.abandonment.Abandoned.new station bound
      ok (.Ok abandoned, { after with attested })
  | .Break residual =>
      let refusal ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Abandoned (core.convert.FromSame AbandonRefusal) residual
      ok (refusal, after)

private def InnerAbandonResultValid (before : Stability)
    (output : core.result.Result Abandoned AbandonRefusal × Stability) : Prop :=
  output.2.reports = before.reports ∧
    (∀ error, output.1 = .Err error → output.2 = before) ∧
    (AttestationsAbandoned before → AttestationsAbandoned output.2)

private theorem finish_attested_result_valid (before after : Stability)
    (station : VersionVector.Key)
    (departed : minerva.metis.stability.departure.Departed)
    (decision : core.result.Result Vector AbandonRefusal)
    (narrowValid : NarrowResultValid before station (decision, after))
    (output : core.result.Result Abandoned AbandonRefusal × Stability)
    (run : finishAttested station departed decision after = ok output) :
    InnerAbandonResultValid before output := by
  cases decision with
  | Err error =>
      have afterExact := narrowValid.2.1 error rfl
      change after = before at afterExact
      subst after
      simp [finishAttested, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        at run
      cases run
      simp [InnerAbandonResultValid]
  | Ok bound =>
      unfold finishAttested at run
      simp [core.result.Result.Insts.CoreOpsTry.branch] at run
      generalize cloneEq :
          minerva.metis.stability.departure.Departed.Insts.CoreCloneClone.clone
            departed = cloneResult at run
      cases cloneResult with
      | fail error => simp at run
      | div => simp at run
      | ok copied =>
          simp at run
          generalize insertEq : alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal core.cmp.OrdU32 after.attested
              station copied = insertResult at run
          cases insertResult with
          | fail error => simp at run
          | div => simp at run
          | ok result =>
              rcases result with ⟨held, attested⟩
              simp [minerva.metis.stability.abandonment.Abandoned.new] at run
              cases run
              refine ⟨narrowValid.1, by simp, ?_⟩
              intro beforeCoherent
              have afterCoherent := narrowValid.2.2.1 beforeCoherent
              have stationAbandoned := narrowValid.2.2.2 bound rfl
              exact CollectionInvariant.insert_preserves core.cmp.OrdU32
                after.attested station copied
                (fun entry => entry.1 ∈ after.abandoned.entries)
                afterCoherent stationAbandoned held attested insertEq

private theorem abandon_attested_inner_result_valid (stability : Stability)
    (departed : minerva.metis.stability.departure.Departed)
    (output : core.result.Result Abandoned AbandonRefusal × Stability)
    (run : minerva.metis.stability.Stability.abandon_attested
      stability departed = ok output) :
    InnerAbandonResultValid stability output := by
  unfold minerva.metis.stability.Stability.abandon_attested at run
  simp [minerva.metis.stability.departure.Departed.impl.station] at run
  generalize containsEq :
      alloc.collections.btree.map.BTreeMap.contains_key
        core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket VersionVector.Key)
        core.cmp.OrdU32 core.cmp.OrdU32 stability.reports departed.station =
      contains at run
  cases contains with
  | fail error => simp at run
  | div => simp at run
  | ok present =>
      simp at run
      cases present with
      | false => cases run; simp [InnerAbandonResultValid]
      | true =>
          simp at run
          generalize attestedEq :
              minerva.metis.stability.Stability.impl.attested
                stability departed.station = attestedResult at run
          cases attestedResult with
          | fail error => simp at run
          | div => simp at run
          | ok held =>
              simp at run
              cases held with
              | none =>
                  generalize narrowEq :
                      minerva.metis.stability.Stability.narrow stability
                        departed.station (some departed) = narrowed at run
                  cases narrowed with
                  | fail error => simp at run
                  | div => simp at run
                  | ok result =>
                      rcases result with ⟨decision, after⟩
                      simp at run
                      have narrowValid := narrow_result_valid stability
                        departed.station (some departed) (decision, after)
                        narrowEq
                      change finishAttested departed.station departed decision
                        after = ok output at run
                      exact finish_attested_result_valid stability after
                        departed.station departed decision narrowValid output run
              | some held =>
                  simp [minerva.metis.stability.departure.Departed.impl.bound]
                    at run
                  split at run
                  · generalize narrowEq :
                        minerva.metis.stability.Stability.narrow stability
                          departed.station (some departed) = narrowed at run
                    cases narrowed with
                    | fail error => simp at run
                    | div => simp at run
                    | ok result =>
                        rcases result with ⟨decision, after⟩
                        simp at run
                        have narrowValid := narrow_result_valid stability
                          departed.station (some departed) (decision, after)
                          narrowEq
                        change finishAttested departed.station departed decision
                          after = ok output at run
                        exact finish_attested_result_valid stability after
                          departed.station departed decision narrowValid output
                          run
                  · have outputEq :
                        (.Err (.Reattested departed.station held departed.bound),
                          stability) = output := by
                        injection run
                    rw [← outputEq]
                    simp [InnerAbandonResultValid]

private def seekReport (key : VersionVector.Key) :
    List (VersionVector.Key × Vector) →
      List (VersionVector.Key × Vector) × Option Vector ×
        List (VersionVector.Key × Vector)
  | [] => ([], none, [])
  | pair@(heldKey, heldValue) :: rest =>
      if key.val < heldKey.val then ([], none, pair :: rest)
      else if key.val = heldKey.val then ([], some heldValue, rest)
      else
        let (before, found, after) := seekReport key rest
        (pair :: before, found, after)

private theorem seek_report_eq (key : VersionVector.Key)
    (entries : List (VersionVector.Key × Vector)) :
    Epoch.CollectionModel.seek core.cmp.OrdU32 key entries =
      ok (seekReport key entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : key.val < heldKey.val
      · have compared : compare key.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr before
        simp [Epoch.CollectionModel.seek, seekReport, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, before, compared]
      · by_cases equal : key.val = heldKey.val
        · simp [Epoch.CollectionModel.seek, seekReport, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, equal]
        · have after : heldKey.val < key.val := by omega
          have compared : compare key.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr after
          simp [Epoch.CollectionModel.seek, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, compared, ih]
          rcases split : seekReport key rest with
            ⟨prior, found, later⟩
          simp [seekReport, before, equal, split]

private def seekBorrowedReport (query : VersionVector.Key) :
    List (VersionVector.Key × Vector) →
      List (VersionVector.Key × Vector) ×
        Option (VersionVector.Key × Vector) ×
        List (VersionVector.Key × Vector)
  | [] => ([], none, [])
  | pair@(heldKey, _) :: rest =>
      if query.val < heldKey.val then ([], none, pair :: rest)
      else if query.val = heldKey.val then ([], some pair, rest)
      else
        let (before, found, after) := seekBorrowedReport query rest
        (pair :: before, found, after)

private theorem seek_borrowed_report_eq (query : VersionVector.Key)
    (entries : List (VersionVector.Key × Vector)) :
    Epoch.CollectionModel.seekBorrowed
        (core.borrow.Borrow.Blanket VersionVector.Key)
        core.cmp.OrdU32 query entries =
      ok (seekBorrowedReport query entries) := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : query.val < heldKey.val
      · have compared : compare query.val heldKey.val = .lt :=
          Nat.compare_eq_lt.mpr before
        simp [Epoch.CollectionModel.seekBorrowed, seekBorrowedReport,
          core.borrow.Borrow.Blanket,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, before, compared]
      · by_cases equal : query.val = heldKey.val
        · simp [Epoch.CollectionModel.seekBorrowed, seekBorrowedReport,
            core.borrow.Borrow.Blanket,
            core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, equal]
        · have after : heldKey.val < query.val := by omega
          have compared : compare query.val heldKey.val = .gt :=
            Nat.compare_eq_gt.mpr after
          simp [Epoch.CollectionModel.seekBorrowed,
            core.borrow.Borrow.Blanket,
            core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, compared, ih]
          rcases split : seekBorrowedReport query rest with
            ⟨prior, found, later⟩
          simp [seekBorrowedReport, before, equal, split]

private theorem insert_report_total
    (reports : alloc.collections.btree.map.BTreeMap
      VersionVector.Key Vector Global)
    (station : VersionVector.Key) (value : Vector) :
    ∃ old output,
      alloc.collections.btree.map.BTreeMap.insert
          core.core.clone.CloneGlobal core.cmp.OrdU32 reports station value =
        ok (old, output) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  rw [seek_report_eq]
  rcases split : seekReport station reports.entries with
    ⟨before, found, after⟩
  exact ⟨found, { entries := before ++ (station, value) :: after },
    by simp⟩

private theorem empty_valid :
    minerva.metis.stability.Stability.empty
      ⦃ stability => LifecycleValid stability ⦄ := by
  simp [minerva.metis.stability.Stability.empty,
    alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.set.BTreeSetTGlobal.new,
    LifecycleValid, StabilityOrder.ReportsOrdered,
    StabilityMembership.AttestationsAbandoned]

private theorem insert_roster_member_valid (stability : Stability)
    (station : VersionVector.Key)
    (valid : LifecycleValid stability) :
    minerva.metis.stability.Stability.insert_roster_member stability station
      ⦃ result => LifecycleValid result ⦄ := by
  unfold minerva.metis.stability.Stability.insert_roster_member
    minerva.metis.version_vector.VersionVector.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
  simp only [bind_tc_ok]
  rcases insert_report_total stability.reports station (⟨⟨[]⟩⟩ : Vector)
    with ⟨old, reports, insertEq⟩
  rw [insertEq]
  simp only [bind_tc_ok]
  constructor
  · exact CollectionInvariant.insert_preserves core.cmp.OrdU32
      stability.reports station (⟨⟨[]⟩⟩ : Vector)
      (fun pair => VersionVector.Ordered pair.2.counters.entries)
      valid.1 (by simp [VersionVector.Ordered]) old reports insertEq
  · exact valid.2

private def FoldResultValid (before : Stability)
    (output : core.result.Result Unit UnknownStation × Stability) : Prop :=
  StabilityOrder.ReportsOrdered output.2 ∧
    (∀ error, output.1 = .Err error → output.2 = before) ∧
    (AttestationsAbandoned before → AttestationsAbandoned output.2)

private theorem fold_valid (stability : Stability)
    (station : VersionVector.Key) (delivered : Vector)
    (reportsOrdered : StabilityOrder.ReportsOrdered stability) :
    minerva.metis.stability.Stability.fold stability station delivered
      ⦃ output => FoldResultValid stability output ⦄ := by
  unfold minerva.metis.stability.Stability.fold
    alloc.collections.btree.map.BTreeMap.get
  generalize splitEq : seekBorrowedReport station stability.reports.entries =
    split
  rw [seek_borrowed_report_eq, splitEq]
  rcases split with ⟨before, found, after⟩
  cases found with
  | none =>
      simp only [bind_tc_ok]
      exact ⟨reportsOrdered, by intro error; simp, fun coherent => coherent⟩
  | some pair =>
      rcases pair with ⟨heldKey, current⟩
      simp only [bind_tc_ok]
      have seekEq : Epoch.CollectionModel.seekBorrowed
          (core.borrow.Borrow.Blanket VersionVector.Key)
          core.cmp.OrdU32 station stability.reports.entries =
        ok (before, some (heldKey, current), after) := by
        rw [seek_borrowed_report_eq, splitEq]
      have preserved := CollectionInvariant.seekBorrowed_preserves
        (core.borrow.Borrow.Blanket VersionVector.Key)
        core.cmp.OrdU32 station
        (fun pair : VersionVector.Key × Vector =>
          VersionVector.Ordered pair.2.counters.entries)
        stability.reports.entries before after
        (some (heldKey, current)) reportsOrdered seekEq
      have currentOrdered := preserved.2.1 (heldKey, current) (by simp)
      step with VersionVectorPreservation.merge_ordered
        current delivered currentOrdered as ⟨vouched, vouchedOrdered⟩
      rcases insert_report_total stability.reports station vouched with
        ⟨old, updatedReports, insertEq⟩
      rw [insertEq]
      simp only [bind_tc_ok]
      have updatedOrdered := CollectionInvariant.insert_preserves
        core.cmp.OrdU32 stability.reports station vouched
        (fun pair => VersionVector.Ordered pair.2.counters.entries)
        reportsOrdered vouchedOrdered old updatedReports insertEq
      rw [CollectionInvariant.set_contains_u32_eq]
      simp only [bind_tc_ok]
      split
      · rw [CollectionInvariant.set_insert_u32_eq]
        rcases insertedEq : CollectionInvariant.insertU32 station
            stability.resurgent.entries with ⟨inserted, resurgent⟩
        simp only [bind_tc_ok]
        exact ⟨updatedOrdered, by intro error; simp,
          fun coherent => coherent⟩
      · exact ⟨updatedOrdered, by intro error; simp,
          fun coherent => coherent⟩

/-- Bare report folding preserves the lifecycle result contract. -/
theorem report_result_valid (stability : Stability)
    (station : VersionVector.Key) (delivered : Vector)
    (reportsOrdered : StabilityOrder.ReportsOrdered stability) :
    minerva.metis.stability.stability_report_extraction_root
        stability station delivered
      ⦃ output => ReportResultValid stability output ⦄ := by
  unfold minerva.metis.stability.stability_report_extraction_root
    minerva.metis.epoch.vouched.Vouched.trust
    minerva.metis.stability.Stability.report
    minerva.metis.epoch.vouched.Vouched.impl.by
    minerva.metis.epoch.vouched.Vouched.impl.claim
  simp only [bind_tc_ok]
  step with fold_valid stability station delivered reportsOrdered as
    ⟨folded, foldedValid⟩
  rcases folded with ⟨result, after⟩
  cases result with
  | Err error =>
      have afterExact : after = stability := by
        simpa using foldedValid.2.1 error rfl
      subst after
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        ReportResultValid, reportsOrdered]
  | Ok _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      rw [CollectionInvariant.set_insert_u32_eq]
      rcases insertedEq : CollectionInvariant.insertU32 station
          after.unwitnessed.entries with ⟨inserted, unwitnessed⟩
      simp only [bind_tc_ok]
      exact ⟨by
        simpa [StabilityOrder.ReportsOrdered] using foldedValid.1,
        by intro error; simp,
        fun coherent => foldedValid.2.2 coherent⟩

/-- Witnessed report folding preserves the lifecycle result contract. -/
theorem report_cut_result_valid (stability : Stability)
    (station : VersionVector.Key) (delivered : minerva.metis.attest.Cut)
    (reportsOrdered : StabilityOrder.ReportsOrdered stability) :
    minerva.metis.stability.stability_report_cut_extraction_root
        stability station delivered
      ⦃ output => ReportResultValid stability output ⦄ := by
  simp only [minerva.metis.stability.stability_report_cut_extraction_root,
    minerva.metis.epoch.vouched.Vouched.trust,
    minerva.metis.stability.Stability.report_cut,
    minerva.metis.epoch.vouched.Vouched.impl.by,
    minerva.metis.epoch.vouched.Vouched.impl.claim,
    minerva.metis.attest.views.Cut.as_vector, bind_tc_ok]
  have valid := fold_valid stability station delivered reportsOrdered
  unfold Aeneas.Std.WP.spec Aeneas.Std.WP.theta
    Aeneas.Std.WP.wp_return at valid ⊢
  cases foldEq : minerva.metis.stability.Stability.fold
      stability station delivered with
  | ok output =>
      rw [foldEq] at valid
      rcases output with ⟨result, after⟩
      simpa [foldEq, ReportResultValid, FoldResultValid] using valid
  | fail error => simp [foldEq] at valid
  | div => simp [foldEq] at valid

/-- Unattested abandonment preserves the lifecycle result contract. -/
theorem abandon_result_valid (stability : Stability)
    (station : VersionVector.Key)
    (reportsOrdered : StabilityOrder.ReportsOrdered stability)
    (output : Stability × core.result.Result Abandoned AbandonRefusal)
    (run : minerva.metis.stability.stability_abandon_extraction_root
      stability station = ok output) :
    AbandonResultValid stability output := by
  unfold minerva.metis.stability.stability_abandon_extraction_root
    minerva.metis.stability.Stability.abandon at run
  generalize narrowEq : minerva.metis.stability.Stability.narrow
      stability station none = narrowed at run
  cases narrowed with
  | fail error => simp at run
  | div => simp at run
  | ok result =>
      rcases result with ⟨decision, after⟩
      have valid := narrow_result_valid stability station none
        (decision, after) narrowEq
      cases decision with
      | Err error =>
          have afterExact := valid.2.1 error rfl
          change after = stability at afterExact
          subst after
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            at run
          cases run
          exact ⟨reportsOrdered, rfl, by simp, fun coherent => coherent⟩
      | Ok bound =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            minerva.metis.stability.abandonment.Abandoned.new] at run
          cases run
          have afterOrdered : StabilityOrder.ReportsOrdered after := by
            unfold StabilityOrder.ReportsOrdered at reportsOrdered ⊢
            rw [valid.1]
            exact reportsOrdered
          exact ⟨afterOrdered, valid.1, by simp, valid.2.2.1⟩

/-- Attested abandonment preserves the lifecycle result contract. -/
theorem abandon_attested_result_valid (stability : Stability)
    (departed : minerva.metis.stability.departure.Departed)
    (reportsOrdered : StabilityOrder.ReportsOrdered stability)
    (output : Stability × core.result.Result Abandoned AbandonRefusal)
    (run : minerva.metis.stability.stability_abandon_attested_extraction_root
      stability departed = ok output) :
    AbandonResultValid stability output := by
  unfold minerva.metis.stability.stability_abandon_attested_extraction_root
    at run
  generalize innerEq :
      minerva.metis.stability.Stability.abandon_attested stability departed =
      inner at run
  cases inner with
  | fail error => simp at run
  | div => simp at run
  | ok result =>
      rcases result with ⟨decision, after⟩
      simp at run
      have outputEq : (after, decision) = output := run
      rw [← outputEq]
      have valid := abandon_attested_inner_result_valid stability departed
        (decision, after) innerEq
      have afterOrdered : StabilityOrder.ReportsOrdered after := by
        unfold StabilityOrder.ReportsOrdered at reportsOrdered ⊢
        rw [valid.1]
        exact reportsOrdered
      exact ⟨afterOrdered, valid.1, valid.2.1, valid.2.2⟩

private theorem new_loop_valid
    (iter : alloc.vec.into_iter.IntoIter VersionVector.Key)
    (stability : Stability)
    (valid : LifecycleValid stability) :
    minerva.metis.stability.stability_new_extraction_root_loop iter stability
      ⦃ result => LifecycleValid result ⦄ := by
  unfold minerva.metis.stability.stability_new_extraction_root_loop
  apply loop.spec_decr_nat
    (measure := fun state : alloc.vec.into_iter.IntoIter VersionVector.Key ×
      Stability => state.1.val.length)
    (inv := fun state => LifecycleValid state.2)
    (post := LifecycleValid)
    (body := fun state =>
      minerva.metis.stability.stability_new_extraction_root_loop.body
        state.1 state.2)
    (x := (iter, stability))
  · rintro ⟨⟨remaining, within⟩, current⟩ currentValid
    cases remaining with
    | nil =>
        simp [
          minerva.metis.stability.stability_new_extraction_root_loop.body,
          alloc.vec.into_iter.IteratorIntoIter.next, currentValid]
    | cons station rest =>
        unfold
          minerva.metis.stability.stability_new_extraction_root_loop.body
          alloc.vec.into_iter.IteratorIntoIter.next
        simp only [bind_tc_ok]
        step with insert_roster_member_valid current station currentValid as
          ⟨next, nextValid⟩
        exact ⟨nextValid, by simp⟩
  · exact valid

/-- The concrete-vector constructor establishes the complete lifecycle
    invariant. -/
theorem new_lifecycleValid (roster : alloc.vec.Vec VersionVector.Key) :
    minerva.metis.stability.stability_new_extraction_root roster
      ⦃ stability => LifecycleValid stability ⦄ := by
  unfold minerva.metis.stability.stability_new_extraction_root
    alloc.vec.IntoIteratorVec.into_iter
  step with empty_valid as ⟨stability, stabilityValid⟩
  exact new_loop_valid roster stability stabilityValid

/-- The concrete-vector constructor establishes ordered retained reports. -/
theorem new_reportsOrdered (roster : alloc.vec.Vec VersionVector.Key) :
    minerva.metis.stability.stability_new_extraction_root roster
      ⦃ stability => StabilityOrder.ReportsOrdered stability ⦄ := by
  step with new_lifecycleValid roster as ⟨stability, valid⟩
  exact valid.1

/-- States produced by extracted construction, reporting, and membership
    narrowing. -/
inductive Reachable : Stability → Prop where
  | new {roster : alloc.vec.Vec VersionVector.Key} {state : Stability}
      (run : minerva.metis.stability.stability_new_extraction_root roster =
        ok state) : Reachable state
  | report {before after : Stability} {station : VersionVector.Key}
      {delivered : Vector} {result : core.result.Result Unit UnknownStation}
      (beforeReachable : Reachable before)
      (run : minerva.metis.stability.stability_report_extraction_root
        before station delivered = ok (after, result)) : Reachable after
  | reportCut {before after : Stability} {station : VersionVector.Key}
      {delivered : minerva.metis.attest.Cut}
      {result : core.result.Result Unit UnknownStation}
      (beforeReachable : Reachable before)
      (run : minerva.metis.stability.stability_report_cut_extraction_root
        before station delivered = ok (after, result)) : Reachable after
  | abandon {before after : Stability} {station : VersionVector.Key}
      {result : core.result.Result Abandoned AbandonRefusal}
      (beforeReachable : Reachable before)
      (run : minerva.metis.stability.stability_abandon_extraction_root
        before station = ok (after, result)) : Reachable after
  | abandonAttested {before after : Stability}
      {departed : minerva.metis.stability.departure.Departed}
      {result : core.result.Result Abandoned AbandonRefusal}
      (beforeReachable : Reachable before)
      (run : minerva.metis.stability.stability_abandon_attested_extraction_root
        before departed = ok (after, result)) : Reachable after

/-- Every state reachable through supported extracted transitions satisfies
    the complete lifecycle invariant. -/
theorem reachable_lifecycleValid {state : Stability}
    (reachable : Reachable state) : LifecycleValid state := by
  induction reachable with
  | @new roster state run =>
      have established := new_lifecycleValid roster
      simpa [run] using established
  | @report before after station delivered result beforeReachable run
      beforeValid =>
      have preserved := report_result_valid before station delivered
        beforeValid.1
      have post : ReportResultValid before (after, result) := by
        simpa [run] using preserved
      exact ⟨post.1, post.2.2 beforeValid.2⟩
  | @abandon before after station result beforeReachable run beforeValid =>
      have preserved := abandon_result_valid before station
        beforeValid.1 (after, result) run
      exact ⟨preserved.1, preserved.2.2.2 beforeValid.2⟩
  | @abandonAttested before after departed result beforeReachable run
      beforeValid =>
      have preserved := abandon_attested_result_valid before
        departed beforeValid.1 (after, result) run
      exact ⟨preserved.1, preserved.2.2.2 beforeValid.2⟩
  | @reportCut before after station delivered result beforeReachable run
      beforeValid =>
      have preserved := report_cut_result_valid before station
        delivered beforeValid.1
      have post : ReportResultValid before (after, result) := by
        simpa [run] using preserved
      exact ⟨post.1, post.2.2 beforeValid.2⟩

/-- Reachable retained reports are ordered. -/
theorem reachable_reportsOrdered {state : Stability}
    (reachable : Reachable state) :
    StabilityOrder.ReportsOrdered state :=
  (reachable_lifecycleValid reachable).1

/-- Reachable attestations belong only to abandoned members. -/
theorem reachable_attestationsAbandoned {state : Stability}
    (reachable : Reachable state) : AttestationsAbandoned state :=
  (reachable_lifecycleValid reachable).2

/-! ## Axiom footprint -/

/-- info: 'Epoch.StabilityReachability.report_result_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms report_result_valid

/-- info: 'Epoch.StabilityReachability.report_cut_result_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms report_cut_result_valid

/-- info: 'Epoch.StabilityReachability.abandon_result_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abandon_result_valid

/-- info: 'Epoch.StabilityReachability.abandon_attested_result_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms abandon_attested_result_valid

/-- info: 'Epoch.StabilityReachability.new_reportsOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms new_reportsOrdered

/-- info: 'Epoch.StabilityReachability.new_lifecycleValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms new_lifecycleValid

/-- info: 'Epoch.StabilityReachability.reachable_lifecycleValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachable_lifecycleValid

/-- info: 'Epoch.StabilityReachability.reachable_reportsOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachable_reportsOrdered

/-- info: 'Epoch.StabilityReachability.reachable_attestationsAbandoned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reachable_attestationsAbandoned

end Epoch.StabilityReachability
