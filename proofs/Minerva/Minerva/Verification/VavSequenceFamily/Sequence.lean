import Minerva.Verification.VavSequenceFamily.Api
import Minerva.Verification.VavSequenceFamily.Construction
import Minerva.Verification.VavSequenceFamily.Receipt

/-! The actual family rows supply the existing frozen-source readout and finite
width decision. Receipt contacts retain their source and occurrence separately. -/

open Aeneas Aeneas.Std Result affectio vav_core
open Minerva.Affect.DependentCode
open Minerva.Verification.Vave.Sequence

namespace Minerva.Verification.VavSequenceFamily

private theorem readout_row (captures : Slice Bool) (tails : List owned.sequence.Tail)
    (readout : Bool) (bits : List Bool) (length : bits.length = tails.length)
    (selected : ∀ (i : Nat) (bound : i < tails.length),
      owned.continuation.TailView.select
        ⟨tails[i].operation, tails[i].template, tails[i].consumer, captures⟩ () readout =
        ok (bits[i]'(by omega))) :
    Readout.row captures tails readout = ok bits := by
  induction tails generalizing bits with
  | nil =>
    have empty : bits = [] := List.eq_nil_of_length_eq_zero length
    simp only [empty, Readout.row]
  | cons tail rest ih =>
    cases bits with
    | nil => simp at length
    | cons bit bits =>
      have head := selected 0 (by simp)
      have next := ih bits (by simpa using length) (fun i bound => by
        simpa only [List.getElem_cons_succ] using
          selected (Nat.succ i) (Nat.succ_lt_succ bound))
      simp only [List.getElem_cons_zero] at head
      simp only [Readout.row, head, next, bind_tc_ok]

theorem Row.readout {source : owned.sequence.Captured} {readout : Bool} {bits : List Bool}
    (row : Row source readout bits) :
    Readout.row (alloc.vec.Vec.deref source.captures) source.program.source.tails.val readout =
      ok bits :=
  readout_row _ _ _ _ row.length row.selected

/-- The profile is indexed by the family's retained source, not by row coincidence. -/
def Family.profile (family : sequence_family.Family) : Readout.Profile family.source :=
  ⟨family.even_row.val, family.odd_row.val⟩

def Family.widths (family : sequence_family.Family) : Descent.Widths :=
  ⟨FiniteNormalizers.card (VavFinite.Code.code family.even),
    FiniteNormalizers.card (VavFinite.Code.code family.odd)⟩

theorem Family.Wf.build {family : sequence_family.Family} (wf : Family.Wf family) :
    Readout.build family.source = ok (Family.profile family) := by
  simp only [Readout.build, wf.even_row.readout, wf.odd_row.readout, bind_tc_ok, Family.profile]

theorem Family.Wf.check {family : sequence_family.Family} (wf : Family.Wf family) :
    Descent.check (Family.profile family) (Family.widths family) = true := by
  apply (Descent.check_iff _ _).mpr
  intro equal
  exact wf.compatible (wf.collapsed_iff.mpr equal)

theorem Family.Wf.checkSource {family : sequence_family.Family} (wf : Family.Wf family) :
    Descent.checkSource family.source (Family.widths family) = ok true := by
  simpa only [wf.check] using
    Descent.checkSource_of_build family.source (Family.widths family) (Family.profile family) wf.build

theorem selected_width (family : sequence_family.Family) (count : Usize) :
    FiniteNormalizers.card (VavFinite.Code.code (selectedCode family count)) =
      (Family.widths family).at (Readout.odd count.val) := by
  by_cases even : count.val % 2 = 0 <;>
    simp [selectedCode, Family.widths, Descent.Widths.at, Readout.odd, even]

/-- Existing checked-record evidence discharges selector totality; it does not
provide the family's rows or its compatibility decision. -/
theorem selectors_total_of_records (source : owned.sequence.Captured)
    (checked : RecordsChecked source) : SelectorsTotal source := by
  intro tail member readout
  obtain ⟨recordChecked, values, agree⟩ := checked tail member
  exact view_selection tail.operation tail.template tail.consumer recordChecked values
    (alloc.vec.Vec.deref source.captures) agree () readout

/-- Actual construction supplies source compatibility; no desired profile or
source-law field is accepted by the native constructor. -/
theorem new_readout (source : owned.sequence.Captured) (checked : RecordsChecked source)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (family : sequence_family.Family)
    (returned : sequence_family.Family.new source even odd limit = ok (.Ok family)) :
    family.source = source ∧ family.even = even ∧ family.odd = odd ∧ Family.Wf family ∧
      Readout.build source =
        ok (⟨family.even_row.val, family.odd_row.val⟩ : Readout.Profile source) ∧
      Descent.checkSource source
        ⟨FiniteNormalizers.card (VavFinite.Code.code even),
          FiniteNormalizers.card (VavFinite.Code.code odd)⟩ = ok true := by
  obtain ⟨same_source, same_even, same_odd, wf, _⟩ :=
    new_success_sound source (selectors_total_of_records source checked)
      even odd even_wf odd_wf limit family returned
  refine ⟨same_source, same_even, same_odd, wf, ?_, ?_⟩
  · rw [← same_source]
    exact wf.build
  · simpa only [same_source, Family.widths, same_even, same_odd] using wf.checkSource

/-- Once the operational entry allowance is sufficient, actual construction
and the independently owned readout/descent checker make the same decision. -/
theorem new_accepted_iff (source : owned.sequence.Captured) (checked : RecordsChecked source)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (funded : source.program.source.tails.val.length * 2 ≤ limit.val) :
    (∃ family, sequence_family.Family.new source even odd limit = ok (.Ok family)) ↔
      Descent.checkSource source
        ⟨FiniteNormalizers.card (VavFinite.Code.code even),
          FiniteNormalizers.card (VavFinite.Code.code odd)⟩ = ok true := by
  constructor
  · rintro ⟨family, returned⟩
    exact (new_readout source checked even odd even_wf odd_wf limit family returned).2.2.2.2.2
  · intro accepted
    obtain ⟨profile, built, compatible⟩ := (Descent.checkSource_accepted _ _).mp accepted
    obtain ⟨family, returned, _⟩ := new_complete source (selectors_total_of_records source checked)
      even odd even_wf odd_wf limit funded (by
        intro even_bits odd_bits even_row odd_row same
        have rebuilt : Readout.build source =
            ok (⟨even_bits, odd_bits⟩ : Readout.Profile source) := by
          simp only [Readout.build, even_row.readout, odd_row.readout, bind_tc_ok]
        have identical := Result.ok.inj (built.symm.trans rebuilt)
        exact (Descent.check_iff _ _).mp compatible (by simpa only [identical] using same))
    exact ⟨family, returned⟩

theorem new_refusal_check (source : owned.sequence.Captured) (checked : RecordsChecked source)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (funded : source.program.source.tails.val.length * 2 ≤ limit.val)
    (refusal : sequence_family.Refusal)
    (returned : sequence_family.Family.new source even odd limit = ok (.Err refusal)) :
    Descent.checkSource source
      ⟨FiniteNormalizers.card (VavFinite.Code.code even),
        FiniteNormalizers.card (VavFinite.Code.code odd)⟩ = ok false := by
  obtain ⟨profile, built⟩ := Readout.build_total source checked
  have actual := Descent.checkSource_of_build source
    ⟨FiniteNormalizers.card (VavFinite.Code.code even),
      FiniteNormalizers.card (VavFinite.Code.code odd)⟩ profile built
  cases decision : Descent.check profile
      ⟨FiniteNormalizers.card (VavFinite.Code.code even),
        FiniteNormalizers.card (VavFinite.Code.code odd)⟩ with
  | false => simpa only [decision] using actual
  | true =>
    obtain ⟨family, accepted⟩ := (new_accepted_iff source checked even odd
      even_wf odd_wf limit funded).mpr (by simpa only [decision] using actual)
    rw [returned] at accepted
    cases accepted

/-- The binding's count is the actual resource-prefix length, independently of
record length, journal length, current store state, and later authority. -/
structure NormalizedContact (family : sequence_family.Family)
    (prepared : vave.continuation.sequence.Prepared) (history : List desc.prepared.Receipt)
    (index : Usize) (bound : sequence_family.BoundNormal desc.prepared.Receipt)
    (state : desc.State) : Prop where
  family_eq : bound.family = family
  source_eq : bound.family.source = prepared.source
  occurrence : history[index.val]? = some bound.witness
  tagged : bound.witness.outcome.tag = .Ok
  snapshot : bound.witness.outcome.resource = some state
  count_eq : bound.count = alloc.vec.Vec.len state.prefix
  width : bound.normal.width.val = (Family.widths family).at (Readout.odd state.prefix.val.length)
  rank : bound.normal.rank.val < (Family.widths family).at (Readout.odd state.prefix.val.length)

def NormalizedContact.index {family : sequence_family.Family}
    {prepared : vave.continuation.sequence.Prepared} {history : List desc.prepared.Receipt}
    {index : Usize} {bound : sequence_family.BoundNormal desc.prepared.Receipt} {state : desc.State}
    (contact : NormalizedContact family prepared history index bound state) :
    Fin ((Family.widths family).at (Readout.odd state.prefix.val.length)) :=
  ⟨bound.normal.rank.val, contact.rank⟩

/-- Actual generated normalization retains the same source, indexed receipt, count
and canonical slot. Its same-count decoder returns the supplied raw value. -/
theorem normalize_contact (family : sequence_family.Family) (wf : Family.Wf family)
    (prepared : vave.continuation.sequence.Prepared) (same_source : family.source = prepared.source)
    (history : List desc.prepared.Receipt) (index : Usize)
    (result : record.Record desc.prepared.Receipt) (state : desc.State)
    (contact : Receipt.Contact prepared history index result state)
    (raw : finite.Value) (bound : sequence_family.BoundNormal desc.prepared.Receipt)
    (returned : sequence_family.Family.normalize family result.witness
      (alloc.vec.Vec.len state.prefix) raw = ok (.Ok bound)) :
    NormalizedContact family prepared history index bound state ∧
      sequence_family.BoundNormal.decode bound = ok (.Ok raw) := by
  obtain ⟨same_family, same_witness, same_count, normalized⟩ :=
    (normalize_success_iff _ _ _ _ _).mp returned
  obtain ⟨value, _, normal_at⟩ := VavFinite.Code.normalize_success _
    (wf.selected (alloc.vec.Vec.len state.prefix)) raw bound.normal normalized
  have cardinal := selected_width family (alloc.vec.Vec.len state.prefix)
  have slot : bound.normal.rank.val < FiniteNormalizers.card
      (VavFinite.Code.code (selectedCode family (alloc.vec.Vec.len state.prefix))) := by
    rw [normal_at.2]
    exact (FiniteNormalizers.encode _ value).isLt
  refine ⟨⟨same_family, ?_, ?_, ?_, ?_, same_count, ?_, ?_⟩,
    normalize_decode _ wf _ _ _ _ returned⟩
  · rw [same_family]
    exact same_source
  · simpa only [same_witness] using contact.occurrence
  · simpa only [same_witness] using contact.tagged
  · simpa only [same_witness] using contact.snapshot
  · exact normal_at.1.trans cardinal
  · exact lt_of_lt_of_eq slot cardinal

theorem NormalizedContact.descend {family : sequence_family.Family}
    {prepared : vave.continuation.sequence.Prepared} {history : List desc.prepared.Receipt}
    {index : Usize} {bound : sequence_family.BoundNormal desc.prepared.Receipt} {state : desc.State}
    (contact : NormalizedContact family prepared history index bound state) (wf : Family.Wf family) :
    (Descent.descend (Family.profile family) (Family.widths family) wf.check
      state.prefix.val.length contact.index).val = bound.normal.rank.val := rfl

/-- The actual source/run/stop remain together. No receipt is created by a pause
and no successful payload is inferred for a terminal refusal or fault. -/
theorem run_family {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : vave.continuation.sequence.Residual}
    {before after : desc.Store} {provider final : I}
    {progress : vave.continuation.sequence.Progress E}
    {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : vave.continuation.sequence.Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) (cut : AtCut prepared entry history residual)
    (checked : RecordsChecked prepared.source) (family : sequence_family.Family)
    (wf : Family.Wf family) (same_source : family.source = prepared.source) :
    let profile : Readout.Profile prepared.source := ⟨family.even_row.val, family.odd_row.val⟩
    Readout.build prepared.source = ok profile ∧
      Descent.check profile (Family.widths family) = true ∧
      Readout.RunReadout prepared profile run ∧
      EndAt prepared entry (history ++ receipts) progress := by
  dsimp only
  have built : Readout.build prepared.source =
      ok (⟨family.even_row.val, family.odd_row.val⟩ : Readout.Profile prepared.source) := by
    rw [← same_source]
    exact wf.build
  have accepted : Descent.check
      (⟨family.even_row.val, family.odd_row.val⟩ : Readout.Profile prepared.source)
      (Family.widths family) = true := by
    rw [← same_source]
    exact wf.check
  exact ⟨built, accepted,
    Readout.run_readout run prepared cut.compiled cut.prepared_eq checked _ built,
    run.end_at prepared entry history cut⟩

theorem end_normalization {E : Type} (prepared : vave.continuation.sequence.Prepared)
    (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (progress : vave.continuation.sequence.Progress E) (ended : EndAt prepared entry history progress)
    (family : sequence_family.Family) (wf : Family.Wf family)
    (same_source : family.source = prepared.source) (index : Usize)
    (result : record.Record desc.prepared.Receipt)
    (actual : (match progress with
      | .Paused _ residual => vave.continuation.sequence.Residual.record_for_tail residual index
      | .Stopped execution => vave.continuation.sequence.Execution.record_for_tail execution index) =
        ok (some result)) :
    ∃ state, Receipt.Contact prepared history index result state ∧
      ∀ raw bound, sequence_family.Family.normalize family result.witness
        (alloc.vec.Vec.len state.prefix) raw = ok (.Ok bound) →
        NormalizedContact family prepared history index bound state ∧
          sequence_family.BoundNormal.decode bound = ok (.Ok raw) := by
  obtain ⟨state, contact⟩ := (Receipt.end_record_iff _ _ _ _ ended _ _).mp actual
  exact ⟨state, contact, fun raw bound returned =>
    normalize_contact family wf prepared same_source history index result state contact raw bound returned⟩

/-- The actual constructor and actual completed/paused getter discharge the
generic witness/count premise together, preserving the existing `EndAt`. -/
theorem constructed_end_normalization {E : Type}
    (prepared : vave.continuation.sequence.Prepared) (checked : RecordsChecked prepared.source)
    (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (progress : vave.continuation.sequence.Progress E) (ended : EndAt prepared entry history progress)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (family : sequence_family.Family)
    (constructed : sequence_family.Family.new prepared.source even odd limit = ok (.Ok family))
    (index : Usize) (result : record.Record desc.prepared.Receipt)
    (actual : (match progress with
      | .Paused _ residual => vave.continuation.sequence.Residual.record_for_tail residual index
      | .Stopped execution => vave.continuation.sequence.Execution.record_for_tail execution index) =
        ok (some result)) :
    family.source = prepared.source ∧ family.even = even ∧ family.odd = odd ∧
      Family.Wf family ∧
      Readout.build prepared.source = ok
        (⟨family.even_row.val, family.odd_row.val⟩ : Readout.Profile prepared.source) ∧
      Descent.checkSource prepared.source (Family.widths family) = ok true ∧
      EndAt prepared entry history progress ∧
      ∃ state, Receipt.Contact prepared history index result state ∧
        ∀ raw bound, sequence_family.Family.normalize family result.witness
          (alloc.vec.Vec.len state.prefix) raw = ok (.Ok bound) →
          NormalizedContact family prepared history index bound state ∧
            sequence_family.BoundNormal.decode bound = ok (.Ok raw) := by
  obtain ⟨same_source, same_even, same_odd, wf, built, _⟩ :=
    new_readout prepared.source checked even odd even_wf odd_wf limit family constructed
  refine ⟨same_source, same_even, same_odd, wf, built, ?_, ended, ?_⟩
  · simpa only [same_source] using wf.checkSource
  · exact end_normalization prepared entry history progress ended family wf same_source index result actual

/-- The constructor-derived family consumes the same actual `Run` and keeps its
readout relation, stopping distinction, and every indexed receipt occurrence. -/
theorem constructed_run_normalization {I E : Type}
    {invoker : vave.continuation.protected.Invoker I E} {limits : desc.prepared.Limits}
    {residual : vave.continuation.sequence.Residual} {before after : desc.Store}
    {provider final : I} {progress : vave.continuation.sequence.Progress E}
    {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : vave.continuation.sequence.Prepared) (checked : RecordsChecked prepared.source)
    (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (cut : AtCut prepared entry history residual)
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (family : sequence_family.Family)
    (constructed : sequence_family.Family.new prepared.source even odd limit = ok (.Ok family)) :
    let profile : Readout.Profile prepared.source := ⟨family.even_row.val, family.odd_row.val⟩
    family.source = prepared.source ∧ family.even = even ∧ family.odd = odd ∧
      Family.Wf family ∧ Readout.build prepared.source = ok profile ∧
      Descent.checkSource prepared.source (Family.widths family) = ok true ∧
      Readout.RunReadout prepared profile run ∧
      EndAt prepared entry (history ++ receipts) progress ∧
      ∀ index result,
        (match progress with
          | .Paused _ remaining => vave.continuation.sequence.Residual.record_for_tail remaining index
          | .Stopped execution => vave.continuation.sequence.Execution.record_for_tail execution index) =
            ok (some result) →
        ∃ state, Receipt.Contact prepared (history ++ receipts) index result state ∧
          ∀ raw bound, sequence_family.Family.normalize family result.witness
            (alloc.vec.Vec.len state.prefix) raw = ok (.Ok bound) →
            NormalizedContact family prepared (history ++ receipts) index bound state ∧
              sequence_family.BoundNormal.decode bound = ok (.Ok raw) := by
  obtain ⟨same_source, same_even, same_odd, wf, built, _⟩ :=
    new_readout prepared.source checked even odd even_wf odd_wf limit family constructed
  obtain ⟨_, _, readout, ended⟩ := run_family run prepared entry history cut checked family wf same_source
  refine ⟨same_source, same_even, same_odd, wf, built, ?_, readout, ended, ?_⟩
  · simpa only [same_source] using wf.checkSource
  · intro index result actual
    exact end_normalization prepared entry (history ++ receipts) progress ended family wf
      same_source index result (by cases progress <;> exact actual)

namespace Native

open vave.continuation.sequence vave.continuation.sequence.family

/-- Value-level contact for the private native stage constructor. Native borrow
and owner identity adequacy remain separate from these generated equations. -/
def StageAt (prepared : Prepared) (history : List desc.prepared.Receipt)
    (index : Usize) (stage : SuccessfulStage) : Prop :=
  stage.source = prepared.source ∧ stage.producer = index ∧
    index.val < prepared.source.program.source.tails.val.length ∧
    history[index.val]? = some stage.receipt ∧ stage.receipt.outcome.tag = .Ok ∧
    stage.receipt.outcome.resource = some stage.snapshot

set_option backward.isDefEq.respectTransparency false in
theorem successful_iff (prepared : Prepared) (journal : Journal)
    (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize) (stage : SuccessfulStage) :
    successful prepared journal index = ok (.Ok stage) ↔ StageAt prepared history index stage := by
  cases stage with
  | mk source producer receipt snapshot =>
    simp only [successful, Prepared.impl.source,
      vav.owned.sequence.Captured.impl.program, vav.owned.sequence.Program.impl.source,
      owned.sequence.Captured.impl.program, owned.sequence.Program.impl.source, bind_tc_ok]
    by_cases within : index.val < prepared.source.program.source.tails.val.length
    · have active : ¬ index >= alloc.vec.Vec.len prepared.source.program.source.tails := by
        simpa using within
      simp only [active, if_false, Receipt.journal_receipt _ _ _ shape, bind_tc_ok]
      cases occurrence : history[index.val]? with
      | none => simp [occurrence, StageAt]
      | some actual =>
        cases tagged : actual.outcome.tag <;> cases resource : actual.outcome.resource <;>
          simp [occurrence, desc.prepared.Receipt.impl.outcome,
            core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
            desc.Tag.Insts.CoreCmpPartialEqTag.eq, desc.Tag.read_discriminant,
            tagged, resource, StageAt, within] <;> aesop
    · have inactive : index >= alloc.vec.Vec.len prepared.source.program.source.tails := by
        simpa using Nat.le_of_not_gt within
      simp [inactive, StageAt, within]

theorem residual_stage_iff (prepared : Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) (residual : Residual)
    (cut : AtCut prepared entry history residual) (index : Usize) (stage : SuccessfulStage) :
    Residual.successful_for_tail residual index = ok (.Ok stage) ↔
      StageAt prepared history index stage := by
  simpa only [Residual.successful_for_tail, cut.prepared_eq] using
    successful_iff prepared residual.journal history _ cut.journal index stage

theorem execution_stage_iff (prepared : Prepared) (history : List desc.prepared.Receipt)
    (execution : Execution) (stopped : StoppedAt prepared history execution)
    (index : Usize) (stage : SuccessfulStage) :
    Execution.successful_for_tail execution index = ok (.Ok stage) ↔
      StageAt prepared history index stage := by
  simpa only [Execution.successful_for_tail, stopped.1] using
    successful_iff prepared execution.journal history _ stopped.2.1 index stage

theorem family_success_iff (stage : SuccessfulStage) (even odd : finite.Code)
    (limit : Usize) (family : ReceiptFamily) :
    SuccessfulStage.family stage even odd limit = ok (.Ok family) ↔
      sequence_family.Family.new stage.source even odd limit = ok (.Ok family.family) ∧
        family.producer = stage.producer ∧ family.receipt = stage.receipt ∧
        family.snapshot = stage.snapshot := by
  cases built : sequence_family.Family.new stage.source even odd limit with
  | fail error => simp [SuccessfulStage.family, built]
  | div => simp [SuccessfulStage.family, built]
  | ok result =>
    cases result <;> cases family <;>
      simp [SuccessfulStage.family, built, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
    all_goals aesop

theorem family_refusal_iff (stage : SuccessfulStage) (even odd : finite.Code)
    (limit : Usize) (refusal : sequence_family.Refusal) :
    SuccessfulStage.family stage even odd limit = ok (.Err refusal) ↔
      sequence_family.Family.new stage.source even odd limit = ok (.Err refusal) := by
  cases built : sequence_family.Family.new stage.source even odd limit with
  | fail error => simp [SuccessfulStage.family, built]
  | div => simp [SuccessfulStage.family, built]
  | ok result => cases result <;>
    simp [SuccessfulStage.family, built, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]

theorem normalize_success_iff (family : ReceiptFamily) (raw : finite.Value)
    (normal : ReceiptNormal) :
    ReceiptFamily.normalize family raw = ok (.Ok normal) ↔
      normal.family = family.family ∧ normal.receipt = family.receipt ∧
        normal.producer = family.producer ∧ normal.count = alloc.vec.Vec.len family.snapshot.prefix ∧
        finite_normalize (selectedCode family.family (alloc.vec.Vec.len family.snapshot.prefix)) raw =
          ok (.Ok normal.normal) := by
  obtain ⟨result, returned⟩ := VavFinite.Code.normalize_total
    (selectedCode family.family (alloc.vec.Vec.len family.snapshot.prefix)) raw
  have returned' : finite.Code.normalize
      (selectedCode family.family (alloc.vec.Vec.len family.snapshot.prefix)) raw = ok result := returned
  cases result <;> cases normal <;>
    simp [ReceiptFamily.normalize, code_eq, returned', returned,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  all_goals aesop

theorem normalize_refusal_iff (family : ReceiptFamily) (raw : finite.Value) (error : finite.Error) :
    ReceiptFamily.normalize family raw = ok (.Err error) ↔
      finite_normalize (selectedCode family.family (alloc.vec.Vec.len family.snapshot.prefix)) raw =
        ok (.Err error) := by
  obtain ⟨result, returned⟩ := VavFinite.Code.normalize_total
    (selectedCode family.family (alloc.vec.Vec.len family.snapshot.prefix)) raw
  have returned' : finite.Code.normalize
      (selectedCode family.family (alloc.vec.Vec.len family.snapshot.prefix)) raw = ok result := returned
  cases result <;> simp [ReceiptFamily.normalize, code_eq, returned', returned,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- The actual getter and constructor discharge the generic receipt, source and
count premises together; the raw finite payload is still supplied. -/
theorem normalize_contact (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (journal : Journal) (history : List desc.prepared.Receipt) (count : Nat)
    (shape : JournalAt journal history count) (index : Usize) (stage : SuccessfulStage)
    (got : successful prepared journal index = ok (.Ok stage))
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (family : ReceiptFamily)
    (built : SuccessfulStage.family stage even odd limit = ok (.Ok family))
    (raw : finite.Value) (normal : ReceiptNormal)
    (normalized : ReceiptFamily.normalize family raw = ok (.Ok normal)) :
    normal.producer = index ∧
      NormalizedContact family.family prepared history index
        ⟨normal.family, normal.receipt, normal.count, normal.normal⟩ stage.snapshot ∧
      ReceiptNormal.decode normal = ok (.Ok raw) := by
  obtain ⟨source_eq, producer_eq, within, occurrence, tagged, snapshot⟩ :=
    (successful_iff _ _ _ _ shape _ _).mp got
  obtain ⟨constructed, producer, receipt, state⟩ := (family_success_iff _ _ _ _ _).mp built
  rw [source_eq] at constructed
  obtain ⟨same_source, _, _, wf, _, _⟩ :=
    new_readout prepared.source checked even odd even_wf odd_wf limit family.family constructed
  obtain ⟨result, _, contact⟩ := Receipt.bound_record_exists prepared checked journal history count shape
    index within stage.receipt occurrence tagged stage.snapshot snapshot
  obtain ⟨same_family, same_receipt, same_producer, same_count, finite_return⟩ :=
    (normalize_success_iff _ _ _).mp normalized
  let bound : sequence_family.BoundNormal desc.prepared.Receipt :=
    ⟨normal.family, normal.receipt, normal.count, normal.normal⟩
  have actual : sequence_family.Family.normalize family.family result.witness
      (alloc.vec.Vec.len stage.snapshot.prefix) raw = ok (.Ok bound) := by
    apply (Minerva.Verification.VavSequenceFamily.normalize_success_iff _ _ _ _ _).mpr
    exact ⟨same_family, same_receipt.trans (receipt.trans (by
      exact Option.some.inj (occurrence.symm.trans contact.occurrence))),
      by simpa only [state] using same_count, by simpa only [state] using finite_return⟩
  obtain ⟨retained, decoded⟩ := Minerva.Verification.VavSequenceFamily.normalize_contact
    family.family wf prepared same_source history index result stage.snapshot contact raw bound actual
  refine ⟨same_producer.trans (producer.trans producer_eq), retained, ?_⟩
  exact decoded

theorem end_normalization {E : Type} (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (entry : desc.Handle) (history : List desc.prepared.Receipt) (progress : Progress E)
    (ended : EndAt prepared entry history progress) (index : Usize) (stage : SuccessfulStage)
    (got : (match progress with
      | .Paused _ residual => Residual.successful_for_tail residual index
      | .Stopped execution => Execution.successful_for_tail execution index) = ok (.Ok stage))
    (even odd : finite.Code) (even_wf : VavFinite.Code.Wf even) (odd_wf : VavFinite.Code.Wf odd)
    (limit : Usize) (family : ReceiptFamily)
    (built : SuccessfulStage.family stage even odd limit = ok (.Ok family))
    (raw : finite.Value) (normal : ReceiptNormal)
    (normalized : ReceiptFamily.normalize family raw = ok (.Ok normal)) :
    EndAt prepared entry history progress ∧ normal.producer = index ∧
      NormalizedContact family.family prepared history index
        ⟨normal.family, normal.receipt, normal.count, normal.normal⟩ stage.snapshot ∧
      ReceiptNormal.decode normal = ok (.Ok raw) := by
  refine ⟨ended, ?_⟩
  cases progress with
  | Paused error residual =>
    apply normalize_contact prepared checked residual.journal history _ ended.1.journal index stage
      (by simpa only [Residual.successful_for_tail, ended.1.prepared_eq] using got)
      even odd even_wf odd_wf limit family built raw normal normalized
  | Stopped execution =>
    apply normalize_contact prepared checked execution.journal history _ ended.2.1 index stage
      (by simpa only [Execution.successful_for_tail, ended.1] using got)
      even odd even_wf odd_wf limit family built raw normal normalized

end Native

end Minerva.Verification.VavSequenceFamily

/-- info: 'Minerva.Verification.VavSequenceFamily.Row.readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Row.readout

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.profile

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.widths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.widths

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.Wf.build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.Wf.build

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.Wf.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.Wf.check

/-- info: 'Minerva.Verification.VavSequenceFamily.Family.Wf.checkSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Family.Wf.checkSource

/-- info: 'Minerva.Verification.VavSequenceFamily.selected_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.selected_width

/-- info: 'Minerva.Verification.VavSequenceFamily.selectors_total_of_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.selectors_total_of_records

/-- info: 'Minerva.Verification.VavSequenceFamily.new_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_readout

/-- info: 'Minerva.Verification.VavSequenceFamily.new_accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_accepted_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.new_refusal_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.new_refusal_check

/-- info: 'Minerva.Verification.VavSequenceFamily.NormalizedContact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.NormalizedContact

/-- info: 'Minerva.Verification.VavSequenceFamily.NormalizedContact.index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.NormalizedContact.index

/-- info: 'Minerva.Verification.VavSequenceFamily.normalize_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.normalize_contact

/-- info: 'Minerva.Verification.VavSequenceFamily.NormalizedContact.descend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.NormalizedContact.descend

/-- info: 'Minerva.Verification.VavSequenceFamily.run_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.run_family

/-- info: 'Minerva.Verification.VavSequenceFamily.end_normalization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.end_normalization

/-- info: 'Minerva.Verification.VavSequenceFamily.constructed_end_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.constructed_end_normalization

/-- info: 'Minerva.Verification.VavSequenceFamily.constructed_run_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.constructed_run_normalization

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.StageAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.StageAt

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.successful_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.successful_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.residual_stage_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.residual_stage_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.execution_stage_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.execution_stage_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.family_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.family_success_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.family_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.family_refusal_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.normalize_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.normalize_success_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.normalize_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.normalize_refusal_iff

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.normalize_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.normalize_contact

/-- info: 'Minerva.Verification.VavSequenceFamily.Native.end_normalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavSequenceFamily.Native.end_normalization
