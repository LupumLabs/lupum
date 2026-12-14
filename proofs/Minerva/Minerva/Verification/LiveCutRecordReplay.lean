import Minerva.Verification.LiveCutRecord
import Minerva.Verification.LiveCutPayload

/-!
# Reading the retained replay receipt through a Vav record

The budgeted Lean fixture pauses on a storage error after one visible append.
With the required reservations, the generated factory commits the same receipt
and pauses on the second append's native prefix limit. The mathematical history
also has a hidden identity step. The Vav descriptor reads a witness's origin,
and its entry receives the bit of the successful stage as a capture.
-/

namespace Minerva.Verification.LiveCutRecordReplay

open Aeneas Aeneas.Std Result affectio vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice
open Minerva.Experiments.FutureEvidence Minerva.Experiments.RunKoszul
open EndingCells EndingCells.LiveHiding EndingCells.LiveHiding.CutWorlds
open EndingCells.LiveHiding.Payload
open CyclicLossExamples (residual total inverse distinct terminal)
open LiveHidingPayloadExamples (before after initial retained project hiddenStep)
open Vav

abbrev ResidualWorld := Worlds residual
abbrev ConcreteWorld := Worlds total

/-- Both tagged witnesses at the empty origin remain distinct after erasure. -/
def witnesses : ResidualWorld ⥤ Type :=
  RestrictedEvidence.product (origins residual) ((Functor.const ResidualWorld).obj Bool)

def originReadout : witnesses ⟶ (Functor.const ResidualWorld).obj (ULift Bool) where
  app _ := ↾fun w => ⟨decide (0 < w.1.val.val.card)⟩
  naturality _ _ _ := rfl

/-- The visible witness owns the singleton. An initial witness has no entry. -/
def descriptor : Observation.Descriptor 2 :=
  .observe (.param 0) (.pure (.branch (.param 0) (.literal 1) (.literal 0)))

def receiptCode : Observation.RecordCode 2 :=
  ⟨descriptor, .branch (.value (.param 1)) (.value (.param 2)) (.value (.param 1))⟩

/-- Both source captures refer to the same committed bit in the new context. -/
def duplicateCapture : Indexed.Substitution 2 1 := fun _ => .param 0

private def sourceWitness : Option Bool → witnesses.obj (project.obj before)
  | none => (⟨retained, by rw [LiveHidingPayloadExamples.project_before]⟩, false)
  | some tag => (⟨initial, Finset.empty_subset _⟩, tag)

noncomputable def profile : Behavior witnesses (project.obj before) :=
  ((Behavior.pure (sourceWitness none)).union (Behavior.pure (sourceWitness (some false)))).union
    (Behavior.pure (sourceWitness (some true)))

private theorem sourceWitness_supported {Y : ResidualWorld} (f : project.obj before ⟶ Y)
    (tag : Option Bool) : witnesses.map f (sourceWitness tag) ∈ profile.app f := by
  classical
  cases tag with
  | none =>
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl (Finset.mem_singleton_self _))))
  | some tag =>
    cases tag
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr (Finset.mem_singleton_self _))))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_singleton_self _))

noncomputable def cutProfile : CoveredProfiles.FibreConstantProfile project witnesses before :=
  CoveredProfiles.restrictProfile project profile

def cutWitness {Y : ConcreteWorld} (f : before ⟶ Y) (tag : Option Bool) :
    (Assignment.support (project ⋙ witnesses)).obj ⟨Y, cutProfile.val.restrict f⟩ :=
  ⟨witnesses.map (project.map f) (sourceWitness tag), by
    change _ ∈ profile.app (project.map (f ≫ 𝟙 Y))
    rw [Category.comp_id]
    exact sourceWitness_supported (project.map f) tag⟩

private theorem safe : Safe total residual 1 := LiveHidingPayloadExamples.completion_control.1

noncomputable def reconstructed : Behavior witnesses (project.obj before) :=
  LiveCutRecord.residualProfile inverse distinct terminal safe cutProfile

private theorem reconstructed_eq : reconstructed = profile :=
  LiveCutRecord.residualProfile_restrictProfile inverse distinct terminal safe profile

private def residualSelection {Y : ResidualWorld} (f : project.obj before ⟶ Y)
    (tag : Option Bool) :
    (Assignment.support witnesses).obj ⟨Y, reconstructed.restrict f⟩ :=
  ⟨witnesses.map f (sourceWitness tag), by
    change _ ∈ reconstructed.app (f ≫ 𝟙 Y)
    rw [reconstructed_eq, Category.comp_id]
    exact sourceWitness_supported f tag⟩

private def recordLabel (tag : Option Bool) : Bool :=
  (originReadout.app _ (sourceWitness tag)).down

abbrev CutRecord (Y : ConcreteWorld) := (totalFunctor (RecordSigma.entries (project ⋙ witnesses))).obj Y
abbrev ResidualRecord (Y : ResidualWorld) := (totalFunctor (RecordSigma.entries witnesses)).obj Y

noncomputable def concreteRecord (code : Observation.RecordCode 2) (bit : Bool)
    {Y : ConcreteWorld} (f : before ⟶ Y) (tag : Option Bool) : CutRecord Y :=
  (code.reindex duplicateCapture).labeled (Functor.whiskerLeft project originReadout)
    (bit, ()) (recordLabel tag) (cutProfile.val.restrict f) (cutWitness f tag)

noncomputable def projectedRecord (bit : Bool) {Y : ResidualWorld}
    (f : project.obj before ⟶ Y) (tag : Option Bool) : ResidualRecord Y :=
  receiptCode.labeled originReadout (duplicateCapture.inputs (bit, ())) (recordLabel tag)
    (reconstructed.restrict f) (residualSelection f tag)

theorem record_projects (bit : Bool) {Y : ConcreteWorld} (f : before ⟶ Y) (tag : Option Bool) :
    concreteRecord receiptCode bit f tag =
      (RecordSigma.worldComparison project witnesses).app Y
        (projectedRecord bit (project.map f) tag) := by
  have same : LiveCutRecord.residualWitness inverse distinct terminal safe cutProfile f (cutWitness f tag) =
      residualSelection (project.map f) tag :=
    Subtype.ext rfl
  have compared := LiveCutRecord.labeled_reindex inverse distinct terminal safe cutProfile f
    receiptCode duplicateCapture originReadout (bit, ()) (recordLabel tag) (cutWitness f tag)
  rw [same] at compared
  exact compared

private theorem same_projectedRecord (bit : Bool) {Y Z : ResidualWorld} (same : Y = Z)
    (f : project.obj before ⟶ Y) (g : project.obj before ⟶ Z) :
    HEq (projectedRecord bit f none) (projectedRecord bit g none) := by
  subst Z
  rw [Subsingleton.elim f g]

theorem residual_records_agree (bit : Bool) :
    HEq (projectedRecord bit (project.map (𝟙 before)) none)
      (projectedRecord bit (project.map hiddenStep) none) :=
  same_projectedRecord bit
    (LiveHidingPayloadExamples.project_before.trans LiveHidingPayloadExamples.project_after.symm) _ _

structure RetainedFields {Y : ResidualWorld} (value : RecordSigma.Observation (witnesses.obj Y)) : Prop where
  origin : value.witness.1.val = retained
  tag : value.witness.2 = false
  label : value.label = true
  length : value.length = 1

theorem projected_record_fields (bit : Bool) {Y : ResidualWorld} (f : project.obj before ⟶ Y) :
    RetainedFields (RecordSigma.observeValue (projectedRecord bit f none)) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem concrete_record_fields (bit : Bool) {Y : ConcreteWorld} (f : before ⟶ Y) :
    RetainedFields (Y := project.obj Y)
      (RecordSigma.observeValue (A := project ⋙ witnesses) (concreteRecord receiptCode bit f none)) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem projected_record_read (bit : Bool) {Y : ResidualWorld} (f : project.obj before ⟶ Y) :
    (RecordSigma.read 0#usize).app Y (projectedRecord bit f none) = ok (some bit) := by
  cases bit <;> rfl

/-- Both zero-length witnesses use the same code, source, captures, label and
empty payload. The full records distinguish the two supported witnesses. -/
theorem same_empty_records_distinct (bit : Bool) :
    let left := concreteRecord receiptCode bit hiddenStep (some false)
    let right := concreteRecord receiptCode bit hiddenStep (some true)
    let l := RecordSigma.observeValue left
    let r := RecordSigma.observeValue right
    l.witness.1.val = initial ∧ r.witness.1.val = initial ∧ l.witness ≠ r.witness ∧
      l.label = false ∧ r.label = false ∧ l.length = 0 ∧ r.length = 0 ∧
      HEq left.2.2 right.2.2 ∧
      (∀ index, (RecordSigma.read index).app after left = ok none ∧
        (RecordSigma.read index).app after right = ok none) ∧ left ≠ right := by
  dsimp only
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro same
    exact Bool.noConfusion (congrArg Prod.snd same)
  · apply heq_of_eq
    funext index
    exact Fin.elim0 index
  · intro index
    exact ⟨RecordSigma.read_empty _ _ rfl, RecordSigma.read_empty _ _ rfl⟩
  · intro same
    exact Bool.noConfusion (congrArg (fun r : CutRecord after => r.1.2.val.2) same)

def changedCode : Observation.RecordCode 2 :=
  ⟨descriptor, .branch receiptCode.body (.value (.lit false)) (.value (.lit true))⟩

/-- The generated records have the same descriptor, captures, label and
witness. Changing the single entry is visible to the actual Vav read. -/
theorem changed_entry_records_distinct (bit : Bool) :
    let left := concreteRecord receiptCode bit hiddenStep none
    let right := concreteRecord changedCode bit hiddenStep none
    let l := RecordSigma.observeValue left
    let r := RecordSigma.observeValue right
    l.witness = r.witness ∧ l.label = r.label ∧ l.length = 1 ∧ r.length = 1 ∧
      (RecordSigma.read 0#usize).app after left = ok (some bit) ∧
      (RecordSigma.read 0#usize).app after right = ok (some (!bit)) ∧ left ≠ right := by
  dsimp only
  have original : (RecordSigma.read 0#usize).app after (concreteRecord receiptCode bit hiddenStep none) =
      ok (some bit) := by cases bit <;> rfl
  have changed : (RecordSigma.read 0#usize).app after (concreteRecord changedCode bit hiddenStep none) =
      ok (some (!bit)) := by cases bit <;> rfl
  refine ⟨rfl, rfl, rfl, rfl, original, changed, ?_⟩
  intro same
  rw [same, changed] at original
  have equal := Option.some.inj (Result.ok.inj original)
  cases bit <;> cases equal

/-- The actual completion flag cannot be recovered even from the full
residual record and its cut. -/
theorem completion_observer_rejected (bit : Bool) :
    ¬ ∃ observe : (Σ Y : ResidualWorld, ResidualRecord Y) → Bool,
      LiveHidingPayloadExamples.originalComplete before =
        observe ⟨project.obj before, projectedRecord bit (project.map (𝟙 before)) none⟩ ∧
      LiveHidingPayloadExamples.originalComplete after =
        observe ⟨project.obj after, projectedRecord bit (project.map hiddenStep) none⟩ := by
  rintro ⟨observe, left, right⟩
  have same : (⟨project.obj before, projectedRecord bit (project.map (𝟙 before)) none⟩ :
      Σ Y : ResidualWorld, ResidualRecord Y) =
        ⟨project.obj after, projectedRecord bit (project.map hiddenStep) none⟩ :=
    Sigma.ext (LiveHidingPayloadExamples.project_before.trans LiveHidingPayloadExamples.project_after.symm)
      (residual_records_agree bit)
  have ⟨_, incomplete, complete, _⟩ := LiveHidingPayloadExamples.completion_control
  exact Bool.noConfusion (incomplete.symm.trans
    (left.trans ((congrArg observe same).trans (right.symm.trans complete))))

open vave.continuation.sequence vave.continuation.sequence.family
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.VavSequenceFamily

private abbrev parityInvoker := Readout.Examples.budgeted Readout.Examples.checkedInvoker ()

/-- The binary finite-code entry associated with a snapshot bit. -/
def bitIndex (bit : Bool) : finite.Value :=
  .Index (if bit then 1#usize else 0#usize)

/-- The budgeted fixture and the generated factory share the initial and paused
residuals, commit stores, and receipt. The paused journal, successful stage, and
decoded entry refer to that receipt. The factory evidence uses the native limits
and takes the reservation implementation and its first-call behavior as inputs. -/
structure ReceiptReplay (limits : desc.prepared.Limits) where
  start : Residual
  paused : Residual
  beforeCommit : desc.Store
  afterCommit : desc.Store
  receipt : desc.prepared.Receipt
  stage : SuccessfulStage
  family : ReceiptFamily
  normal : ReceiptNormal
  bit : Bool
  startSource : start.prepared.source = LiveCutPayload.paritySource
  pausedSource : paused.prepared.source = LiveCutPayload.paritySource
  admitted : owned.sequence.Program.admit LiveCutPayload.paritySource.program.source 2#usize =
    ok (.Ok LiveCutPayload.paritySource.program)
  captured : owned.sequence.Program.capture LiveCutPayload.paritySource.program
    LiveCutPayload.paritySource.captures = ok (.Ok LiveCutPayload.paritySource)
  initialCut : AtCut start.prepared start.attempted [] start
  pausedCut : AtCut start.prepared start.attempted [receipt] paused
  commitCall : ∃ native : desc.prepared.Prepared, native.store = beforeCommit ∧
    Desc.Prepared.Ready native ⟨start.attempted, receipt.retired_state⟩ (Desc.Source.request .Append false) ∧
    desc.prepared.Prepared.commit native = ok (receipt, { native with store := afterCommit })
  pauseRun : Minerva.Verification.Vave.Sequence.Run parityInvoker limits start beforeCommit 1
    (.Paused (.Storage ()) paused) afterCommit 0 [receipt] 2
  pauseCall : Residual.resume_with parityInvoker start beforeCommit limits 1 =
    ok (.Paused (.Storage ()) paused, afterCommit, 0)
  factoryReplay : ∀ {R E : Type} (reserve : desc.prepared.Reservation R E) (initial final : R),
    Desc.Prepared.ReservationContents reserve →
    LiveCutPayload.FirstReservations reserve initial final →
    LiveCutPayload.FactoryReplay reserve initial final start paused beforeCommit afterCommit receipt
  journalRead : Journal.receipt paused.journal 0#usize = ok (some receipt)
  successful : Residual.successful_for_tail paused 0#usize = ok (.Ok stage)
  stageAt : VavSequenceFamily.Native.StageAt start.prepared [receipt] 0#usize stage
  stageReceipt : stage.receipt = receipt
  stageResource : receipt.outcome.resource = some stage.snapshot
  snapshotPrefix : stage.snapshot.prefix.val = [bit]
  bitValue : bit = false
  familyCall : SuccessfulStage.family stage ⟨.Fin 1#usize⟩ ⟨.Fin 2#usize⟩ 2#usize = ok (.Ok family)
  familyReceipt : family.receipt = receipt
  familySnapshot : family.snapshot = stage.snapshot
  normalizeCall : ReceiptFamily.normalize family (bitIndex bit) = ok (.Ok normal)
  normalReceipt : normal.receipt = receipt
  normalCount : normal.count.val = 1
  decoded : ReceiptNormal.decode normal = ok (.Ok (bitIndex bit))

/-- Both generated records report their provenance and read the first entry
of the successful stage's native snapshot. -/
structure RecordAt (stage : SuccessfulStage) (bit : Bool) {Y : ConcreteWorld} (f : before ⟶ Y) : Prop where
  projects : concreteRecord receiptCode bit f none =
    (RecordSigma.worldComparison project witnesses).app Y (projectedRecord bit (project.map f) none)
  concreteFields : RetainedFields (Y := project.obj Y)
    (RecordSigma.observeValue (A := project ⋙ witnesses) (concreteRecord receiptCode bit f none))
  projectedFields : RetainedFields (RecordSigma.observeValue (projectedRecord bit (project.map f) none))
  concreteRead : (RecordSigma.read 0#usize).app Y (concreteRecord receiptCode bit f none) =
    ok stage.snapshot.prefix.val[0]?
  projectedRead : (RecordSigma.read 0#usize).app (project.obj Y)
    (projectedRecord bit (project.map f) none) = ok stage.snapshot.prefix.val[0]?

private theorem recordAt {stage : SuccessfulStage} {bit : Bool}
    (contents : stage.snapshot.prefix.val = [bit]) {Y : ConcreteWorld} (f : before ⟶ Y) :
    RecordAt stage bit f := by
  have visible := projected_record_read bit (project.map f)
  have snapshot : stage.snapshot.prefix.val[0]? = some bit := by simp only [contents, List.getElem?_cons_zero]
  refine ⟨record_projects bit f none, concrete_record_fields bit f, projected_record_fields bit (project.map f),
    ?_, ?_⟩
  · rw [snapshot]
    have same : LiveCutRecord.residualWitness inverse distinct terminal safe cutProfile f (cutWitness f none) =
        residualSelection (project.map f) none := Subtype.ext rfl
    have reads := LiveCutRecord.read_reindex inverse distinct terminal safe cutProfile f
      receiptCode duplicateCapture originReadout (bit, ()) (recordLabel none) (cutWitness f none) 0#usize
    rw [same] at reads
    exact reads.trans visible
  · rw [snapshot]
    exact visible

/-- The admitted parity replay supplies the capture at both concrete lifts
and at their one retained residual cut. Reading an altered entry disagrees
with the same native receipt. -/
theorem retained_receipt_record (limits : desc.prepared.Limits) :
    ∃ replay : ReceiptReplay limits,
      RecordAt replay.stage replay.bit (𝟙 before) ∧
      RecordAt replay.stage replay.bit hiddenStep ∧
      HEq (projectedRecord replay.bit (project.map (𝟙 before)) none)
        (projectedRecord replay.bit (project.map hiddenStep) none) ∧
      (RecordSigma.read 0#usize).app after (concreteRecord changedCode replay.bit hiddenStep none) ≠
        ok replay.stage.snapshot.prefix.val[0]? := by
  obtain ⟨start, paused, beforeCommit, afterCommit, receipt, stage, family, normal,
    startSource, pausedSource, admitted, captured, _, _, initialCut, pausedCut, commit, run, resume,
    journal, successful, stageAt, _, stageReceipt, resource, contents, _, familyCall, normalized,
    normalReceipt, count, _, _, decoded, _, factoryReplay⟩ := LiveCutPayload.retained_singleton_replay limits
  let bit := stage.snapshot.prefix.val.headD false
  have bit_eq : bit = false := by
    change stage.snapshot.prefix.val.headD false = false
    simp only [contents, List.headD_cons]
  have singleton : stage.snapshot.prefix.val = [bit] := by rw [contents, bit_eq]
  have familyFacts := (VavSequenceFamily.Native.family_success_iff stage _ _ _ family).mp familyCall
  let replay : ReceiptReplay limits := {
    start := start
    paused := paused
    beforeCommit := beforeCommit
    afterCommit := afterCommit
    receipt := receipt
    stage := stage
    family := family
    normal := normal
    bit := bit
    startSource := startSource
    pausedSource := pausedSource
    admitted := admitted
    captured := captured
    initialCut := initialCut
    pausedCut := pausedCut
    commitCall := commit
    pauseRun := run
    pauseCall := resume
    factoryReplay := factoryReplay
    journalRead := journal
    successful := successful
    stageAt := stageAt
    stageReceipt := stageReceipt
    stageResource := resource
    snapshotPrefix := singleton
    bitValue := bit_eq
    familyCall := familyCall
    familyReceipt := familyFacts.2.2.1.trans stageReceipt
    familySnapshot := familyFacts.2.2.2
    normalizeCall := normalized
    normalReceipt := normalReceipt
    normalCount := count.trans LiveHidingPayloadExamples.retained_count
    decoded := by rw [bit_eq]; exact decoded
  }
  refine ⟨replay, recordAt singleton _, recordAt singleton _, residual_records_agree bit, ?_⟩
  change (RecordSigma.read 0#usize).app after (concreteRecord changedCode bit hiddenStep none) ≠
    ok stage.snapshot.prefix.val[0]?
  obtain ⟨_, _, _, _, _, changed, _⟩ := changed_entry_records_distinct bit
  rw [singleton, changed]
  intro same
  have equal := Option.some.inj (Result.ok.inj same)
  rw [bit_eq] at equal
  cases equal

end Minerva.Verification.LiveCutRecordReplay

/-- info: 'Minerva.Verification.LiveCutRecordReplay.record_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.record_projects

/-- info: 'Minerva.Verification.LiveCutRecordReplay.residual_records_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.residual_records_agree

/-- info: 'Minerva.Verification.LiveCutRecordReplay.projected_record_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.projected_record_fields

/-- info: 'Minerva.Verification.LiveCutRecordReplay.concrete_record_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.concrete_record_fields

/-- info: 'Minerva.Verification.LiveCutRecordReplay.same_empty_records_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.same_empty_records_distinct

/-- info: 'Minerva.Verification.LiveCutRecordReplay.changed_entry_records_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.changed_entry_records_distinct

/-- info: 'Minerva.Verification.LiveCutRecordReplay.completion_observer_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.completion_observer_rejected

/-- info: 'Minerva.Verification.LiveCutRecordReplay.retained_receipt_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.LiveCutRecordReplay.retained_receipt_record
