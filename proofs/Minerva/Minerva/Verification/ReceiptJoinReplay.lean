import Minerva.Verification.NestedLetReplay

/-! Two lexical reads that select the same qualified anchor, one invocation
and one slot, can share a source middle when their ordered histories admit a
common extension and that middle covers the anchor. Native replay uses a paired
live history at that very middle; agreement of the terminal views follows from
each observation's correspondence with its source record. Its getters observe
committed receipts independently of authority to resume. -/

namespace Minerva.Verification.ReceiptJoinReplay

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Verification.NestedLetReplay
open Minerva.Verification.Vave.Sequence
open Minerva.Verification.Vave.ReceiptIndexedBind
open Minerva.Verification.VavSequenceFamily

/-- Two cuts have a common append-only extension exactly when the histories
are prefix comparable within a single invocation. -/
theorem common_extension_iff (left right : Origin.Journal) :
    (∃ middle, left.Extends middle ∧ right.Extends middle) ↔
      left.invocation = right.invocation ∧
      (left.entries <+: right.entries ∨ right.entries <+: left.entries) := by
  constructor
  · rintro ⟨middle, fromLeft, fromRight⟩
    refine ⟨fromLeft.1.symm.trans fromRight.1, ?_⟩
    rcases Nat.le_total left.entries.length right.entries.length with shorter | longer
    · exact .inl (List.prefix_of_prefix_length_le fromLeft.2 fromRight.2 shorter)
    · exact .inr (List.prefix_of_prefix_length_le fromRight.2 fromLeft.2 longer)
  · rintro ⟨invocation, first | second⟩
    · exact ⟨right, ⟨invocation.symm, first⟩, Origin.Journal.extends_refl _⟩
    · exact ⟨left, Origin.Journal.extends_refl _, ⟨invocation, second⟩⟩

private theorem commit_eq_of_compatible {middle : Origin.Journal} {expected : Origin.Anchor}
    {a b : Origin.Commit} (left : Origin.Compatible expected middle a)
    (right : Origin.Compatible expected middle b) : a = b := by
  have anchor := left.1.trans right.1.symm
  have lengthA := left.2.2.1
  have lengthB := right.2.2.1
  have snapshot : a.snapshot = b.snapshot := by
    rw [List.prefix_iff_eq_take.mp left.2.2.2.2, List.prefix_iff_eq_take.mp right.2.2.2.2,
      lengthA, lengthB, anchor]
  have entryA := left.2.2.2.1
  have entryB := right.2.2.2.1
  rw [snapshot, anchor, entryB] at entryA
  cases a
  cases b
  cases anchor
  cases snapshot
  cases Option.some.inj entryA
  rfl

private theorem readout_eq {commit : Origin.Commit} (a b : Origin.Readout commit) : a = b := by
  rcases a with ⟨⟨left, _, _⟩, orderedLeft⟩
  rcases b with ⟨⟨right, _, _⟩, orderedRight⟩
  have same : left = right := orderedLeft.trans orderedRight.symm
  subst right
  rfl

/-- The complete dependent record is determined by its covered anchor in
one journal, including the issued snapshot and the ordered entries. -/
theorem record_eq_of_compatible {middle : Origin.Journal} {expected : Origin.Anchor}
    {a b : Origin.Record} (left : Origin.Compatible expected middle a.1)
    (right : Origin.Compatible expected middle b.1) : a = b := by
  rcases a with ⟨a, readA⟩
  rcases b with ⟨b, readB⟩
  have same : a = b := commit_eq_of_compatible left right
  subst b
  rw [readout_eq readA readB]

/-- For locally valid reads, agreeing on the qualified anchor already
identifies the invocation. Prefix comparability is the remaining condition
for validating both reads in one extending source middle. -/
theorem shared_read_iff (expected : Origin.Anchor) {left right : Origin.Journal}
    {a b : Origin.Record} (retainedLeft : left.Contains a.1) (retainedRight : right.Contains b.1) :
    (∃ middle, left.Extends middle ∧ right.Extends middle ∧
      Origin.Compatible expected middle a.1 ∧ Origin.Compatible expected middle b.1) ↔
    a.1.anchor = expected ∧ b.1.anchor = expected ∧
      (left.entries <+: right.entries ∨ right.entries <+: left.entries) := by
  constructor
  · rintro ⟨middle, fromLeft, fromRight, validLeft, validRight⟩
    exact ⟨validLeft.1, validRight.1, ((common_extension_iff left right).mp ⟨middle, fromLeft, fromRight⟩).2⟩
  · rintro ⟨anchorLeft, anchorRight, comparable⟩
    have invocation := retainedLeft.1.symm.trans
      ((congrArg Origin.Anchor.invocation (anchorLeft.trans anchorRight.symm)).trans retainedRight.1)
    obtain ⟨middle, fromLeft, fromRight⟩ := (common_extension_iff left right).mpr ⟨invocation, comparable⟩
    exact ⟨middle, fromLeft, fromRight, ⟨anchorLeft, Origin.Journal.contains_extend retainedLeft fromLeft⟩,
      ⟨anchorRight, Origin.Journal.contains_extend retainedRight fromRight⟩⟩

/-- Both lexical reads replay unchanged in the common extension. The result
includes equality of the dependent records selected by the two environments. -/
theorem reads_at_common_extension {contexts contexts' : List Origin.Ty}
    {ref : Origin.Ref contexts .binding} {ref' : Origin.Ref contexts' .binding}
    {env env' left right a b finish finish' events events'} {middle : Origin.Journal}
    (first : Origin.Eval (.read ref) env left a finish events)
    (second : Origin.Eval (.read ref') env' right b finish' events')
    (leftExtends : left.Extends middle) (rightExtends : right.Extends middle)
    (sameAnchor : a.value.1.anchor = b.value.1.anchor) :
    a.value = b.value ∧ Origin.Eval (.read ref) env middle a middle [] ∧
      Origin.Eval (.read ref') env' middle b middle [] := by
  cases first with
  | read selected display valid =>
    cases second with
    | read selected' display' valid' =>
      have retains := Origin.Journal.contains_extend valid leftExtends
      have retains' := Origin.Journal.contains_extend valid' rightExtends
      exact ⟨record_eq_of_compatible ⟨sameAnchor, retains⟩ ⟨rfl, retains'⟩,
        .read selected display retains, .read selected' display' retains'⟩

/-- Restriction retains a covered commit exactly when it keeps the commit's
slot. This also fixes how far a journal can be shortened for replay. -/
theorem contains_prefix_iff {shorter whole : Origin.Journal} {commit : Origin.Commit}
    (extension : shorter.Extends whole) (valid : whole.Contains commit) :
    shorter.Contains commit ↔ commit.anchor.slot < shorter.entries.length := by
  have length := valid.2.1
  constructor
  · intro retained
    have enough := retained.2.2.2.length_le
    omega
  · intro kept
    refine ⟨valid.1.trans extension.1, length, valid.2.2.1, ?_⟩
    rw [List.prefix_iff_eq_take.mp extension.2, List.prefix_take_iff]
    exact ⟨valid.2.2.2, by omega⟩

/-- A successful lexical read can be replayed with its exact dependent
result at each prefix that retains its slot. -/
theorem read_at_prefix_iff {context : List Origin.Ty} {ref : Origin.Ref context .binding}
    {env whole result finish events} {shorter : Origin.Journal}
    (read : Origin.Eval (.read ref) env whole result finish events)
    (extension : shorter.Extends whole) :
    Origin.Eval (.read ref) env shorter result shorter [] ↔
      result.value.1.anchor.slot < shorter.entries.length := by
  cases read with
  | read selected display valid =>
    constructor
    · intro replay
      cases replay with
      | read _ _ retained => exact (contains_prefix_iff extension valid).mp retained
    · intro kept
      exact .read selected display ((contains_prefix_iff extension valid).mpr kept)

private theorem source_entries {journal : Origin.Journal} {pairs : List Contact}
    (source : SourcePairs journal pairs) : pairs.map (fun pair => pair.1.entry) = journal.entries := by
  induction source with
  | empty => rfl
  | append _ _ _ _ ih => simp [Origin.Journal.append, Origin.Journal.issued, ih]

private theorem source_length {journal : Origin.Journal} {pairs : List Contact}
    (source : SourcePairs journal pairs) : pairs.length = journal.entries.length := by
  simpa only [List.length_map] using congrArg List.length (source_entries source)

/-- A terminal paired receipt is visible in the live journal exactly when
its source ordinal was already committed at that pause. -/
theorem terminal_receipt_at_paused_cut {I : Type} {prepared : Prepared} {owner : desc.Handle}
    {middle : Origin.Journal} {cut : Live I} {prior suffix : List Contact}
    {execution : Execution} {commit : Origin.Commit} {index : Usize} {receipt : desc.prepared.Receipt}
    (paired : PairedHistory prepared owner middle (.live cut) prior)
    (terminal : PairedReceipt execution (prior ++ suffix) commit index receipt) :
    Journal.receipt cut.residual.journal index =
      if commit.anchor.slot < middle.entries.length then ok (some receipt) else ok none := by
  have atCut : AtCut prepared owner (prior.map Prod.snd) cut.residual := paired.native
  have length := source_length paired.source
  rw [Receipt.journal_receipt _ _ _ atCut.journal, List.getElem?_map]
  by_cases kept : commit.anchor.slot < middle.entries.length
  · have within : index.val < prior.length := by simpa only [terminal.ordinal, length] using kept
    have contact := terminal.paired
    rw [List.getElem?_append_left within] at contact
    simp [contact, kept]
  · have beyond : prior.length ≤ index.val := by
      simpa only [terminal.ordinal, length] using Nat.le_of_not_lt kept
    simp [List.getElem?_eq_none beyond, kept]

/-- Both reads use the exact same installed receipt at the shared live cut.
The terminal check supplies the native binding and ordered fields. The paired
prefix and the selected anchor show that this very native record is already
available through the live getter at the same ordinal. -/
theorem replay_at_paused_cut {I : Type} {prepared : Prepared} {owner : desc.Handle}
    {middle : Origin.Journal} {cut : Live I} {prior suffix : List Contact}
    {expected : Origin.Anchor} {a b : Origin.Record}
    {observed : RecordObservation} {execution : Execution}
    (left : Origin.Compatible expected middle a.1) (right : Origin.Compatible expected middle b.1)
    (paired : PairedHistory prepared owner middle (.live cut) prior)
    (stopped : StoppedAt prepared ((prior ++ suffix).map Prod.snd) execution)
    (terminal : RecordReturnAgrees observed b execution (prior ++ suffix)) :
    a = b ∧ prior[observed.index.val]? = some (a.1, observed.value.witness) ∧
    Journal.receipt cut.residual.journal observed.index = ok (some observed.value.witness) ∧
    Residual.record_for_tail cut.residual observed.index = ok (some observed.value) ∧
    Observes observed.value observed.value.witness a.2.entries.ordered := by
  have same := record_eq_of_compatible left right
  subst a
  have atCut : AtCut prepared owner (prior.map Prod.snd) cut.residual := paired.native
  have covered := (contains_prefix_iff (Origin.Journal.extends_refl _) right.2).mp right.2
  have within : observed.index.val < prior.length := by
    rw [terminal.1.ordinal, source_length paired.source]
    exact covered
  have pairedAt := terminal.1.paired
  rw [List.getElem?_append_left within] at pairedAt
  have occurrence : (prior.map Prod.snd)[observed.index.val]? = some observed.value.witness := by
    simp [List.getElem?_map, pairedAt]
  have installed : Journal.receipt cut.residual.journal observed.index = ok (some observed.value.witness) :=
    by simpa only [if_pos covered] using terminal_receipt_at_paused_cut paired terminal.1
  obtain ⟨snapshot, contact⟩ := (Receipt.execution_record_iff _ _ _ stopped _ _).mp terminal.2.1
  have liveContact : Receipt.Contact prepared (prior.map Prod.snd) observed.index observed.value snapshot :=
    { contact with occurrence := occurrence }
  have read := (Receipt.residual_record_iff _ _ _ _ atCut _ _).mpr ⟨snapshot, liveContact⟩
  exact ⟨rfl, pairedAt, installed, read, terminal.2.2⟩

/-- Two terminal views may have different suffixes. At a shared paired pause,
the covered anchor identifies the same dependent source record and the same
native observation in both views. -/
theorem terminal_views_agree_at_paused_cut {I : Type} {prepared : Prepared} {owner : desc.Handle}
    {middle : Origin.Journal} {cut : Live I} {prior suffix suffix' : List Contact}
    {expected : Origin.Anchor} {a b : Origin.Record}
    {observed observed' : RecordObservation} {execution execution' : Execution}
    (left : Origin.Compatible expected middle a.1) (right : Origin.Compatible expected middle b.1)
    (paired : PairedHistory prepared owner middle (.live cut) prior)
    (stopped : StoppedAt prepared ((prior ++ suffix).map Prod.snd) execution)
    (stopped' : StoppedAt prepared ((prior ++ suffix').map Prod.snd) execution')
    (terminal : RecordReturnAgrees observed a execution (prior ++ suffix))
    (terminal' : RecordReturnAgrees observed' b execution' (prior ++ suffix')) :
    a = b ∧ observed = observed' ∧
    Journal.receipt cut.residual.journal observed.index = ok (some observed.value.witness) ∧
    Residual.record_for_tail cut.residual observed.index = ok (some observed.value) := by
  obtain ⟨_, _, receipt, read, _⟩ := replay_at_paused_cut left left paired stopped terminal
  obtain ⟨same, _, _, read', _⟩ := replay_at_paused_cut left right paired stopped' terminal'
  have ordinal := congrArg Origin.Anchor.slot (left.1.trans right.1.symm)
  have index : observed.index = observed'.index :=
    UScalar.eq_of_val_eq (terminal.1.ordinal.trans (ordinal.trans terminal'.1.ordinal.symm))
  rw [← index] at read'
  have value := Option.some.inj (Result.ok.inj (read.symm.trans read'))
  refine ⟨same, ?_, receipt, read⟩
  cases observed
  cases observed'
  cases index
  cases value
  rfl

/-- A pending append has the next anchor, whose slot is still vacant in
both projections of the paired pause. -/
theorem pending_receipt_absent {I : Type} {prepared : Prepared} {owner : desc.Handle}
    {middle : Origin.Journal} {cut : Live I} {prior : List Contact} (entry : Origin.Entry)
    (paired : PairedHistory prepared owner middle (.live cut) prior) :
    cut.residual.next.val = (middle.issued entry).anchor.slot ∧
    ¬ middle.Contains (middle.issued entry) ∧
    Journal.receipt cut.residual.journal cut.residual.next = ok none := by
  have atCut : AtCut prepared owner (prior.map Prod.snd) cut.residual := paired.native
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Origin.Journal.issued, List.length_map, source_length paired.source] using atCut.index
  · intro valid
    have kept := (contains_prefix_iff (Origin.Journal.extends_append middle entry)
      (Origin.Journal.contains_issued middle entry)).mp valid
    exact (Nat.lt_irrefl _) kept
  · rw [Receipt.journal_receipt _ _ _ atCut.journal, atCut.index]
    simp

end Minerva.Verification.ReceiptJoinReplay

/-- info: 'Minerva.Verification.ReceiptJoinReplay.common_extension_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.common_extension_iff

/-- info: 'Minerva.Verification.ReceiptJoinReplay.record_eq_of_compatible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.record_eq_of_compatible

/-- info: 'Minerva.Verification.ReceiptJoinReplay.shared_read_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.shared_read_iff

/-- info: 'Minerva.Verification.ReceiptJoinReplay.reads_at_common_extension' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.reads_at_common_extension

/-- info: 'Minerva.Verification.ReceiptJoinReplay.contains_prefix_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.contains_prefix_iff

/-- info: 'Minerva.Verification.ReceiptJoinReplay.read_at_prefix_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.read_at_prefix_iff

/-- info: 'Minerva.Verification.ReceiptJoinReplay.terminal_receipt_at_paused_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.terminal_receipt_at_paused_cut

/-- info: 'Minerva.Verification.ReceiptJoinReplay.replay_at_paused_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.replay_at_paused_cut

/-- info: 'Minerva.Verification.ReceiptJoinReplay.terminal_views_agree_at_paused_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.terminal_views_agree_at_paused_cut

/-- info: 'Minerva.Verification.ReceiptJoinReplay.pending_receipt_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.pending_receipt_absent
