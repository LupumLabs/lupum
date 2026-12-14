import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginExamples
import Minerva.Verification.ReceiptJoinReplay

/-! The source controls vary the selected slot and the unread entries on
either side of it. The native control uses the generated pause and resume. -/

namespace Minerva.Verification.ReceiptJoinReplay.Examples

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Origin.Examples (afterFirst afterSecond firstCommit initial keepEarlier keepFirst readLatest
  secondCommit shortEntry shortSelection)
open Minerva.Verification.NestedLetReplay
open Minerva.Verification.Vave.Sequence

/-- Two lexical reads of one commit trace expose equal ordered fields. The
slots select different dependent records in the very same journal. -/
theorem equal_ordered_reads_at_distinct_slots (invocation : Nat) :
    let a := Origin.borrowed (firstCommit invocation)
    let b := Origin.borrowed (secondCommit invocation)
    let events := [a.1, b.1]
    Origin.Eval keepFirst .empty (initial invocation) ⟨a, none⟩ (afterSecond invocation) events ∧
    Origin.Eval readLatest .empty (initial invocation) ⟨b, none⟩ (afterSecond invocation) events ∧
    a.2.entries.ordered = b.2.entries.ordered ∧ a.1.anchor ≠ b.1.anchor ∧ a ≠ b := by
  have distinct : (firstCommit invocation).anchor ≠ (secondCommit invocation).anchor := by
    intro same
    have slot := congrArg Origin.Anchor.slot same
    change 0 = 1 at slot
    omega
  exact ⟨Origin.Examples.keep_first_run invocation, Origin.Examples.read_latest_run invocation,
    rfl, distinct, fun same => distinct (congrArg (fun value : Origin.Record => value.1.anchor) same)⟩

private def rightSelection : Origin.Selection :=
  ⟨Minerva.Experiments.FutureEvidence.GateSource.Examples.coalescing,
    ⟨by decide⟩, .right, rfl, .short, rfl⟩

private def readAfterUnread (unread : Origin.Selection) : Origin.Code [] .record :=
  .bind (.append unread (.bit true))
    (.letOrigin (.append shortSelection (.bit true)) (.read .here))

private theorem read_after_unread (invocation : Nat) (unread : Origin.Selection) :
    let start := initial invocation
    let middle := start.append (unread.entry true)
    let selected := middle.issued shortEntry
    Origin.Eval (readAfterUnread unread) .empty start ⟨Origin.borrowed selected, none⟩
      (middle.append shortEntry) [start.issued (unread.entry true), selected] := by
  dsimp only [readAfterUnread]
  refine .bind (Origin.Eval.append unread (.bit true) _ _) ?_
  refine .letOrigin (Origin.Eval.append shortSelection (.bit true) _ _) ?_
  exact .read rfl rfl (Origin.Journal.contains_issued _ _)

/-- A fork before the selected slot leaves the two valid records with equal
qualified anchors, entries, ordered fields, and captured-bit snapshots. Their
exact source snapshots differ and the journals cannot join. -/
theorem equal_anchor_and_reads_in_forked_journals (invocation : Nat) :
    let start := initial invocation
    let left := afterFirst invocation
    let right := start.append (rightSelection.entry true)
    let a := Origin.borrowed (left.issued shortEntry)
    let b := Origin.borrowed (right.issued shortEntry)
    let leftFinish := left.append shortEntry
    let rightFinish := right.append shortEntry
    Origin.Eval (readAfterUnread shortSelection) .empty start ⟨a, none⟩ leftFinish
      [start.issued shortEntry, a.1] ∧
    Origin.Eval (readAfterUnread rightSelection) .empty start ⟨b, none⟩ rightFinish
      [start.issued (rightSelection.entry true), b.1] ∧
    a.1.anchor = b.1.anchor ∧ a.1.entry = b.1.entry ∧
    a.2.entries.ordered = b.2.entries.ordered ∧
    a.1.snapshot.map Origin.Entry.capture = b.1.snapshot.map Origin.Entry.capture ∧
    a ≠ b ∧ ¬ ∃ middle, leftFinish.Extends middle ∧ rightFinish.Extends middle := by
  dsimp only
  refine ⟨read_after_unread invocation _, read_after_unread invocation _, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro same
    have snapshot := congrArg (fun record : Origin.Record => record.1.snapshot) same
    have different : shortEntry ≠ rightSelection.entry true := by decide
    exact different (List.cons.inj snapshot).1
  · intro common
    have comparable := ((common_extension_iff _ _).mp common).2
    have impossible : ¬ ([shortEntry, shortEntry] <+: [rightSelection.entry true, shortEntry] ∨
        [rightSelection.entry true, shortEntry] <+: [shortEntry, shortEntry]) := by decide
    exact impossible comparable

private theorem keep_first_with (invocation : Nat) (later : Origin.Selection) :
    let start := initial invocation
    let first := firstCommit invocation
    let middle := afterFirst invocation
    let entry := later.entry true
    Origin.Eval (keepEarlier shortSelection later (.bit true) (.bit true)) .empty start
      ⟨Origin.borrowed first, none⟩ (middle.append entry) [first, middle.issued entry] := by
  dsimp only [keepEarlier]
  refine .letOrigin (Origin.Eval.append shortSelection (.bit true) _ _) ?_
  refine .bind (Origin.Eval.append later (.bit true) _ _) ?_
  exact .read rfl rfl (Origin.Journal.contains_extend (Origin.Journal.contains_issued _ shortEntry)
    (Origin.Journal.extends_append _ _))

/-- A fork after the selected slot can preserve the complete dependent
record while the two supporting journals have no common extension. -/
theorem same_record_in_distinct_suffixes (invocation : Nat) :
    let start := initial invocation
    let middle := afterFirst invocation
    let a := Origin.borrowed (firstCommit invocation)
    let left := afterSecond invocation
    let right := middle.append (rightSelection.entry true)
    Origin.Eval keepFirst .empty start ⟨a, none⟩ left [a.1, secondCommit invocation] ∧
    Origin.Eval (keepEarlier shortSelection rightSelection (.bit true) (.bit true)) .empty start
      ⟨a, none⟩ right [a.1, middle.issued (rightSelection.entry true)] ∧
    ¬ ∃ shared, left.Extends shared ∧ right.Extends shared := by
  dsimp only
  refine ⟨Origin.Examples.keep_first_run _, keep_first_with invocation rightSelection, ?_⟩
  intro common
  have comparable := ((common_extension_iff _ _).mp common).2
  have impossible : ¬ ([shortEntry, shortEntry] <+: [shortEntry, rightSelection.entry true] ∨
      [shortEntry, rightSelection.entry true] <+: [shortEntry, shortEntry]) := by decide
  exact impossible comparable

/-- The generated caller reaches a one-commit prefix refusal. A lexical
read of the producer there agrees with the matched terminal read, including
the selected native field. The pending receipt appears only after the resume. -/
theorem reached_pause_replays_lexical_read (selection : Origin.Selection)
    (short : selection.display = .short) (endpoint : Origin.Endpoint) (capture : Bool) (invocation : Nat) :
    ∃ closed : Closed selection endpoint capture invocation,
      let native := closed.native
      let start := initial invocation
      let entry := selection.entry capture
      let first := start.issued entry
      let middle := start.append entry
      let value := Origin.borrowed first
      let accepted := ((Origin.endpointProgram endpoint capture selection).demand .empty start).attempt true
      let output := Origin.endpointExecution endpoint capture selection start
      let env : Origin.Env [.binding] := .cons ⟨selection.display, some first⟩ .empty
      (accepted.1.journal, accepted.2) = (middle, [first]) ∧
      Origin.Eval (.read .here) env middle ⟨value, none⟩ middle [] ∧
      value = output.result.value ∧
      Journal.receipt native.paused.journal 0#usize = ok (some native.value.witness) ∧
      Residual.record_for_tail native.paused 0#usize = ok (some native.value) ∧
      Execution.record_for_tail native.execution 0#usize = ok (some native.value) ∧
      (∀ field : Usize, field.val = endpoint.ordinal value.1.entry.display →
        get_record native.value field = ok (some (endpoint.select value))) ∧
      ¬ middle.Contains (middle.issued (selection.entry (endpoint.select value))) ∧
      Journal.receipt native.paused.journal 1#usize = ok none ∧
      Journal.receipt native.execution.journal 1#usize = ok (some native.second) := by
  obtain ⟨closed⟩ := closed_exists selection short endpoint capture invocation
  let native := closed.native
  let start := initial invocation
  let entry := selection.entry capture
  let first := start.issued entry
  let middle := start.append entry
  let value := Origin.borrowed first
  let tail := selection.entry (endpoint.select value)
  let output := Origin.endpointExecution endpoint capture selection start
  let cut : Live Unit := ⟨native.paused, native.middle, ()⟩
  let prior : List Contact := [(first, native.first)]
  let suffix : List Contact := [(middle.issued tail, native.second)]
  have valid : middle.Contains first := Origin.Journal.contains_issued _ _
  have compatible : Origin.Compatible ⟨invocation, 0⟩ middle first := ⟨rfl, valid⟩
  have atPause := native.pauseRun.end_at native.start.prepared native.start.attempted [] native.startCut
  have paired : PairedHistory native.start.prepared native.start.attempted middle (.live cut) prior := by
    have retained : Retains first native.first :=
      ⟨native.snapshot, native.snapshotResource, native.snapshotContents⟩
    exact ⟨.append (.empty invocation) entry native.first retained, atPause.1⟩
  have stopped : StoppedAt native.start.prepared ((prior ++ suffix).map Prod.snd) native.execution :=
    native.resumeRun.end_at native.start.prepared native.start.attempted [native.first] atPause.1
  have terminal := closed.matched.record_return_agrees
  change RecordReturnAgrees ⟨0#usize, native.value⟩ output.result.value native.execution (prior ++ suffix) at terminal
  obtain ⟨same, _, receipt, read, observes⟩ := replay_at_paused_cut (a := value)
    compatible compatible paired stopped terminal
  have retainedTail : Retains (middle.issued tail) native.second :=
    (closed.matched.entered_calls native.startCut (middle.issued tail, native.second) (by
      change (middle.issued tail, native.second) ∈ prior ++ suffix
      simp [prior, suffix])).1
  have terminalTail : PairedReceipt native.execution (prior ++ suffix) (middle.issued tail) 1#usize native.second :=
    ⟨rfl, rfl, retainedTail, native.order.2⟩
  have outside : ¬ (middle.issued tail).anchor.slot < middle.entries.length := Nat.lt_irrefl _
  have absent := terminal_receipt_at_paused_cut paired terminalTail
  rw [if_neg outside] at absent
  refine ⟨closed, ?_, Origin.Eval.read rfl rfl valid, same, receipt, read, terminal.2.1, ?_,
    (pending_receipt_absent tail paired).2.1, absent, terminalTail.installed⟩
  · rw [Origin.endpointProgram_demand]
    rfl
  · intro field index
    rw [observes.get field, index, endpoint.select_getElem?]

end Minerva.Verification.ReceiptJoinReplay.Examples

/-- info: 'Minerva.Verification.ReceiptJoinReplay.Examples.equal_ordered_reads_at_distinct_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.Examples.equal_ordered_reads_at_distinct_slots

/-- info: 'Minerva.Verification.ReceiptJoinReplay.Examples.equal_anchor_and_reads_in_forked_journals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.Examples.equal_anchor_and_reads_in_forked_journals

/-- info: 'Minerva.Verification.ReceiptJoinReplay.Examples.same_record_in_distinct_suffixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.Examples.same_record_in_distinct_suffixes

/-- info: 'Minerva.Verification.ReceiptJoinReplay.Examples.reached_pause_replays_lexical_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptJoinReplay.Examples.reached_pause_replays_lexical_read
