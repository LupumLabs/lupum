import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceExamples
import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginEndpoint

/-! Source-run controls for retained origins, ordered replay and dependent readouts. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples

open GateSource.Examples (coalescing disjoint)

def shortSelection : Selection :=
  ⟨coalescing, ⟨by decide⟩, .left, rfl, .short, rfl⟩

private def shortRight : Selection :=
  ⟨coalescing, ⟨by decide⟩, .right, rfl, .short, rfl⟩

private def longSelection : Selection :=
  ⟨disjoint, ⟨by decide⟩, .other, rfl, .long, rfl⟩

def initial (invocation : Nat) : Journal := ⟨invocation, []⟩

def shortEntry : Entry := ⟨.left, .short, true⟩

def firstCommit (invocation : Nat) : Commit := (initial invocation).issued shortEntry
def afterFirst (invocation : Nat) : Journal := (initial invocation).append shortEntry
def secondCommit (invocation : Nat) : Commit := (afterFirst invocation).issued shortEntry
def afterSecond (invocation : Nat) : Journal := (afterFirst invocation).append shortEntry

def keepEarlier {context : List Ty} (first later : Selection) (capture : Expr context .bit)
    (laterCapture : Expr (.binding :: context) .bit) : Code context .record :=
  .letOrigin (.append first capture)
    (.bind (.append later laterCapture) (.read (.there .here)))

def keepFirst : Code [] .record := keepEarlier shortSelection shortSelection (.bit true) (.bit true)

def readLatest : Code [] .record :=
  .letOrigin (.append shortSelection (.bit true))
    (.letOrigin (.append shortSelection (.bit true)) (.read .here))

/-- A later append in the actual continuation leaves the earlier binding
available, including its original one-entry snapshot. -/
theorem keep_first_run (invocation : Nat) :
    Eval keepFirst .empty (initial invocation) ⟨borrowed (firstCommit invocation), none⟩
      (afterSecond invocation) [firstCommit invocation, secondCommit invocation] := by
  refine .letOrigin (Eval.append shortSelection (.bit true) _ _) ?_
  refine .bind (Eval.append shortSelection (.bit true) _ _) ?_
  exact .read rfl rfl
    (Journal.contains_extend (Journal.contains_issued (initial invocation) shortEntry)
      (Journal.extends_append (afterFirst invocation) shortEntry))

/-- The fixed lexical read chooses the first receipt in every successful
evaluation of the source, even after its second append. -/
theorem keep_earlier_forces_origin {context : List Ty} {first later : Selection}
    {capture : Expr context .bit} {laterCapture : Expr (.binding :: context) .bit}
    {environment start result finish events}
    (run : Eval (keepEarlier first later capture laterCapture) environment start result finish events) :
    result.value.1 = start.issued (first.entry (capture.eval environment)) := by
  obtain ⟨_, _, _, _, first, rest, _⟩ := Eval.letOrigin_iff.mp run
  cases first
  cases rest with
  | bind second read =>
    cases second
    exact (Option.some.inj (Eval.read_selected read).1).symm

/-- This is the signed readout of the first append's actual branch and
capture. The later append can have a different selection and capture. -/
theorem earlier_append_signed_readout {context : List Ty} {first later : Selection}
    {capture : Expr context .bit} {laterCapture : Expr (.binding :: context) .bit}
    {environment start result finish events}
    (run : Eval (keepEarlier first later capture laterCapture) environment start result finish events) :
    ((first.checked.bindReceipt (capture.eval environment)).app
      (first.checked.displayArrow first.display (capture.eval environment) first.display_member)).image
      Receipt.ordered = {result.value.2.entries.ordered} := by
  have captured := keep_earlier_forces_origin run
  have ordered : result.value.2.entries.ordered =
      first.display.receiptEntries (capture.eval environment) :=
    result.value.2.ordered.trans
      (congrArg (fun commit => commit.entry.display.receiptEntries commit.entry.capture) captured)
  rw [ordered]
  exact first.signed_readout (capture.eval environment)

theorem read_latest_run (invocation : Nat) :
    Eval readLatest .empty (initial invocation) ⟨borrowed (secondCommit invocation), none⟩
      (afterSecond invocation) [firstCommit invocation, secondCommit invocation] := by
  refine .letOrigin (Eval.append shortSelection (.bit true) _ _) ?_
  refine .letOrigin (Eval.append shortSelection (.bit true) _ _) ?_
  exact .read rfl rfl (Journal.contains_issued (afterFirst invocation) shortEntry)

/-- Selecting the newest valid commit gives the same short data and a
different witness. The original expected anchor refuses that selection. -/
theorem latest_is_not_the_captured_return (invocation : Nat) :
    (borrowed (firstCommit invocation)).2.entries.ordered =
      (borrowed (secondCommit invocation)).2.entries.ordered ∧
    (afterSecond invocation).Contains (secondCommit invocation) ∧
    ¬ Compatible (firstCommit invocation).anchor (afterSecond invocation) (secondCommit invocation) := by
  refine ⟨rfl, Journal.contains_issued _ _, ?_⟩
  intro latest
  exact Journal.issued_ne_of_contains
    (Journal.contains_issued (initial invocation) shortEntry) shortEntry latest.1

/-- Identical payloads still occupy ordered slots. Exchanging their full
commit observations cannot be a valid replay. -/
theorem swapped_commits_refused (invocation : Nat) :
    (firstCommit invocation).entry = (secondCommit invocation).entry ∧
    ¬ Trace (initial invocation) [secondCommit invocation, firstCommit invocation]
      (afterSecond invocation) := by
  refine ⟨rfl, ?_⟩
  intro swapped
  have slot := congrArg Anchor.slot swapped.head_anchor
  simp [secondCommit, afterFirst, initial, Journal.issued, Journal.append] at slot

/-- The first event cannot be replayed as the next commit of its own journal. -/
theorem old_commit_cannot_be_replayed (invocation : Nat) (finish : Journal) :
    ¬ Trace (afterFirst invocation) [firstCommit invocation] finish := by
  intro replay
  have slot := congrArg Anchor.slot replay.head_anchor
  simp [firstCommit, afterFirst, initial, Journal.issued, Journal.append] at slot

/-- The receipt view keeps its slot, full entry and immutable snapshot. -/
def contents (commit : Commit) : Nat × Entry × List Entry :=
  (commit.anchor.slot, commit.entry, commit.snapshot)

theorem lawful_runs_have_equal_contents (firstInvocation otherInvocation : Nat) :
    Eval keepFirst .empty (initial firstInvocation)
      ⟨borrowed (firstCommit firstInvocation), none⟩ (afterSecond firstInvocation)
      [firstCommit firstInvocation, secondCommit firstInvocation] ∧
    Eval keepFirst .empty (initial otherInvocation)
      ⟨borrowed (firstCommit otherInvocation), none⟩ (afterSecond otherInvocation)
      [firstCommit otherInvocation, secondCommit otherInvocation] ∧
    [firstCommit firstInvocation, secondCommit firstInvocation].map contents =
      [firstCommit otherInvocation, secondCommit otherInvocation].map contents ∧
    (borrowed (firstCommit firstInvocation)).2.entries.ordered =
      (borrowed (firstCommit otherInvocation)).2.entries.ordered :=
  ⟨keep_first_run _, keep_first_run _, rfl, rfl⟩

/-- A contents-only check cannot recover the first invocation's origin
decision on a lawful substitute from a separate invocation. -/
theorem lawful_foreign_receipt_separates {firstInvocation otherInvocation : Nat}
    (different : firstInvocation ≠ otherInvocation) :
    (afterSecond otherInvocation).Contains (firstCommit otherInvocation) ∧
    ¬ ∃ check : (Nat × Entry × List Entry) → Bool,
      ∀ candidate, check (contents candidate) = true ↔
        Compatible (firstCommit firstInvocation).anchor (afterSecond firstInvocation) candidate := by
  have belongs (invocation : Nat) : (afterSecond invocation).Contains (firstCommit invocation) :=
    (keep_first_run invocation).trace.contains (by simp)
  refine ⟨belongs otherInvocation, no_factorization contents
    (good := firstCommit firstInvocation) (bad := firstCommit otherInvocation) rfl
    ⟨rfl, belongs firstInvocation⟩ ?_⟩
  intro foreign
  exact different (congrArg Anchor.invocation foreign.1).symm

def longEntry : Entry := ⟨.other, .long, true⟩

/-- The ordinary kernel reads its input from its own lexical environment.
The enclosing dependent let then sees the kernel's committed return. -/
def kernelThenRead : Code [] .record :=
  .letOrigin (.bind (.pure (.bit true)) (.append longSelection (.var .here))) (.read .here)

theorem three_entries_from_the_kernel (invocation : Nat) :
    Eval kernelThenRead .empty (initial invocation)
      ⟨borrowed ((initial invocation).issued longEntry), none⟩ ((initial invocation).append longEntry)
      [(initial invocation).issued longEntry] ∧
    (borrowed ((initial invocation).issued longEntry)).2.entries.ordered = [false, true, true] ∧
    ((longSelection.checked.bindReceipt true).app
      (longSelection.checked.displayArrow .long true longSelection.display_member)).image
      Receipt.ordered = {[false, true, true]} := by
  refine ⟨?_, rfl, longSelection.signed_readout true⟩
  refine .letOrigin (.bind (Eval.pure (.bit true) _ _) (Eval.append longSelection (.var .here) _ _)) ?_
  exact .read rfl rfl (Journal.contains_issued (initial invocation) longEntry)

private def extraAppend : Code [] .record :=
  .letOrigin (.append shortSelection (.bit true))
    (.bind (.append shortSelection (.bit true))
      (.bind (.append shortSelection (.bit true)) (.read (.there (.there .here)))))

private def view (execution : Execution .record) : Anchor × List Bool × List Anchor :=
  (execution.result.value.1.anchor, execution.result.value.2.entries.ordered,
    execution.events.map Commit.anchor)

private def endpointView (execution : Execution .record) : Anchor × List Bool × List (Nat × Bool) :=
  (execution.result.value.1.anchor, execution.result.value.2.entries.ordered,
    execution.events.map fun commit => (commit.anchor.slot, commit.entry.capture))

#guard ((endpointProgram .first false shortSelection).run .empty (initial 17)).map endpointView =
  .ok (⟨17, 0⟩, [false, true], [(0, false), (1, false)])

#guard ((endpointProgram .first true shortSelection).run .empty (initial 17)).map endpointView =
  .ok (⟨17, 0⟩, [true, false], [(0, true), (1, true)])

#guard ((endpointProgram .last false shortSelection).run .empty (initial 17)).map endpointView =
  .ok (⟨17, 0⟩, [false, true], [(0, false), (1, true)])

#guard ((endpointProgram .last true shortSelection).run .empty (initial 17)).map endpointView =
  .ok (⟨17, 0⟩, [true, false], [(0, true), (1, false)])

#guard ((endpointProgram .last true longSelection).run .empty (initial 17)).map endpointView =
  .ok (⟨17, 0⟩, [false, true, true], [(0, true), (1, true)])

private def projectLast : Code [.binding] .bit := .project .last .here

private def projectView (execution : Execution .bit) : Bool × Journal × List Commit :=
  (execution.result.value, execution.finish, execution.events)

private def afterOpposite (invocation : Nat) : Journal :=
  (afterFirst invocation).append (shortSelection.entry false)

#guard (projectLast.run (.cons ⟨.short, some (firstCommit 17)⟩ .empty)
  (afterOpposite 17)).map projectView = .ok (false, afterOpposite 17, [])

#guard (projectLast.run (.cons ⟨.short, none⟩ .empty) (afterFirst 17)).map projectView =
  .error ⟨.missingCommit, afterFirst 17, []⟩

#guard (projectLast.run (.cons ⟨.short, some (firstCommit 42)⟩ .empty)
  (afterFirst 17)).map projectView = .error ⟨.foreignCommit, afterFirst 17, []⟩

#guard (projectLast.run (.cons ⟨.long, some (firstCommit 17)⟩ .empty)
  (afterFirst 17)).map projectView = .error ⟨.mismatchedDisplay, afterFirst 17, []⟩

private def pureRead : Code [] .record :=
  .letOrigin (.pure (.display .short)) (.read .here)

private def appendThenRefuse : Code [] .record :=
  .bind (.append shortSelection (.bit true))
    (.letOrigin (.pure (.display .short)) (.read .here))

private def readBinding : Code [.binding] .record := .read .here

private def forwardThenRead : Code [] .record :=
  .letOrigin (.letOrigin (.append shortSelection (.bit true)) (.forward .here)) (.read .here)

private def chooseThenRead : Code [.bit] .record :=
  .letOrigin (.choose (.var .here) (.append shortSelection (.bit true)) (.append shortRight (.bit true)))
    (.read .here)

#guard ((keepFirst.run .empty (initial 17)).map view) =
  .ok (⟨17, 0⟩, [true, false], [⟨17, 0⟩, ⟨17, 1⟩])

#guard ((readLatest.run .empty (initial 17)).map view) =
  .ok (⟨17, 1⟩, [true, false], [⟨17, 0⟩, ⟨17, 1⟩])

#guard ((kernelThenRead.run .empty (initial 17)).map view) =
  .ok (⟨17, 0⟩, [false, true, true], [⟨17, 0⟩])

#guard ((extraAppend.run .empty (initial 17)).map view) =
  .ok (⟨17, 0⟩, [true, false], [⟨17, 0⟩, ⟨17, 1⟩, ⟨17, 2⟩])

#guard ((keepFirst.run .empty (initial 17)).map (fun result => result.result.value.1)) =
  ((extraAppend.run .empty (initial 17)).map (fun result => result.result.value.1))

#guard ((forwardThenRead.run .empty (initial 17)).map view) =
  .ok (⟨17, 0⟩, [true, false], [⟨17, 0⟩])

#guard ((chooseThenRead.run (.cons true .empty) (initial 17)).map
  (fun result => result.result.value.1.entry.early)) = .ok Early.left

#guard ((chooseThenRead.run (.cons false .empty) (initial 42)).map
  (fun result => result.result.value.1.entry.early)) = .ok Early.right

#guard decide
  (Compatible (firstCommit 17).anchor (afterSecond 17) (secondCommit 17)) = false

#guard ((pureRead.run .empty (initial 17)).map view) =
  .error ⟨.missingCommit, initial 17, []⟩

#guard ((appendThenRefuse.run .empty (initial 17)).map view) =
  .error ⟨.missingCommit, afterFirst 17, [firstCommit 17]⟩

#guard ((readBinding.run (.cons ⟨.short, some (firstCommit 42)⟩ .empty) (afterFirst 17)).map view) =
  .error ⟨.foreignCommit, afterFirst 17, []⟩

#guard ((readBinding.run (.cons ⟨.long, some (firstCommit 17)⟩ .empty) (afterFirst 17)).map view) =
  .error ⟨.mismatchedDisplay, afterFirst 17, []⟩

end Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.keep_first_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.keep_first_run

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.keep_earlier_forces_origin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.keep_earlier_forces_origin

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.earlier_append_signed_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.earlier_append_signed_readout

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.read_latest_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.read_latest_run

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.latest_is_not_the_captured_return' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.latest_is_not_the_captured_return

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.swapped_commits_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.swapped_commits_refused

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.old_commit_cannot_be_replayed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.old_commit_cannot_be_replayed

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.lawful_runs_have_equal_contents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.lawful_runs_have_equal_contents

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.lawful_foreign_receipt_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.lawful_foreign_receipt_separates

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.three_entries_from_the_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.three_entries_from_the_kernel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.shortSelection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Examples.shortSelection
