import Minerva.Verification.PetriAffinePassage.Basic
import Minerva.Verification.PetriAffinePassage.Fixtures

/-! Concrete generated returns determine the exact accepted-passage words.
The retained middle owner includes its candidate scratch. -/

namespace Minerva.Verification.PetriAffinePassage.Examples

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open Petri.AffineSupport
open Minerva.Verification.PetriAffinePassage.Fixtures

abbrev entry : ProtocolState := Minerva.Verification.PetriAffinePassage.initial

def cancelledCall : Call := callOf admittedA quarterRequest false true
def refusedCall : Call := callOf admittedA wholeRequest true true
def zeroCall : Call := callOf admittedZero threeQuarterRequest true true
def selectedCall (nextCommit : Bool) : Call := callOf admittedA halfRequest true nextCommit

def cancelledWord : List ProtocolLabel := [.upstream (.Err .cancelled, admittedA.owner)]
def cancelledState : ProtocolState := .upstream (.returned (.Err .cancelled, admittedA.owner))
def cancelledRecord : hybrid.contact.Record := ⟨quarterRequest.val, false, true, .Cancelled⟩

def refusedWord : List ProtocolLabel :=
  [.upstream (.Err (.refused (.Delay .OutsideDomain)), admittedA.owner)]
def refusedState : ProtocolState :=
  .upstream (.returned (.Err (.refused (.Delay .OutsideDomain)), admittedA.owner))
def refusedRecord : hybrid.contact.Record :=
  ⟨wholeRequest.val, true, true, .Refused (.Delay .OutsideDomain)⟩

abbrev zeroOwner : Owner := owner contact scratchZero 0#u64
def zeroWord : List ProtocolLabel :=
  [.upstream (.Ok quarter, zeroOwner), .handoff,
    .downstream (.selection ⟨contact, 0#u64, .Err .Zero⟩)]
def zeroState : ProtocolState :=
  .downstream (.returned (.Ok quarter, zeroOwner)) (quarter, zeroOwner)
    (.returned (quarter, zeroOwner) zeroOwner (.SelectionRefused quarter contact .Zero))
def zeroRecord : hybrid.contact.Record :=
  ⟨threeQuarterRequest.val, true, true, .SelectionRefused quarter contact .Zero⟩

def selectedFirstWord : List ProtocolLabel := [.upstream (.Ok quarter, middleA.owner)]
def selectedFirstState : ProtocolState := .upstream (.returned (.Ok quarter, middleA.owner))
def selectedAcceptedWord : List ProtocolLabel :=
  [.upstream (.Ok quarter, middleA.owner), .handoff]
def selectedAcceptedState : ProtocolState :=
  .downstream (.returned (.Ok quarter, middleA.owner)) (quarter, middleA.owner)
    (.selecting (quarter, middleA.owner))
def selectedAwaitingWord : List ProtocolLabel :=
  [.upstream (.Ok quarter, middleA.owner), .handoff,
    .downstream (.selection ⟨middle, 1#u64, .Ok quarterDuration⟩)]
def selectedAwaitingState : ProtocolState :=
  .downstream (.returned (.Ok quarter, middleA.owner)) (quarter, middleA.owner)
    (.awaiting (quarter, middleA.owner) middle 1#u64 quarterDuration)

def selectedCancelledWord : List ProtocolLabel :=
  [.upstream (.Ok quarter, middleA.owner), .handoff,
    .downstream (.selection ⟨middle, 1#u64, .Ok quarterDuration⟩),
    .downstream (.attempt (.Err .cancelled, middleA.owner))]
def selectedCancelledState : ProtocolState :=
  .downstream (.returned (.Ok quarter, middleA.owner)) (quarter, middleA.owner)
    (.returned (quarter, middleA.owner) middleA.owner
      (.Selected quarter middle 1#u64 quarterDuration .Cancelled))
def selectedCancelledRecord : hybrid.contact.Record :=
  Minerva.Verification.PetriAffinePassage.Fixtures.selectedRecord false .Cancelled

abbrev contactOwner : Owner := owner contact scratchZero 1#u64
def selectedCommittedWord : List ProtocolLabel :=
  [.upstream (.Ok quarter, middleA.owner), .handoff,
    .downstream (.selection ⟨middle, 1#u64, .Ok quarterDuration⟩),
    .downstream (.attempt (.Ok middle, contactOwner))]
def selectedCommittedState : ProtocolState :=
  .downstream (.returned (.Ok quarter, middleA.owner)) (quarter, middleA.owner)
    (.returned (quarter, middleA.owner) contactOwner
      (.Selected quarter middle 1#u64 quarterDuration (.Committed middle)))
def selectedCommittedRecord : hybrid.contact.Record :=
  Minerva.Verification.PetriAffinePassage.Fixtures.selectedRecord true (.Committed middle)

private theorem selected_first_actual (nextCommit : Bool) :
    Petri.AffineResult.normalize
      (hybrid.execute (selectedCall nextCommit).owner (selectedCall nextCommit).request
        (selectedCall nextCommit).commit) = ok (.Ok quarter, middleA.owner) :=
  (Petri.AffineResult.normalize_commit _ _ _).mpr (first_half_returned scratchZero 1#u64)

private theorem selected_actual :
    selectActual middleA.owner = ok ⟨middle, 1#u64, .Ok quarterDuration⟩ :=
  selection_actual selectionA

private theorem zero_actual : selectActual zeroOwner = ok ⟨contact, 0#u64, .Err .Zero⟩ := by
  have localRead : execution.PetriExecution.local zeroOwner = ok contact := rfl
  have subtracted : (1#u64) - (1#u64) = ok 0#u64 := rfl
  have constructed : affine.AffineDuration.new 0#u64 1#u64 = ok (.Err .Zero) := rfl
  simp only [selectActual, localRead, affine.AffineContent.denominator,
    affine.AffineContent.numerator, affine.rational.Positive.get, subtracted, constructed, bind_tc_ok]

theorem first_cancellation_prefix :
    Prefix cancelledCall cancelledWord cancelledState ∧
      (protocol cancelledCall).Path cancelledWord entry cancelledState := by
  have actual : Petri.AffineResult.normalize
      (hybrid.execute cancelledCall.owner cancelledCall.request cancelledCall.commit) =
        ok (.Err .cancelled, admittedA.owner) :=
    (Petri.AffineResult.normalize_stop _ _ _).mpr (first_quarter_cancelled scratchZero 1#u64)
  have classification : Prefix cancelledCall cancelledWord cancelledState := .first _ actual
  exact ⟨classification, (prefix_iff _ _ _).mp classification⟩

theorem first_domain_refusal_prefix :
    Prefix refusedCall refusedWord refusedState ∧
      (protocol refusedCall).Path refusedWord entry refusedState := by
  have actual : Petri.AffineResult.normalize
      (hybrid.execute refusedCall.owner refusedCall.request refusedCall.commit) =
        ok (.Err (.refused (.Delay .OutsideDomain)), admittedA.owner) :=
    (Petri.AffineResult.normalize_stop _ _ _).mpr (first_whole_refused scratchZero 1#u64 true)
  have classification : Prefix refusedCall refusedWord refusedState := .first _ actual
  exact ⟨classification, (prefix_iff _ _ _).mp classification⟩

theorem zero_selection_refusal_prefix :
    Prefix zeroCall zeroWord zeroState ∧
      (protocol zeroCall).Path zeroWord entry zeroState := by
  have actual : Petri.AffineResult.normalize
      (hybrid.execute zeroCall.owner zeroCall.request zeroCall.commit) = ok (.Ok quarter, zeroOwner) :=
    (Petri.AffineResult.normalize_commit _ _ _).mpr (first_contact_returned scratchZero 0#u64)
  have classification : Prefix zeroCall zeroWord zeroState :=
    .refused quarter zeroOwner contact 0#u64 .Zero actual zero_actual
  exact ⟨classification, (prefix_iff _ _ _).mp classification⟩

theorem selected_common_prefixes (nextCommit : Bool) :
    Prefix (selectedCall nextCommit) [] entry ∧
      Prefix (selectedCall nextCommit) selectedFirstWord selectedFirstState ∧
      Prefix (selectedCall nextCommit) selectedAcceptedWord selectedAcceptedState ∧
      Prefix (selectedCall nextCommit) selectedAwaitingWord selectedAwaitingState ∧
      returnedPacket (selectedCall nextCommit) selectedFirstState = none ∧
      returnedPacket (selectedCall nextCommit) selectedAcceptedState = none ∧
      returnedPacket (selectedCall nextCommit) selectedAwaitingState = none :=
  ⟨.empty, .first _ (selected_first_actual nextCommit),
    .accepted quarter middleA.owner (selected_first_actual nextCommit),
    .selected quarter middleA.owner middle 1#u64 quarterDuration
      (selected_first_actual nextCommit) selected_actual, rfl, rfl, rfl⟩

theorem selected_second_cancellation_prefix :
    Prefix (selectedCall false) selectedCancelledWord selectedCancelledState ∧
      (protocol (selectedCall false)).Path selectedCancelledWord entry selectedCancelledState := by
  have attempted : Petri.AffineResult.normalize
      (hybrid.execute middleA.owner (.Delay quarterDuration) false) =
        ok (.Err .cancelled, middleA.owner) :=
    (Petri.AffineResult.normalize_stop _ _ _).mpr (second_quarter_cancelled scratchZero 1#u64)
  have classification : Prefix (selectedCall false) selectedCancelledWord selectedCancelledState :=
    .second quarter middleA.owner middle 1#u64 quarterDuration (.Err .cancelled, middleA.owner)
      (selected_first_actual false) selected_actual attempted
  exact ⟨classification, (prefix_iff _ _ _).mp classification⟩

theorem selected_second_commit_prefix :
    Prefix (selectedCall true) selectedCommittedWord selectedCommittedState ∧
      (protocol (selectedCall true)).Path selectedCommittedWord entry selectedCommittedState := by
  have attempted : Petri.AffineResult.normalize
      (hybrid.execute middleA.owner (.Delay quarterDuration) true) = ok (.Ok middle, contactOwner) :=
    (Petri.AffineResult.normalize_commit _ _ _).mpr (second_quarter_committed scratchZero 1#u64)
  have classification : Prefix (selectedCall true) selectedCommittedWord selectedCommittedState :=
    .second quarter middleA.owner middle 1#u64 quarterDuration (.Ok middle, contactOwner)
      (selected_first_actual true) selected_actual attempted
  exact ⟨classification, (prefix_iff _ _ _).mp classification⟩

theorem first_cancellation_terminal_control :
    returnedPacket cancelledCall cancelledState = some (admittedA.owner, cancelledRecord) ∧
      hybrid.contact.execute cancelledCall.owner cancelledCall.request cancelledCall.commit
        cancelledCall.nextCommit = ok (admittedA.owner, cancelledRecord) ∧
      (protocol cancelledCall).Terminal cancelledState ∧
      attemptCount cancelledWord = 1 ∧ commitCount cancelledWord = 0 ∧
      ∃ run : Petri.AffineCaller.Run admittedA quarterRequest false true,
        run.target.owner = admittedA.owner ∧ run.record = cancelledRecord ∧
          run.execution.attempts = 1 ∧ run.execution.labels.length = 0 := by
  have path := first_cancellation_prefix.2
  have packet : returnedPacket cancelledCall cancelledState = some (admittedA.owner, cancelledRecord) := rfl
  have returned := (caller_return_iff cancelledCall admittedA.owner cancelledRecord).mpr
    ⟨cancelledWord, cancelledState, path, packet⟩
  have terminal := (admitted_terminal_iff_packet admittedA quarterRequest false true path).mpr
    ⟨admittedA.owner, cancelledRecord, packet⟩
  have attempts : attemptCount cancelledWord = 1 := (completed_attempts cancelledCall path packet).trans rfl
  have commits : commitCount cancelledWord = 0 := (completed_commits cancelledCall path packet).trans rfl
  obtain ⟨run, sameOwner, sameRecord, runAttempts, runCommits⟩ :=
    completed_run admittedA quarterRequest false true path packet
  exact ⟨packet, returned, terminal, attempts, commits, run, sameOwner, sameRecord,
    runAttempts.trans attempts, runCommits.trans commits⟩

theorem first_domain_refusal_terminal_control :
    returnedPacket refusedCall refusedState = some (admittedA.owner, refusedRecord) ∧
      hybrid.contact.execute refusedCall.owner refusedCall.request refusedCall.commit
        refusedCall.nextCommit = ok (admittedA.owner, refusedRecord) ∧
      (protocol refusedCall).Terminal refusedState ∧
      attemptCount refusedWord = 1 ∧ commitCount refusedWord = 0 ∧
      ∃ run : Petri.AffineCaller.Run admittedA wholeRequest true true,
        run.target.owner = admittedA.owner ∧ run.record = refusedRecord ∧
          run.execution.attempts = 1 ∧ run.execution.labels.length = 0 := by
  have path := first_domain_refusal_prefix.2
  have packet : returnedPacket refusedCall refusedState = some (admittedA.owner, refusedRecord) := rfl
  have returned := (caller_return_iff refusedCall admittedA.owner refusedRecord).mpr
    ⟨refusedWord, refusedState, path, packet⟩
  have terminal := (admitted_terminal_iff_packet admittedA wholeRequest true true path).mpr
    ⟨admittedA.owner, refusedRecord, packet⟩
  have attempts : attemptCount refusedWord = 1 := (completed_attempts refusedCall path packet).trans rfl
  have commits : commitCount refusedWord = 0 := (completed_commits refusedCall path packet).trans rfl
  obtain ⟨run, sameOwner, sameRecord, runAttempts, runCommits⟩ :=
    completed_run admittedA wholeRequest true true path packet
  exact ⟨packet, returned, terminal, attempts, commits, run, sameOwner, sameRecord,
    runAttempts.trans attempts, runCommits.trans commits⟩

theorem zero_selection_refusal_terminal_control :
    zeroCall.owner.state.remaining = 0#u64 ∧ zeroOwner.state.remaining = 0#u64 ∧
      returnedPacket zeroCall zeroState = some (zeroOwner, zeroRecord) ∧
      hybrid.contact.execute zeroCall.owner zeroCall.request zeroCall.commit zeroCall.nextCommit =
        ok (zeroOwner, zeroRecord) ∧
      (protocol zeroCall).Terminal zeroState ∧
      attemptCount zeroWord = 1 ∧ commitCount zeroWord = 1 ∧
      ∃ run : Petri.AffineCaller.Run admittedZero threeQuarterRequest true true,
        run.target.owner = zeroOwner ∧ run.record = zeroRecord ∧
          run.execution.attempts = 1 ∧ run.execution.labels.length = 1 := by
  have path := zero_selection_refusal_prefix.2
  have packet : returnedPacket zeroCall zeroState = some (zeroOwner, zeroRecord) := rfl
  have returned := (caller_return_iff zeroCall zeroOwner zeroRecord).mpr ⟨zeroWord, zeroState, path, packet⟩
  have terminal := (admitted_terminal_iff_packet admittedZero threeQuarterRequest true true path).mpr
    ⟨zeroOwner, zeroRecord, packet⟩
  have attempts : attemptCount zeroWord = 1 := (completed_attempts zeroCall path packet).trans rfl
  have commits : commitCount zeroWord = 1 := (completed_commits zeroCall path packet).trans rfl
  obtain ⟨run, sameOwner, sameRecord, runAttempts, runCommits⟩ :=
    completed_run admittedZero threeQuarterRequest true true path packet
  exact ⟨rfl, rfl, packet, returned, terminal, attempts, commits, run, sameOwner, sameRecord,
    runAttempts.trans attempts, runCommits.trans commits⟩

theorem selected_second_cancellation_terminal_control :
    returnedPacket (selectedCall false) selectedCancelledState =
        some (middleA.owner, selectedCancelledRecord) ∧
      hybrid.contact.execute (selectedCall false).owner (selectedCall false).request
        (selectedCall false).commit (selectedCall false).nextCommit =
          ok (middleA.owner, selectedCancelledRecord) ∧
      (protocol (selectedCall false)).Terminal selectedCancelledState ∧
      attemptCount selectedCancelledWord = 2 ∧ commitCount selectedCancelledWord = 1 ∧
      ∃ run : Petri.AffineCaller.Run admittedA halfRequest true false,
        run.target.owner = middleA.owner ∧ run.record = selectedCancelledRecord ∧
          run.execution.attempts = 2 ∧ run.execution.labels.length = 1 := by
  have path := selected_second_cancellation_prefix.2
  have packet : returnedPacket (selectedCall false) selectedCancelledState =
      some (middleA.owner, selectedCancelledRecord) := rfl
  have returned := (caller_return_iff (selectedCall false) middleA.owner selectedCancelledRecord).mpr
    ⟨selectedCancelledWord, selectedCancelledState, path, packet⟩
  have terminal := (admitted_terminal_iff_packet admittedA halfRequest true false path).mpr
    ⟨middleA.owner, selectedCancelledRecord, packet⟩
  have attempts : attemptCount selectedCancelledWord = 2 :=
    (completed_attempts (selectedCall false) path packet).trans rfl
  have commits : commitCount selectedCancelledWord = 1 :=
    (completed_commits (selectedCall false) path packet).trans rfl
  obtain ⟨run, sameOwner, sameRecord, runAttempts, runCommits⟩ :=
    completed_run admittedA halfRequest true false path packet
  exact ⟨packet, returned, terminal, attempts, commits, run, sameOwner, sameRecord,
    runAttempts.trans attempts, runCommits.trans commits⟩

theorem selected_second_commit_terminal_control :
    returnedPacket (selectedCall true) selectedCommittedState = some (contactOwner, selectedCommittedRecord) ∧
      hybrid.contact.execute (selectedCall true).owner (selectedCall true).request
        (selectedCall true).commit (selectedCall true).nextCommit = ok (contactOwner, selectedCommittedRecord) ∧
      (protocol (selectedCall true)).Terminal selectedCommittedState ∧
      attemptCount selectedCommittedWord = 2 ∧ commitCount selectedCommittedWord = 2 ∧
      ∃ run : Petri.AffineCaller.Run admittedA halfRequest true true,
        run.target.owner = contactOwner ∧ run.record = selectedCommittedRecord ∧
          run.execution.attempts = 2 ∧ run.execution.labels.length = 2 := by
  have path := selected_second_commit_prefix.2
  have packet : returnedPacket (selectedCall true) selectedCommittedState =
      some (contactOwner, selectedCommittedRecord) := rfl
  have returned := (caller_return_iff (selectedCall true) contactOwner selectedCommittedRecord).mpr
    ⟨selectedCommittedWord, selectedCommittedState, path, packet⟩
  have terminal := (admitted_terminal_iff_packet admittedA halfRequest true true path).mpr
    ⟨contactOwner, selectedCommittedRecord, packet⟩
  have attempts : attemptCount selectedCommittedWord = 2 :=
    (completed_attempts (selectedCall true) path packet).trans rfl
  have commits : commitCount selectedCommittedWord = 2 :=
    (completed_commits (selectedCall true) path packet).trans rfl
  obtain ⟨run, sameOwner, sameRecord, runAttempts, runCommits⟩ :=
    completed_run admittedA halfRequest true true path packet
  exact ⟨packet, returned, terminal, attempts, commits, run, sameOwner, sameRecord,
    runAttempts.trans attempts, runCommits.trans commits⟩

def foreignCancelledTail : TailState :=
  .returned (quarter, middleB.owner) middleB.owner
    (.Selected quarter middle 1#u64 quarterDuration .Cancelled)

def foreignCancelledState : ProtocolState :=
  .downstream (.returned (.Ok quarter, middleB.owner)) (quarter, middleB.owner) foreignCancelledTail

theorem equal_physical_foreign_middle_rejected :
    middleA.physical = middleB.physical ∧
      tailAssociated false (quarter, middleB.owner) foreignCancelledTail ∧
      returnedPacket (selectedCall false) foreignCancelledState =
        some (middleB.owner, selectedCancelledRecord) ∧
      ¬actualPrefix (selectedCall false) foreignCancelledState ∧
      ∀ word, ¬(protocol (selectedCall false)).Path word entry foreignCancelledState := by
  have foreignSelection : selectActual middleB.owner = ok ⟨middle, 1#u64, .Ok quarterDuration⟩ :=
    selection_actual selectionB
  have foreignAttempt : Petri.AffineResult.normalize
      (hybrid.execute middleB.owner (.Delay quarterDuration) false) =
        ok (.Err .cancelled, middleB.owner) :=
    (Petri.AffineResult.normalize_stop _ _ _).mpr (second_quarter_cancelled scratchOne 1#u64)
  have foreignAssociated : tailAssociated false (quarter, middleB.owner) foreignCancelledTail :=
    ⟨rfl, Or.inr ⟨middle, 1#u64, quarterDuration, .Err .cancelled,
      foreignSelection, foreignAttempt, rfl⟩⟩
  have rejected : ¬actualPrefix (selectedCall false) foreignCancelledState := by
    rintro ⟨_, actual, _⟩
    rw [selected_first_actual false] at actual
    have owners := congrArg Prod.snd (Result.ok.inj actual)
    exact equal_physical_distinct_middle_owners.2 owners
  exact ⟨equal_physical_distinct_middle_owners.1, foreignAssociated, rfl, rejected,
    fun word path => rejected (path_actual (selectedCall false) path)⟩

abbrev malformedContent : affine.AffineContent := ⟨⟨2#u64, 1#u64⟩⟩
def malformedOwner : Owner := owner malformedContent scratchZero 1#u64
def malformedCall : Call := ⟨malformedOwner, quarterRequest.val, true, true⟩

private theorem malformed_first_failure :
    hybrid.execute malformedCall.owner malformedCall.request malformedCall.commit = fail .integerOverflow := rfl

/-- The raw fraction violates the content bound; its generated subtraction underflows. -/
theorem malformed_arithmetic_terminal_without_packet :
    ¬Petri.AffineExecution.ContentValid malformedOwner.state.«local» ∧
      hybrid.execute malformedCall.owner malformedCall.request malformedCall.commit = fail .integerOverflow ∧
      hybrid.contact.execute malformedCall.owner malformedCall.request malformedCall.commit
        malformedCall.nextCommit = fail .integerOverflow ∧
      (protocol malformedCall).Path [] entry entry ∧
      (protocol malformedCall).Terminal entry ∧ returnedPacket malformedCall entry = none := by
  have invalid : ¬Petri.AffineExecution.ContentValid malformedOwner.state.«local» := by
    intro valid
    have bound : (2 : ℕ) ≤ 1 := valid.bound
    omega
  have failed : hybrid.contact.execute malformedCall.owner malformedCall.request malformedCall.commit
      malformedCall.nextCommit = fail .integerOverflow := by
    simp only [hybrid.contact.execute, malformed_first_failure, bind_tc_fail]
  have terminal : (protocol malformedCall).Terminal entry := by
    intro event after step
    cases step with
    | upstream first =>
        cases first with
        | returned reply actual =>
            simp only [malformed_first_failure, Petri.AffineResult.normalize] at actual
            cases actual
    | handoff _ accepted => cases accepted
  exact ⟨invalid, malformed_first_failure, failed, .nil _, terminal, rfl⟩

end Minerva.Verification.PetriAffinePassage.Examples

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.entry

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.cancelledCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.cancelledCall

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.refusedCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.refusedCall

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.zeroCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.zeroCall

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedCall

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.cancelledWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.cancelledWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.cancelledState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.cancelledState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.cancelledRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.cancelledRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.refusedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.refusedWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.refusedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.refusedState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.refusedRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.refusedRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.zeroOwner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.zeroOwner

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.zeroWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.zeroWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.zeroState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.zeroState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.zeroRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.zeroRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedFirstWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedFirstWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedFirstState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedFirstState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedAcceptedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedAcceptedWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedAcceptedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedAcceptedState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedAwaitingWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedAwaitingWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedAwaitingState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedAwaitingState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedCancelledWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedCancelledWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedCancelledState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedCancelledState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedCancelledRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedCancelledRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.contactOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.contactOwner

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedCommittedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedCommittedWord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedCommittedState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedCommittedState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selectedCommittedRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selectedCommittedRecord

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.first_cancellation_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.first_cancellation_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.first_domain_refusal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.first_domain_refusal_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.zero_selection_refusal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.zero_selection_refusal_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selected_common_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selected_common_prefixes

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selected_second_cancellation_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selected_second_cancellation_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selected_second_commit_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selected_second_commit_prefix

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.first_cancellation_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.first_cancellation_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.first_domain_refusal_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.first_domain_refusal_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.zero_selection_refusal_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.zero_selection_refusal_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selected_second_cancellation_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selected_second_cancellation_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.selected_second_commit_terminal_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.selected_second_commit_terminal_control

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.foreignCancelledTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.foreignCancelledTail

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.foreignCancelledState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.foreignCancelledState

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.equal_physical_foreign_middle_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.equal_physical_foreign_middle_rejected

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.malformedContent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.malformedContent

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.malformedOwner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.malformedOwner

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.malformedCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.malformedCall

/-- info: 'Minerva.Verification.PetriAffinePassage.Examples.malformed_arithmetic_terminal_without_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAffinePassage.Examples.malformed_arithmetic_terminal_without_packet
