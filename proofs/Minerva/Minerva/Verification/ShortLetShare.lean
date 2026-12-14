import Minerva.Verification.ShortLetReplay

/-! A checked release of one modeled caller share at the reached Short let.
The generated operations supply the pending operand, historical getter
and resume equations. The linker supplies occurrence and location names.
Owners, loans, earlier deliveries and their recipient ledger belong to
the finite caller model. -/

namespace Minerva.Verification.ShortLetShare

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Experiments.FutureEvidence.ReceiptShareDischarge
  (Action Cut Event Export LoanRef Package Receipt Share Terminal Ticket Trace World)
open Minerva.Verification.IssuedProjection
open Minerva.Verification.IssuedProjectionShareCover (JournalOccurrence issuedOrigin linkShortHistory)
open Minerva.Verification.ShortLetReplay
open Minerva.Verification.Vave.ReceiptIndexedBind

variable {selection : Origin.Selection} {capture : Bool} {invocation : Nat}

private theorem native_first_field (run : ShortIssuedRun selection capture invocation) :
    get_record run.native.value (fieldIndex .first) = ok (some capture) :=
  (run.getter .first).2.trans (congrArg (fun bit => ok (some bit)) run.projections.1)

private theorem link_singleton (entry : JournalOccurrence) (world : World) :
    linkShortHistory world [entry] =
      world.extendHistory [⟨issuedOrigin entry.run, entry.location, entry.capture⟩] := by
  unfold linkShortHistory
  simp only [List.map_cons, List.map_nil, List.nodup_singleton, and_self, if_true]
  change ((List.mapM
    (fun item : JournalOccurrence =>
      match get_record item.run.native.value (fieldIndex .first) with
      | .ok (some bit) => some (⟨issuedOrigin item.run, item.location, bit⟩ : Receipt)
      | _ => none) [entry]).bind world.extendHistory) = _
  simp [native_first_field entry.run]

/-- The earlier receipt in the checked history is selected through the same
native getter that certifies the historical observation. The occurrence
and location names are assigned by the linker. -/
theorem linked_receipt {entry : JournalOccurrence} {world linked : World}
    (assembled : linkShortHistory world [entry] = some linked) :
    World.ExtendsHistory world linked ∧
    linked.historicalReceipt (issuedOrigin entry.run) =
      some ⟨issuedOrigin entry.run, entry.location, entry.capture⟩ := by
  rw [link_singleton] at assembled
  obtain ⟨extension, realized⟩ := World.extendHistory_sound assembled
  exact ⟨extension, realized ⟨issuedOrigin entry.run, entry.location, entry.capture⟩ (by simp)⟩

/-- The grant step supplies the complete held cut to the release check. -/
private def surrenderAfterGrant (entry : JournalOccurrence) (after : Cut)
    (world : World) (ticket : Ticket) : Option World :=
  (linkShortHistory world [entry]).bind fun linked =>
    (linked.owner ticket).bind fun owner =>
      if owner.block = entry.location.block then linked.surrender ticket after else none

/-- Grant the authoritative current cut and then try to retire the selected share.
The match with the issued run uses the current cut's own ledger and frame.
A successful grant returns its event and full cut even when release is denied. -/
def grantWithSurrender (entry : JournalOccurrence) (before : Cut) (world : World) (ticket : Ticket)
    (_pending : pendingCut entry.run before.saved before.frame.tail = some before) :
    Except Terminal (Cut × Event × Option World) :=
  match before.step world .grant with
  | .error terminal => .error terminal
  | .ok (after, event) => .ok (after, event, surrenderAfterGrant entry after world ticket)

private theorem grant_facts {entry : JournalOccurrence} {before after : Cut} {world : World}
    {ticket : Ticket} {pending : pendingCut entry.run before.saved before.frame.tail = some before}
    {event : Event} {released : Option World}
    (returned : grantWithSurrender entry before world ticket pending = .ok (after, event, released)) :
    before.step world .grant = .ok (after, event) ∧
    surrenderAfterGrant entry after world ticket = released := by
  cases stepped : before.step world .grant with
  | error terminal => simp [grantWithSurrender, stepped] at returned
  | ok result =>
    obtain ⟨next, output⟩ := result
    simp only [grantWithSurrender, stepped] at returned
    cases returned
    exact ⟨rfl, rfl⟩

/-- The returned cut and event come from the grant of this issued request.
The consumed operand is the pending bit and the ledger and frame survive entry. -/
theorem grant_result {entry : JournalOccurrence} {before after : Cut} {world : World}
    {ticket : Ticket} {pending : pendingCut entry.run before.saved before.frame.tail = some before}
    {event : Event} {released : Option World}
    (returned : grantWithSurrender entry before world ticket pending = .ok (after, event, released)) :
    before.step world .grant = .ok (after, event) ∧ event = .commit (!entry.capture) ∧
    after.pending = none ∧ after.saved = before.saved ∧ after.frame = before.frame := by
  obtain ⟨stepped, _⟩ := grant_facts returned
  have expected := finite_grant entry.run world pending (enteredCut_eq entry.run before.saved before.frame.tail)
  obtain ⟨sameCut, sameEvent⟩ := Prod.mk.inj (Except.ok.inj (stepped.symm.trans expected))
  have matched := Option.some.inj ((pendingCut_eq entry.run before.saved before.frame.tail).symm.trans pending)
  have sameFrame := congrArg Cut.frame matched
  refine ⟨stepped, sameEvent, ?_⟩
  rw [sameCut]
  exact ⟨rfl, rfl, sameFrame⟩

private theorem surrender_facts {entry : JournalOccurrence} {after : Cut}
    {world detached : World} {ticket : Ticket}
    (checked : surrenderAfterGrant entry after world ticket = some detached) :
    ∃ (linked : World) (owner : Share), linkShortHistory world [entry] = some linked ∧
      linked.owner ticket = some owner ∧ owner.block = entry.location.block ∧
      linked.surrender ticket after = some detached := by
  unfold surrenderAfterGrant at checked
  cases assembled : linkShortHistory world [entry] with
  | none => simp [assembled] at checked
  | some linked =>
    simp only [assembled, Option.bind_some] at checked
    cases owns : linked.owner ticket with
    | none => simp [owns] at checked
    | some owner =>
      simp only [owns, Option.bind_some] at checked
      split at checked
      · rename_i block
        exact ⟨linked, owner, rfl, owns, block, checked⟩
      · cases checked

/-- A successful release retires exactly the selected caller share. Every
finite interaction at the cut returned by the grant has the same trace.
The checked release preserves the selected historical row. -/
theorem surrender_sound {entry : JournalOccurrence} {before after : Cut} {world detached : World}
    {ticket : Ticket} {pending : pendingCut entry.run before.saved before.frame.tail = some before}
    {event : Event}
    (returned : grantWithSurrender entry before world ticket pending = .ok (after, event, some detached)) :
    before.step world .grant = .ok (after, event) ∧
    (∃ owner, world.owner ticket = some owner ∧ owner.holder = .caller ∧
      owner.block = entry.location.block) ∧
    detached.owners = (world.withoutTicket ticket).owners ∧
    detached.owner ticket = none ∧
    (∀ kept, kept ≠ ticket → detached.owner kept = world.owner kept) ∧
    detached.historicalReceipt (issuedOrigin entry.run) =
      some ⟨issuedOrigin entry.run, entry.location, entry.capture⟩ ∧
    ∀ actions : List Action, after.play detached actions = after.play world actions := by
  obtain ⟨stepped, checked⟩ := grant_facts returned
  obtain ⟨linked, owner, assembled, owns, block, accepted⟩ := surrender_facts checked
  obtain ⟨extension, history⟩ := linked_receipt assembled
  obtain ⟨retired, kept, played⟩ := World.surrender_sound accepted
  have previousOwner : world.owner ticket = some owner := by
    simpa only [World.owner, extension.owners] using owns
  have projected : detached = linked.withoutTicket ticket ∧ owner.holder = .caller := by
    simp only [World.surrender, owns] at accepted
    split at accepted
    · rename_i permitted
      exact ⟨(Option.some.inj accepted).symm, permitted.1⟩
    · cases accepted
  refine ⟨stepped, ⟨owner, previousOwner, projected.2, block⟩, ?_, retired, ?_, ?_, ?_⟩
  · simp only [projected.1, World.withoutTicket, extension.owners]
  · intro other distinct
    exact (kept other distinct).trans (by simp only [World.owner, extension.owners])
  · rw [projected.1]
    exact history
  · intro actions
    exact (played actions).trans (after.play_of_same_reads extension.readEq actions)

/-- Copying is justified by the actual last readable operand at the Short
let, under any number of native denials. The grant commits the pending
operand and the designated frame slot answers the earlier native getter. -/
theorem information_copy (run : ShortIssuedRun selection capture invocation) (retries : Nat)
    (world : World) {saved : List Export} {frame : List Package} {before after : Cut}
    (pending : pendingCut run saved frame = some before)
    (entered : enteredCut run saved frame = some after) :
    SourceOperations run retries ∧
    get_record run.native.value (fieldIndex .first) = ok (some capture) ∧
    after.play world [.inspectFrame 0 .get] = ⟨[.answer (.bit capture)], .stopped⟩ ∧
    before.play world (List.replicate retries .deny ++ [.grant, .inspectFrame 0 .get]) =
      ⟨List.replicate retries (.denial none) ++ [.commit (!capture), .answer (.bit capture)], .stopped⟩ := by
  have copied : after.play world [.inspectFrame 0 .get] = ⟨[.answer (.bit capture)], .stopped⟩ := by
    have found := entered
    rw [enteredCut_eq] at found
    cases found
    rfl
  refine ⟨actual_short_operations run retries, native_first_field run, copied, ?_⟩
  simpa only [copied] using finite_retry_trace run world pending entered retries [.inspectFrame 0 .get]

/-- A dependence in a saved reply vetoes surrender independently of the
loan registry. The successful grant's event and cut stay available. -/
theorem saved_reply_blocks_surrender {entry : JournalOccurrence} {before after : Cut}
    {world : World} {ticket : Ticket} {event : Event}
    (pending : pendingCut entry.run before.saved before.frame.tail = some before)
    (granted : before.step world .grant = .ok (after, event)) {reply : Export}
    (delivered : reply ∈ after.saved) (dependent : ticket ∈ reply.package.support) :
    grantWithSurrender entry before world ticket pending = .ok (after, event, none) := by
  have veto : surrenderAfterGrant entry after world ticket = none := by
    cases result : surrenderAfterGrant entry after world ticket with
    | none => rfl
    | some detached =>
      obtain ⟨linked, owner, _, owns, _, checked⟩ := surrender_facts result
      have support : ticket ∈ after.support :=
        List.mem_append_right _ (List.mem_append_left _
          (List.mem_flatMap_of_mem (f := fun item : Export => item.package.support) delivered dependent))
      simp [World.surrender, owns, support] at checked
  simp only [grantWithSurrender, granted, veto]

private def testOccurrence (run : ShortIssuedRun selection capture 0) : JournalOccurrence :=
  ⟨0, selection, capture, 0, run, ⟨10, 0⟩⟩

private def callerRef : LoanRef := ⟨0, 20⟩
private def recipientRef : LoanRef := ⟨1, 21⟩

private def sharedWorld (origin : Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Origin)
    (bit : Bool) (ref : LoanRef) : World :=
  ⟨[⟨0, .caller, 10⟩, ⟨1, .recipient 7, 10⟩], [⟨ref, origin⟩], [⟨origin, ⟨10, 0⟩, bit⟩]⟩

private theorem link_shared (run : ShortIssuedRun selection capture 0) (ref : LoanRef) :
    let world := sharedWorld (issuedOrigin run) capture ref
    linkShortHistory world [testOccurrence run] = some world := by
  dsimp only
  rw [link_singleton]
  cases capture <;> rfl

/-- In the surrounding model, two earlier denials delivered a borrowing reply
and then a copy to different recipients. The finite view of Short's generated
denials preserves that ledger and delivers no new reply. The checked information
copy works while the older reply still requires the caller ticket. -/
theorem older_denial_blocks_surrender (run : ShortIssuedRun selection capture 0) (retries : Nat) :
    let entry := testOccurrence run
    let origin := issuedOrigin run
    let copy := Package.copied origin capture
    let old : Export := ⟨7, Package.borrowed origin callerRef⟩
    let newer : Export := ⟨8, copy⟩
    let saved := [old, newer]
    let world := sharedWorld origin capture callerRef
    let operand := Package.copied ⟨0, 1⟩ (!capture)
    let before : Cut := ⟨some ⟨operand, []⟩, saved, [copy]⟩
    let scheduled : Cut := { before with pending := some ⟨operand, [old, newer]⟩, saved := [] }
    let firstDelivery : Cut := { before with pending := some ⟨operand, [newer]⟩, saved := [old] }
    let after : Cut := ⟨none, saved, [copy]⟩
    scheduled.step world .deny = .ok (firstDelivery, .denial (some 7)) ∧
    firstDelivery.step world .deny = .ok (before, .denial (some 8)) ∧
    SourceOperations run retries ∧
    get_record run.native.value (fieldIndex .first) = ok (some capture) ∧
    before.step world .grant = .ok (after, .commit (!capture)) ∧
    linkShortHistory world [entry] = some world ∧
    before.play world (List.replicate retries .deny ++
      [.grant, .inspectFrame 0 .get, .inspectReply 8 1 .get, .inspectReply 7 0 .get]) =
      ⟨List.replicate retries (.denial none) ++
        [.commit (!capture), .answer (.bit capture), .answer (.bit capture), .answer (.bit capture)],
        .stopped⟩ ∧
    grantWithSurrender entry before world 0 (pendingCut_eq run saved []) =
      .ok (after, .commit (!capture), none) ∧
    (world.withoutTicket 0).retains 10 = true ∧
    after.play (world.withoutTicket 0) [.inspectFrame 0 .get, .inspectReply 8 1 .get, .inspectReply 7 0 .get] =
      ⟨[.answer (.bit capture), .answer (.bit capture)], .unavailable⟩ := by
  dsimp only
  let origin := issuedOrigin run
  let saved : List Export := [⟨7, Package.borrowed origin callerRef⟩, ⟨8, Package.copied origin capture⟩]
  have pending := pendingCut_eq run saved []
  have entered := enteredCut_eq run saved []
  refine ⟨rfl, rfl, actual_short_operations run retries, native_first_field run, rfl,
    link_shared run callerRef, ?_, ?_, rfl, rfl⟩
  · rw [finite_retry_trace run _ pending entered]
    rfl
  · exact saved_reply_blocks_surrender pending rfl (List.mem_cons_self ..) (List.mem_cons_self ..)

/-- With the old reply borrowing through the independent recipient share,
the same reached let admits release of the caller share. The checked copy and
the old recipient's registered read both work, and the wrong recipient is
still rejected. Every finite interaction with the returned cut is preserved. -/
theorem independent_denial_allows_surrender (run : ShortIssuedRun selection capture 0) (retries : Nat) :
    let entry := testOccurrence run
    let origin := issuedOrigin run
    let copy := Package.copied origin capture
    let old : Export := ⟨7, Package.borrowed origin recipientRef⟩
    let newer : Export := ⟨8, copy⟩
    let saved := [old, newer]
    let world := sharedWorld origin capture recipientRef
    let operand := Package.copied ⟨0, 1⟩ (!capture)
    let before : Cut := ⟨some ⟨operand, []⟩, saved, [copy]⟩
    let scheduled : Cut := { before with pending := some ⟨operand, [old, newer]⟩, saved := [] }
    let firstDelivery : Cut := { before with pending := some ⟨operand, [newer]⟩, saved := [old] }
    let after : Cut := ⟨none, saved, [copy]⟩
    let detached := world.withoutTicket 0
    scheduled.step world .deny = .ok (firstDelivery, .denial (some 7)) ∧
    firstDelivery.step world .deny = .ok (before, .denial (some 8)) ∧
    SourceOperations run retries ∧
    before.step world .grant = .ok (after, .commit (!capture)) ∧
    grantWithSurrender entry before world 0 (pendingCut_eq run saved []) =
      .ok (after, .commit (!capture), some detached) ∧
    detached.owner 0 = none ∧
    detached.owner 1 = world.owner 1 ∧ detached.retains 10 = true ∧
    (∀ actions, after.play detached actions = after.play world actions) ∧
    after.play detached [.inspectFrame 0 .get, .inspectReply 7 0 .get] =
      ⟨[.answer (.bit capture), .answer (.bit capture)], .stopped⟩ ∧
    after.play detached [.inspectReply 8 0 .get] = ⟨[], .wrongRecipient⟩ := by
  let origin := issuedOrigin run
  let copy := Package.copied origin capture
  let saved : List Export := [⟨7, Package.borrowed origin recipientRef⟩, ⟨8, copy⟩]
  let world := sharedWorld origin capture recipientRef
  let before : Cut := ⟨some ⟨Package.copied ⟨0, 1⟩ (!capture), []⟩, saved, [copy]⟩
  let after : Cut := ⟨none, saved, [copy]⟩
  let detached := world.withoutTicket 0
  have granted : before.step world .grant = .ok (after, .commit (!capture)) := rfl
  have checked : grantWithSurrender (testOccurrence run) before world 0 (pendingCut_eq run saved []) =
      .ok (after, .commit (!capture), some detached) := by
    have linked : linkShortHistory world [testOccurrence run] = some world := link_shared run recipientRef
    simp only [grantWithSurrender, granted, surrenderAfterGrant, linked]
    rfl
  obtain ⟨_, _, _, retired, _, _, played⟩ := surrender_sound checked
  exact ⟨rfl, rfl, actual_short_operations run retries, granted, checked, retired, rfl, rfl, played, rfl, rfl⟩

/-- Each model denial delivers its own reply before granting from the returned
pending cut. Both grants preserve the copied answers, and the pinned reply
alone vetoes surrender with the same registry. -/
theorem saved_support_is_checked (run : ShortIssuedRun selection capture 0) :
    let entry := testOccurrence run
    let origin := issuedOrigin run
    let copy := Package.copied origin capture
    let pinned : Export := ⟨7, Package.pinned callerRef copy⟩
    let detachedReply : Export := ⟨7, copy⟩
    let world := sharedWorld origin capture recipientRef
    let operand := Package.copied ⟨0, 1⟩ (!capture)
    let queued : Export → Cut := fun reply => ⟨some ⟨operand, [reply]⟩, [], [copy]⟩
    let delivered : Export → Cut := fun reply => ⟨some ⟨operand, []⟩, [reply], [copy]⟩
    let entered : Export → Cut := fun reply => ⟨none, [reply], [copy]⟩
    let actions : List Action := [.inspectFrame 0 .get, .inspectReply 7 0 .get]
    let answers : Trace := ⟨[.answer (.bit capture), .answer (.bit capture)], .stopped⟩
    (world.loans.any fun loan => loan.ref.ticket == 0) = false ∧
    (queued pinned).step world .deny = .ok (delivered pinned, .denial (some 7)) ∧
    grantWithSurrender entry (delivered pinned) world 0 (pendingCut_eq run [pinned] []) =
      .ok (entered pinned, .commit (!capture), none) ∧
    (entered pinned).play world actions = answers ∧
    (queued detachedReply).step world .deny = .ok (delivered detachedReply, .denial (some 7)) ∧
    grantWithSurrender entry (delivered detachedReply) world 0 (pendingCut_eq run [detachedReply] []) =
      .ok (entered detachedReply, .commit (!capture), some (world.withoutTicket 0)) ∧
    (entered detachedReply).play (world.withoutTicket 0) actions = answers := by
  dsimp only
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_, rfl⟩
  · exact saved_reply_blocks_surrender (pendingCut_eq run _ []) rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
  · let origin := issuedOrigin run
    let copy := Package.copied origin capture
    let saved : List Export := [⟨7, copy⟩]
    let before : Cut := ⟨some ⟨Package.copied ⟨0, 1⟩ (!capture), []⟩, saved, [copy]⟩
    let after : Cut := ⟨none, saved, [copy]⟩
    let world := sharedWorld origin capture recipientRef
    have granted : before.step world .grant = .ok (after, .commit (!capture)) := rfl
    change grantWithSurrender (testOccurrence run) before world 0 (pendingCut_eq run saved []) =
      .ok (after, .commit (!capture), some (world.withoutTicket 0))
    have linked : linkShortHistory world [testOccurrence run] = some world := link_shared run recipientRef
    simp only [grantWithSurrender, granted, surrenderAfterGrant, linked]
    rfl

end Minerva.Verification.ShortLetShare

/-- info: 'Minerva.Verification.ShortLetShare.linked_receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.linked_receipt
/-- info: 'Minerva.Verification.ShortLetShare.grant_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.grant_result
/-- info: 'Minerva.Verification.ShortLetShare.surrender_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.surrender_sound
/-- info: 'Minerva.Verification.ShortLetShare.information_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.information_copy
/-- info: 'Minerva.Verification.ShortLetShare.saved_reply_blocks_surrender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.saved_reply_blocks_surrender
/-- info: 'Minerva.Verification.ShortLetShare.older_denial_blocks_surrender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.older_denial_blocks_surrender
/-- info: 'Minerva.Verification.ShortLetShare.independent_denial_allows_surrender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.independent_denial_allows_surrender
/-- info: 'Minerva.Verification.ShortLetShare.saved_support_is_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ShortLetShare.saved_support_is_checked
