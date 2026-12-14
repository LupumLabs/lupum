import Minerva.Experiments.FutureEvidence.ReceiptShareDischarge

namespace Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples

private def first : Origin := ⟨0, 0⟩
private def latest : Origin := ⟨0, 1⟩
private def equalFields : Origin := ⟨1, 0⟩
private def firstReceipt : Receipt := ⟨first, ⟨10, 0⟩, true⟩
private def lastReceipt : Receipt := ⟨latest, ⟨10, 1⟩, false⟩
private def equalReceipt : Receipt := ⟨equalFields, ⟨20, 0⟩, true⟩

private def caller : Share := ⟨0, .caller, 10⟩
private def foreign : Share := ⟨1, .recipient 3, 10⟩
private def apart : Share := ⟨2, .recipient 4, 20⟩
private def callerLoan : LoanRef := ⟨0, 100⟩
private def foreignLoan : LoanRef := ⟨1, 101⟩
private def apartLoan : LoanRef := ⟨2, 102⟩

private def world : World :=
  ⟨[caller, foreign, apart], [⟨foreignLoan, first⟩, ⟨apartLoan, equalFields⟩],
    [firstReceipt, lastReceipt, equalReceipt]⟩

private def withCallerLoan : World :=
  { world with loans := ⟨callerLoan, first⟩ :: world.loans }

private def copy : Package := Package.copied first true

private def frame : List Package :=
  [Package.copied latest false, Package.original first foreignLoan]

private def plainCut : Cut := ⟨none, [], []⟩

private def planned (replyA : Package) : Cut :=
  ⟨some ⟨copy, [⟨0, replyA⟩, ⟨1, copy⟩]⟩, [], frame⟩

private def afterFirst (replyA : Package) : Cut :=
  ⟨some ⟨copy, [⟨1, copy⟩]⟩, [⟨0, replyA⟩], frame⟩

private def afterBoth (replyA : Package) : Cut :=
  ⟨some ⟨copy, []⟩, [⟨0, replyA⟩, ⟨1, copy⟩], frame⟩

private def childOf (ref : LoanRef) : Package :=
  Package.child true (Package.original first ref)

private def late (next : Action) : List Action :=
  [next, .inspectReply 1 1 .get, .inspectFrame 1 .original, .exportChild 0 0 2,
    .inspectReply 2 2 .original]

private def beforeOldRead (firstEvent : Event) : List Event :=
  [firstEvent, .answer (.bit true), .answer (.original first firstReceipt.location),
    .childExported 2]

/-- The latest reply is detached. The first client's child still needs the
caller ticket. The actual world preserves the two saved replies. Unchecked
erasure after the two refusals loses the old right even with live backing
and successful later observations. Both terminal paths exhibit that failure. -/
theorem older_reply_blocks_drop :
    let old := childOf callerLoan
    (planned old).step withCallerLoan .deny = .ok (afterFirst old, .denial (some 0)) ∧
    (afterFirst old).step withCallerLoan .deny = .ok (afterBoth old, .denial (some 1)) ∧
    copy.support = [] ∧ withCallerLoan.surrender 0 (afterBoth old) = none ∧
    (afterBoth old).play withCallerLoan (late .grant) =
      ⟨beforeOldRead (.commit true) ++ [.answer (.original first firstReceipt.location)], .stopped⟩ ∧
    (afterBoth old).play (withCallerLoan.withoutTicket 0) (late .grant) =
      ⟨beforeOldRead (.commit true), .unavailable⟩ ∧
    (afterBoth old).play (withCallerLoan.withoutTicket 0) (late .abandon) =
      ⟨beforeOldRead .abandonment, .unavailable⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two detached packages may be published and used after the caller
ticket for their modeled block is removed. A separately held frame still observes
its own original receipt through the surviving ticket. -/
theorem detached_exports_and_frame :
    let detached := world.withoutTicket 0
    let cut := planned (Package.child true copy)
    world.surrender 0 cut = some detached ∧ detached.retains 10 = true ∧
    (∀ actions, cut.play detached actions = cut.play world actions) ∧
    cut.play detached [.deny, .deny, .abandon, .inspectReply 1 1 .get,
      .exportChild 0 0 2, .inspectReply 2 2 .get, .inspectFrame 1 .original] =
      ⟨[.denial (some 0), .denial (some 1), .abandonment, .answer (.bit true), .childExported 2,
        .answer (.bit true), .answer (.original first firstReceipt.location)], .stopped⟩ :=
  ⟨rfl, rfl, (World.surrender_sound (ticket := 0) rfl).2.2, rfl⟩

/-- Two identical Boolean getter results reveal neither an unused caller
loan nor an independent share. Only the former blocks this caller's drop. -/
theorem equal_scalar_pins :
    let dependent := Package.pinned callerLoan copy
    let independent := Package.borrowed first foreignLoan
    Package.observe withCallerLoan dependent .get = Package.observe withCallerLoan independent .get ∧
    dependent.support = [0] ∧ independent.support = [1] ∧
    withCallerLoan.surrender 0 {plainCut with frame := [dependent]} = none ∧
    world.surrender 0 {plainCut with frame := [independent]} = some (world.withoutTicket 0) ∧
    Package.observe (world.withoutTicket 0) independent .get = some (.bit true) ∧
    (world.withoutTicket 0).retains 10 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def cleanupPin : Package := Package.pinned callerLoan copy

/-- The saved reply and frame each keep a ticket in the representation
without registering a lookup loan of that ticket. The copied answers stay
available. Removing just the pin admits surrender. Supplying only the other
root classes to the checker also admits it, isolating each support veto. -/
theorem held_support_vetoes_without_registered_loan :
    let old := afterBoth cleanupPin
    let framed : Cut := { plainCut with frame := [cleanupPin] }
    let detached := world.withoutTicket 0
    (world.loans.any fun loan => loan.ref.ticket == 0) = false ∧
    old.play world [.inspectReply 0 0 .get, .inspectReply 1 1 .get] =
      ⟨[.answer (.bit true), .answer (.bit true)], .stopped⟩ ∧
    framed.play world [.inspectFrame 0 .get] = ⟨[.answer (.bit true)], .stopped⟩ ∧
    (world.surrender 0 old = none ∧
      world.surrender 0 (afterBoth copy) = some detached ∧
      world.surrender 0 {old with saved := []} = some detached) ∧
    (world.surrender 0 framed = none ∧
      world.surrender 0 {framed with frame := [copy]} = some detached ∧
      world.surrender 0 {framed with frame := []} = some detached) :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- The pending operand and an unpublished denial reply contribute support
before either is observed. Each pin vetoes surrender with the same registry
and the same visible payload as the unpinned layout. -/
theorem pending_support_vetoes_without_registered_loan :
    let withOperand := fun (package : Package) =>
      ({ plainCut with pending := some ⟨package, []⟩ } : Cut)
    let pending := withOperand cleanupPin
    let queued := planned cleanupPin
    let detached := world.withoutTicket 0
    (world.loans.any fun loan => loan.ref.ticket == 0) = false ∧
    pending.play world [.grant] = ⟨[.commit true], .stopped⟩ ∧
    queued.play world [.deny, .inspectReply 0 0 .get] =
      ⟨[.denial (some 0), .answer (.bit true)], .stopped⟩ ∧
    (world.surrender 0 pending = none ∧
      world.surrender 0 (withOperand copy) = some detached ∧
      world.surrender 0 {pending with pending := none} = some detached) ∧
    (world.surrender 0 queued = none ∧
      world.surrender 0 (planned copy) = some detached ∧
      world.surrender 0 {queued with pending := some ⟨copy, []⟩} = some detached) :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

-- Both arguments can be supplied by different modules. Only the second is captured.
private def capturesSecond (_ : Origin × LoanRef) (second : Origin × LoanRef) : Package :=
  Package.borrowed second.1 second.2

/-- Linking the same capture rule at different actual arguments yields a
distinct ticket dependency. Sharing backing with another ticket permits
local surrender, and sharing the caller ticket blocks it. -/
theorem instantiate_aliases :
    let cutFor := fun second =>
      {plainCut with frame := [capturesSecond (first, callerLoan) second]}
    let disjointWorld : World :=
      { world with owners := [caller, apart], loans := [⟨apartLoan, equalFields⟩] }
    world.surrender 0 (cutFor (first, foreignLoan)) = some (world.withoutTicket 0) ∧
    (world.withoutTicket 0).retains 10 = true ∧
    withCallerLoan.surrender 0 (cutFor (first, callerLoan)) = none ∧
    disjointWorld.surrender 0 (cutFor (equalFields, apartLoan)) =
      some (disjointWorld.withoutTicket 0) ∧
    (disjointWorld.withoutTicket 0).retains 10 = false ∧
    Package.observe (disjointWorld.withoutTicket 0)
      (capturesSecond (first, callerLoan) (equalFields, apartLoan)) .get = some (.bit true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two model rows can have equal fields and ordinal under distinct
journal names. A loan resolves at its registered label. -/
theorem equal_fields_wrong_origin :
    Package.observe world (Package.original first foreignLoan) .get =
      Package.observe world (Package.original equalFields apartLoan) .get ∧
    Package.observe world (Package.original equalFields apartLoan) .original =
      some (.original equalFields equalReceipt.location) ∧
    Package.observe world (Package.original first apartLoan) .original = none ∧
    Package.observe world (Package.copied first true) .origin ≠
      Package.observe world (Package.copied equalFields true) .origin :=
  ⟨rfl, rfl, rfl, by decide⟩

/-- A registry-only precondition matters even when the cut's roots are
detached. For a trusted acting identifier, the ledger rejects mismatches
and accepts the matching identifier. Its source is the dispatcher. -/
theorem registry_and_recipient_checks :
    withCallerLoan.surrender 0 plainCut = none ∧
    world.surrender 1 plainCut = none ∧
    (afterBoth copy).play world [.inspectReply 1 0 .get] = ⟨[], .wrongRecipient⟩ ∧
    (afterBoth (childOf foreignLoan)).play world [.exportChild 1 0 2] =
      ⟨[], .wrongRecipient⟩ ∧
    (afterBoth copy).play world [.inspectReply 0 0 .get] = ⟨[.answer (.bit true)], .stopped⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An arbitrary list cannot establish a unique ticket, loan or origin.
An original location with two purported issuances is also ambiguous. -/
theorem ambiguous_registry_is_rejected :
    let ownerCollision : World :=
      { world with owners := ⟨0, .recipient 7, 20⟩ :: world.owners }
    let reversedCollision : World :=
      { world with owners := world.owners ++ [⟨0, .recipient 7, 20⟩] }
    let loanCollision : World :=
      { world with loans := ⟨⟨2, 101⟩, equalFields⟩ :: world.loans }
    let originCollision : World :=
      { world with history := ⟨first, ⟨10, 2⟩, false⟩ :: world.history }
    let locationCollision : World :=
      { world with history := ⟨⟨1, 2⟩, firstReceipt.location, false⟩ :: world.history }
    ownerCollision.surrender 0 plainCut = none ∧
    reversedCollision.surrender 0 plainCut = none ∧
    Package.observe loanCollision (Package.original first foreignLoan) .original = none ∧
    Package.observe originCollision (Package.original first foreignLoan) .original = none ∧
    Package.observe locationCollision (Package.original first foreignLoan) .original = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Under a simple owner-backed quota, the same one-unit request can change
from refusal to grant if the last ten-unit owner leaves. An independent
owner preserves the charge. The observer here is external to the calculus. -/
theorem quota_distinguishes_last_owner :
    let sole : World := {world with owners := [caller], loans := []}
    let oneUnitGrants := fun (provider : World) =>
      (if provider.retains 10 then 10 else 0) + 1 ≤ 10
    sole.surrender 0 plainCut = some (sole.withoutTicket 0) ∧
    ¬oneUnitGrants sole ∧ oneUnitGrants (sole.withoutTicket 0) ∧
    ¬oneUnitGrants (world.withoutTicket 0) :=
  ⟨rfl, by decide, by decide, by decide⟩

/-- Borrowing through the foreign ticket and eagerly copying its registered
field are interchangeable at one declared position. The other frame
roots and the pending request remain observable, including a child published
by an earlier denial after the grant. -/
theorem independent_borrowed_replacement :
    let cut := planned (Package.child true copy)
    let detached := world.withoutTicket 0
    let borrowed := cut.withFrameRoot (Package.borrowed first foreignLoan)
    let copied := cut.withFrameRoot copy
    world.read first foreignLoan = some firstReceipt ∧
    world.surrender 0 borrowed = some detached ∧
    world.surrender 0 copied = some detached ∧
    (∀ actions : List Action, copied.play detached actions = borrowed.play detached actions) ∧
    copied.play detached [.deny, .deny, .grant, .inspectFrame 0 .get, .inspectFrame 1 .get,
      .inspectFrame 2 .original, .exportChild 0 0 2, .inspectReply 2 2 .get] =
      ⟨[.denial (some 0), .denial (some 1), .commit true, .answer (.bit true), .answer (.bit false),
        .answer (.original first firstReceipt.location), .childExported 2, .answer (.bit true)],
        .stopped⟩ := by
  have replaced := (planned (Package.child true copy)).replace_borrowed_frame
    (world := world) (detached := world.withoutTicket 0) (ticket := 0)
    (origin := first) (ref := foreignLoan) (receipt := firstReceipt) rfl rfl
  exact ⟨rfl, rfl, replaced.2.1, replaced.2.2.2, rfl⟩

/-- Before retirement the caller-backed getter and its copy agree on
every query. The borrowed layout fails certification. Injecting erasure
exposes the difference while the foreign ticket still keeps the block live. -/
theorem retiring_getter_cannot_substitute :
    let borrowed := Package.borrowed first callerLoan
    let gone := withCallerLoan.withoutTicket 0
    (∀ query : Query, Package.observe withCallerLoan copy query =
      Package.observe withCallerLoan borrowed query) ∧
    withCallerLoan.surrender 0 (plainCut.withFrameRoot borrowed) = none ∧
    gone.retains 10 = true ∧
    (plainCut.withFrameRoot borrowed).play gone [.inspectFrame 0 .get] = ⟨[], .unavailable⟩ ∧
    (plainCut.withFrameRoot copy).play gone [.inspectFrame 0 .get] =
      ⟨[.answer (.bit true)], .stopped⟩ := by
  have agrees := Package.copyFrom_matches_borrowed
    (world := withCallerLoan) (origin := first) (ref := callerLoan) (receipt := firstReceipt) rfl
  exact ⟨agrees.2, rfl, rfl, rfl, rfl⟩

end Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.older_reply_blocks_drop' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.older_reply_blocks_drop

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.detached_exports_and_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.detached_exports_and_frame

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.equal_scalar_pins' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.equal_scalar_pins

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.instantiate_aliases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.instantiate_aliases

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.equal_fields_wrong_origin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.equal_fields_wrong_origin

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.registry_and_recipient_checks' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.registry_and_recipient_checks

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.ambiguous_registry_is_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.ambiguous_registry_is_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.quota_distinguishes_last_owner' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.quota_distinguishes_last_owner

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.independent_borrowed_replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.independent_borrowed_replacement

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.retiring_getter_cannot_substitute' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.retiring_getter_cannot_substitute

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.held_support_vetoes_without_registered_loan' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.held_support_vetoes_without_registered_loan

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.pending_support_vetoes_without_registered_loan' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Examples.pending_support_vetoes_without_registered_loan
