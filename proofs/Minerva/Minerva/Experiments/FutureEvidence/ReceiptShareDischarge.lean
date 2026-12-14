import Init.Data.List.Lemmas

/-!
A sequential model of a checked release at one cut. A ticket names an owner,
a location names backing, and an origin is a nominal journal and slot.
Relating those names and the model history to actual occurrences requires
a trusted link. Live model reads require a registered loan.
-/

namespace Minerva.Experiments.FutureEvidence.ReceiptShareDischarge

abbrev Ticket := Nat
abbrev Block := Nat
abbrev Recipient := Nat

inductive Holder where
  | caller
  | recipient (id : Recipient)
  deriving DecidableEq

/-- A model key. Distinct actual journals have distinct keys when the
linker assigns them distinct journal names and populates history from them. -/
structure Origin where
  journal : Nat
  slot : Nat
  deriving DecidableEq

structure Location where
  block : Block
  offset : Nat
  deriving DecidableEq

structure Receipt where
  origin : Origin
  location : Location
  bit : Bool
  deriving DecidableEq

structure Share where
  ticket : Ticket
  holder : Holder
  block : Block

structure LoanRef where
  ticket : Ticket
  serial : Nat
  deriving DecidableEq

structure RegisteredLoan where
  ref : LoanRef
  origin : Origin

structure World where
  owners : List Share
  loans : List RegisteredLoan
  history : List Receipt

private def uniqueMatch {α : Type} (items : List α) (selects : α → Bool) : Option α :=
  match items.filter selects with
  | [item] => some item
  | _ => none

/-- Ambiguous ticket declarations cannot authorize surrender or borrowing. -/
def World.owner (world : World) (ticket : Ticket) : Option Share :=
  uniqueMatch world.owners fun share => share.ticket == ticket

/-- Unchecked state projection for the erasure theorem and failure controls.
The caller operation is `World.surrender`. -/
def World.withoutTicket (world : World) (ticket : Ticket) : World :=
  { world with owners := world.owners.filter fun share => share.ticket != ticket }

/-- This reports modeled owner retention. Provider liveness, in-flight
operations and destructor behavior require separate evidence. -/
def World.retains (world : World) (block : Block) : Bool :=
  world.owners.any fun share => share.block == block

/-- Find the model's unique historical row for an origin. A second
record at its location is ambiguous even when the origins differ. This
lookup supplies historical data independently of any live owner or loan. -/
def World.historicalReceipt (world : World) (origin : Origin) : Option Receipt :=
  (uniqueMatch world.history fun receipt => receipt.origin == origin).filter fun receipt =>
    (world.history.filter fun row => row.location == receipt.location).length == 1

private theorem uniqueMatch_member {α : Type} {items : List α} {selects : α → Bool} {item : α}
    (found : uniqueMatch items selects = some item) : item ∈ items ∧ selects item = true := by
  unfold uniqueMatch at found
  cases matchesFound : items.filter selects with
  | nil => simp [matchesFound] at found
  | cons head rest =>
    cases rest with
    | nil =>
      simp only [matchesFound] at found
      cases found
      have member : item ∈ items.filter selects := by simp [matchesFound]
      exact List.mem_filter.mp member
    | cons next rest => simp [matchesFound] at found

/-- A successful lookup identifies a row in the supplied model history.
Actual issuance provenance is an obligation of the history producer. -/
theorem World.historicalReceipt_member {world : World} {origin : Origin} {receipt : Receipt}
    (found : world.historicalReceipt origin = some receipt) :
    receipt ∈ world.history ∧ receipt.origin = origin := by
  have member := uniqueMatch_member (Option.eq_some_of_filter_eq_some found)
  simpa using member

/-- A reference resolves only through a unique registered loan and origin,
its unique live parent ticket, and the unique ordered location in the history.
Block names denote allocation identities rather than recyclable addresses. -/
def World.read (world : World) (origin : Origin) (ref : LoanRef) : Option Receipt :=
  (world.historicalReceipt origin).filter fun receipt =>
    match uniqueMatch world.loans (fun loan => loan.ref.serial == ref.serial), world.owner ref.ticket with
    | some loan, some share =>
      loan.ref == ref && loan.origin == origin && receipt.location.block == share.block
    | _, _ => false

private theorem owner_withoutTicket (world : World) {retired kept : Ticket}
    (distinct : kept ≠ retired) :
    (world.withoutTicket retired).owner kept = world.owner kept := by
  have filtered : ((world.owners.filter fun share => share.ticket != retired).filter
      fun share => share.ticket == kept) = world.owners.filter (fun share => share.ticket == kept) := by
    rw [List.filter_filter]
    congr 1
    funext share
    by_cases same : share.ticket = kept
    · simp [same, distinct]
    · simp [same]
  simp only [World.withoutTicket, World.owner, uniqueMatch, filtered]

private theorem owner_retired (world : World) (ticket : Ticket) :
    (world.withoutTicket ticket).owner ticket = none := by
  have filtered : ((world.owners.filter fun share => share.ticket != ticket).filter
      fun share => share.ticket == ticket) = [] := by
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro share _
    by_cases same : share.ticket = ticket <;> simp [same]
  simp only [World.withoutTicket, World.owner, uniqueMatch, filtered]

private theorem read_withoutTicket (world : World) (origin : Origin) (ref : LoanRef)
    {retired : Ticket} (distinct : ref.ticket ≠ retired) :
    (world.withoutTicket retired).read origin ref = world.read origin ref := by
  unfold World.read
  rw [owner_withoutTicket world distinct]
  rfl

private def World.appendRow (world : World) (row : Receipt) : World :=
  { world with history := world.history ++ [row] }

private theorem append_keeps_historical (world : World) (row : Receipt) {origin : Origin}
    (otherOrigin : row.origin ≠ origin)
    (unusedLocation : ∀ previous ∈ world.history, previous.location ≠ row.location) :
    (world.appendRow row).historicalReceipt origin = world.historicalReceipt origin := by
  have matchKept : uniqueMatch (world.history ++ [row]) (fun receipt => receipt.origin == origin) =
      uniqueMatch world.history (fun receipt => receipt.origin == origin) := by
    simp [uniqueMatch, List.filter_append, otherOrigin]
  unfold World.historicalReceipt
  change (uniqueMatch (world.history ++ [row]) _).filter _ = _
  rw [matchKept]
  cases matched : uniqueMatch world.history (fun receipt => receipt.origin == origin) with
  | none => rfl
  | some old =>
    have otherLocation := (unusedLocation old (uniqueMatch_member matched).1).symm
    simp [World.appendRow, Option.filter_some, List.filter_append, otherLocation]

private theorem append_fresh_historical (world : World) (row : Receipt)
    (unusedOrigin : ∀ previous ∈ world.history, previous.origin ≠ row.origin)
    (unusedLocation : ∀ previous ∈ world.history, previous.location ≠ row.location) :
    (world.appendRow row).historicalReceipt row.origin = some row := by
  have noOrigin : world.history.filter (fun previous => previous.origin == row.origin) = [] :=
    List.filter_eq_nil_iff.mpr (fun previous member => by simp [unusedOrigin previous member])
  have noLocation : world.history.filter (fun previous => previous.location == row.location) = [] :=
    List.filter_eq_nil_iff.mpr (fun previous member => by simp [unusedLocation previous member])
  simp [World.historicalReceipt, World.appendRow, uniqueMatch, List.filter_append, noOrigin, noLocation]

private theorem read_without_registered_origin (world : World) (origin : Origin) (ref : LoanRef)
    (unusedByLoans : ∀ loan ∈ world.loans, loan.origin ≠ origin) :
    world.read origin ref = none := by
  cases matched : uniqueMatch world.loans (fun loan => loan.ref.serial == ref.serial) with
  | none => simp [World.read, matched]
  | some loan =>
    have mismatch := unusedByLoans loan (uniqueMatch_member matched).1
    cases owned : world.owner ref.ticket with
    | none => simp [World.read, matched, owned]
    | some share => simp [World.read, matched, owned, mismatch]

private def World.mergeHistoryRow (world : World) (row : Receipt) : Option World :=
  if world.historicalReceipt row.origin = some row then
    some world
  else if (world.history.any fun previous => previous.origin == row.origin || previous.location == row.location) =
      false ∧ (world.loans.any fun loan => loan.origin == row.origin) = false then
    some (world.appendRow row)
  else
    none

/-- Append compatible rows to an unambiguous history in order. An exact
resident row is reused. An origin with a registered loan requires its row
to be in the history already. New rows are initialized before their first
loan is registered. This rule can reject an origin with a dormant loan. -/
def World.extendHistory (world : World) (rows : List Receipt) : Option World :=
  if (world.history.map Receipt.origin).Nodup ∧ (world.history.map Receipt.location).Nodup then
    rows.foldlM World.mergeHistoryRow world
  else
    none

/-- A history extension retains the registry and lookup behavior. Every
successful previous historical lookup keeps its row, including rows with
no current loan. -/
structure World.ExtendsHistory (before after : World) : Prop where
  owners : after.owners = before.owners
  loans : after.loans = before.loans
  historyPrefix : ∃ added, after.history = before.history ++ added
  readEq : ∀ origin ref, after.read origin ref = before.read origin ref
  previous : ∀ origin receipt, before.historicalReceipt origin = some receipt →
    after.historicalReceipt origin = some receipt

private theorem history_refl (world : World) : World.ExtendsHistory world world :=
  ⟨rfl, rfl, ⟨[], by simp⟩, fun _ _ => rfl, fun _ _ previous => previous⟩

private theorem history_trans {before middle after : World}
    (left : World.ExtendsHistory before middle) (right : World.ExtendsHistory middle after) :
    World.ExtendsHistory before after := by
  obtain ⟨leftRows, leftPrefix⟩ := left.historyPrefix
  obtain ⟨rightRows, rightPrefix⟩ := right.historyPrefix
  exact ⟨right.owners.trans left.owners, right.loans.trans left.loans,
    ⟨leftRows ++ rightRows, by rw [rightPrefix, leftPrefix, List.append_assoc]⟩,
    fun origin ref => (right.readEq origin ref).trans (left.readEq origin ref),
    fun origin receipt previous => right.previous origin receipt (left.previous origin receipt previous)⟩

private theorem append_fresh_extends (world : World) (row : Receipt)
    (unusedOrigin : ∀ previous ∈ world.history, previous.origin ≠ row.origin)
    (unusedLocation : ∀ previous ∈ world.history, previous.location ≠ row.location)
    (unusedByLoans : ∀ loan ∈ world.loans, loan.origin ≠ row.origin) :
    World.ExtendsHistory world (world.appendRow row) := by
  refine ⟨rfl, rfl, ⟨[row], rfl⟩, ?_, ?_⟩
  · intro origin ref
    by_cases otherOrigin : row.origin = origin
    · subst origin
      exact (read_without_registered_origin (world.appendRow row) row.origin ref unusedByLoans).trans
        (read_without_registered_origin world row.origin ref unusedByLoans).symm
    · unfold World.read
      rw [append_keeps_historical world row otherOrigin unusedLocation]
      rfl
  · intro origin previous found
    obtain ⟨member, previousOrigin⟩ := World.historicalReceipt_member found
    have otherOrigin : row.origin ≠ origin := by
      intro equal
      exact unusedOrigin previous member (previousOrigin.trans equal.symm)
    exact (append_keeps_historical world row otherOrigin unusedLocation).trans found

private theorem merge_row_sound {world linked : World} {row : Receipt}
    (merged : world.mergeHistoryRow row = some linked) :
    World.ExtendsHistory world linked ∧ linked.historicalReceipt row.origin = some row := by
  unfold World.mergeHistoryRow at merged
  split at merged
  · rename_i resident
    cases merged
    exact ⟨history_refl world, resident⟩
  · split at merged
    · rename_i fresh
      cases merged
      have freeKeys := List.any_eq_false.mp fresh.1
      have freeLoans : ∀ loan ∈ world.loans, loan.origin ≠ row.origin := by
        simpa using fresh.2
      have distinct (previous : Receipt) (member : previous ∈ world.history) :
          previous.origin ≠ row.origin ∧ previous.location ≠ row.location := by
        simpa using freeKeys previous member
      have freshOrigin := fun previous member => (distinct previous member).1
      have freshLocation := fun previous member => (distinct previous member).2
      exact ⟨append_fresh_extends world row freshOrigin freshLocation freeLoans,
        append_fresh_historical world row freshOrigin freshLocation⟩
    · cases merged

private theorem merge_history_sound (rows : List Receipt) {world linked : World}
    (merged : rows.foldlM World.mergeHistoryRow world = some linked) :
    World.ExtendsHistory world linked ∧
      ∀ row ∈ rows, linked.historicalReceipt row.origin = some row := by
  induction rows generalizing world with
  | nil =>
    cases merged
    exact ⟨history_refl linked, fun _ member => (List.not_mem_nil member).elim⟩
  | cons row rest ih =>
    simp only [List.foldlM_cons] at merged
    cases stepped : world.mergeHistoryRow row with
    | none => simp [stepped] at merged
    | some next =>
      have ran : rest.foldlM World.mergeHistoryRow next = some linked := by
        simpa [stepped] using merged
      obtain ⟨first, resident⟩ := merge_row_sound stepped
      obtain ⟨continued, following⟩ := ih ran
      refine ⟨history_trans first continued, ?_⟩
      intro requested member
      rcases List.mem_cons.mp member with same | later
      · subst requested
        exact continued.previous row.origin row resident
      · exact following requested later

/-- Accepted incremental history linking preserves every previous model
read, including failed reads, and realizes every incoming row exactly. -/
theorem World.extendHistory_sound {world linked : World} {rows : List Receipt}
    (linkedHistory : world.extendHistory rows = some linked) :
    World.ExtendsHistory world linked ∧
      ∀ row ∈ rows, linked.historicalReceipt row.origin = some row := by
  unfold World.extendHistory at linkedHistory
  split at linkedHistory
  · exact merge_history_sound rows linkedHistory
  · cases linkedHistory

inductive Protocol where
  | scalar
  | original
  | child (next : Protocol)

/-- Each representation has a fixed public protocol. A retained loan can be
present in the environment even when no method queries that loan. -/
private inductive Representation : Protocol → Type where
  | copied (bit : Bool) : Representation .scalar
  | borrowed (ref : LoanRef) : Representation .scalar
  | original (ref : LoanRef) : Representation .original
  | child {next : Protocol} (bit : Bool) (body : Representation next) :
      Representation (.child next)
  | pinned {protocol : Protocol} (ref : LoanRef) (body : Representation protocol) :
      Representation protocol

inductive Query where
  | get
  | origin
  | original
  | child (next : Query)
  deriving DecidableEq

inductive Answer where
  | bit (value : Bool)
  | origin (value : Origin)
  | original (origin : Origin) (location : Location)
  deriving DecidableEq

private def Representation.support {protocol : Protocol} (rep : Representation protocol) :
    List Ticket :=
  match rep with
  | .copied _ => []
  | .borrowed ref | .original ref => [ref.ticket]
  | .child _ body => body.support
  | .pinned ref body => ref.ticket :: body.support

/-- Observation resolves a loan through the registry. It does not consult the
support checker. Pinned capture contributes to support even when ignored here. -/
private def Representation.observe {protocol : Protocol} (rep : Representation protocol)
    (world : World) (origin : Origin) (query : Query) : Option Answer :=
  match rep with
  | .copied bit =>
    match query with
    | .get => some (.bit bit)
    | .origin => some (.origin origin)
    | _ => none
  | .borrowed ref =>
    match query with
    | .get => (world.read origin ref).map fun receipt => .bit receipt.bit
    | .origin => some (.origin origin)
    | _ => none
  | .original ref =>
    match query with
    | .get => (world.read origin ref).map fun receipt => .bit receipt.bit
    | .original => (world.read origin ref).map fun receipt => .original origin receipt.location
    | .origin => some (.origin origin)
    | _ => none
  | .child bit body =>
    match query with
    | .get => some (.bit bit)
    | .origin => some (.origin origin)
    | .child later => body.observe world origin later
    | _ => none
  | .pinned _ body => body.observe world origin query

/-- The interface exposes a nominal label and hides the representation.
Builders describe model layouts. Clients of an interaction query or export
only the packages in the modeled state. The linker supplies the provenance
of the history and any packaged payload whose origin matters. -/
structure Package where
  private mk ::
  origin : Origin
  protocol : Protocol
  private representation : Representation protocol

namespace Package

/-- Attach supplied scalar data to a nominal label. To obtain a scalar
from a registered loan, use `copyFrom`. -/
def copied (origin : Origin) (bit : Bool) : Package :=
  ⟨origin, .scalar, .copied bit⟩

/-- Describe a getter whose load uses the supplied model loan reference. -/
def borrowed (origin : Origin) (ref : LoanRef) : Package :=
  ⟨origin, .scalar, .borrowed ref⟩

/-- Describe a slot interface. Its original query resolves through a
matching live registration in the supplied model world. -/
def original (origin : Origin) (ref : LoanRef) : Package :=
  ⟨origin, .original, .original ref⟩

def child (bit : Bool) (body : Package) : Package :=
  ⟨body.origin, .child body.protocol, .child bit body.representation⟩

def pinned (ref : LoanRef) (body : Package) : Package :=
  ⟨body.origin, body.protocol, .pinned ref body.representation⟩

def copyFrom (world : World) (origin : Origin) (ref : LoanRef) : Option Package :=
  (world.read origin ref).map fun receipt => copied origin receipt.bit

def support (package : Package) : List Ticket :=
  package.representation.support

def observe (world : World) (package : Package) (query : Query) : Option Answer :=
  package.representation.observe world package.origin query

private def openRepresentation {protocol : Protocol} (origin : Origin)
    (rep : Representation protocol) : Option Package :=
  match rep with
  | .child _ body => some ⟨origin, _, body⟩
  | .pinned _ body => openRepresentation origin body
  | _ => none

/-- A child becomes a separately held package with the same nominal origin.
The parent stays in the ledger with its own support. -/
def openChild (package : Package) : Option Package :=
  openRepresentation package.origin package.representation

private theorem openRepresentation_support {protocol : Protocol} (rep : Representation protocol)
    (origin : Origin) {child : Package} (opened : openRepresentation origin rep = some child) :
    child.support ⊆ rep.support := by
  induction rep with
  | copied | borrowed | original => cases opened
  | child bit body ih =>
    cases opened
    exact fun _ used => used
  | pinned ref body ih =>
    exact fun _ used => List.mem_cons_of_mem _ (ih opened used)

private theorem openChild_support {package child : Package} (opened : package.openChild = some child) :
    child.support ⊆ package.support :=
  openRepresentation_support package.representation package.origin opened

private theorem representation_withoutTicket {protocol : Protocol}
    (rep : Representation protocol) (world : World) (origin : Origin) {ticket : Ticket}
    (independent : ticket ∉ rep.support) (query : Query) :
    rep.observe (world.withoutTicket ticket) origin query = rep.observe world origin query := by
  induction rep generalizing query with
  | copied => rfl
  | borrowed ref =>
    have distinct : ref.ticket ≠ ticket := by
      simpa [Representation.support, ne_comm] using independent
    cases query <;> simp [Representation.observe, read_withoutTicket world origin ref distinct]
  | original ref =>
    have distinct : ref.ticket ≠ ticket := by
      simpa [Representation.support, ne_comm] using independent
    cases query <;> simp [Representation.observe, read_withoutTicket world origin ref distinct]
  | child bit body ih =>
    cases query <;> simp [Representation.observe, ih independent]
  | pinned ref body ih =>
    apply ih _ query
    intro used
    exact independent (List.mem_cons_of_mem _ used)

private theorem representation_same_reads {protocol : Protocol} (rep : Representation protocol)
    {world linked : World} (reads : ∀ origin ref, linked.read origin ref = world.read origin ref)
    (origin : Origin) (query : Query) :
    rep.observe linked origin query = rep.observe world origin query := by
  induction rep generalizing query with
  | copied => rfl
  | borrowed | original => cases query <;> simp [Representation.observe, reads]
  | child bit body ih => cases query <;> simp [Representation.observe, ih]
  | pinned ref body ih => exact ih query

private theorem observe_same_reads {world linked : World}
    (reads : ∀ origin ref, linked.read origin ref = world.read origin ref)
    (package : Package) (query : Query) :
    observe linked package query = observe world package query :=
  representation_same_reads package.representation reads package.origin query

/-- Erasing a ticket excluded by concrete support preserves every query
on this interface, including nested original access and query failure. -/
theorem observe_withoutTicket (world : World) (package : Package) {ticket : Ticket}
    (independent : ticket ∉ package.support) (query : Query) :
    observe (world.withoutTicket ticket) package query = observe world package query :=
  representation_withoutTicket package.representation world package.origin independent query

theorem copyFrom_observe (world : World) (origin : Origin) (ref : LoanRef) :
    (copyFrom world origin ref).bind (fun package => observe world package .get) =
      (world.read origin ref).map (fun receipt => .bit receipt.bit) := by
  unfold copyFrom
  cases world.read origin ref <;> rfl

/-- Actual lookup fixes the copy's origin and bit. The two sealed scalar
representations support identical queries in the world that authorized the
load, including the failure of child and original-slot queries. -/
theorem copyFrom_matches_borrowed {world : World} {origin : Origin} {ref : LoanRef}
    {receipt : Receipt} (loaded : world.read origin ref = some receipt) :
    copyFrom world origin ref = some (copied origin receipt.bit) ∧
    ∀ query : Query, observe world (copied origin receipt.bit) query =
      observe world (borrowed origin ref) query := by
  refine ⟨by simp [copyFrom, loaded], ?_⟩
  intro query
  cases query <;> simp [observe, copied, borrowed, Representation.observe, loaded]

end Package

/-- This local observation holds for any supplied scalar. A native
correspondence must separately establish where the scalar came from. -/
theorem copied_get_after_discharge (world : World) (ticket : Ticket) (origin : Origin) (bit : Bool) :
    Package.observe (world.withoutTicket ticket) (Package.copied origin bit) .get = some (.bit bit) :=
  rfl

structure Export where
  recipient : Recipient
  package : Package

/-- Refusal keeps the same operand and can consume the next delivery from a
finite reply schedule. Exhausting the schedule leaves reply-free refusals. -/
structure Request where
  operand : Package
  denials : List Export

private def Request.support (request : Request) : List Ticket :=
  request.operand.support ++ request.denials.flatMap (fun reply => reply.package.support)

structure Cut where
  pending : Option Request
  saved : List Export
  frame : List Package

def Cut.support (cut : Cut) : List Ticket :=
  cut.pending.toList.flatMap Request.support ++
    (cut.saved.flatMap (fun reply => reply.package.support) ++ cut.frame.flatMap Package.support)

/-- The dispatcher supplies the acting recipient in a trusted script.
The interpreter compares that identifier with the ledger. Authentication of
the acting client belongs to the dispatching environment. -/
inductive Action where
  | deny
  | grant
  | abandon
  | inspectReply (actingRecipient : Recipient) (index : Nat) (query : Query)
  | inspectFrame (index : Nat) (query : Query)
  | exportChild (actingRecipient : Recipient) (index : Nat) (recipient : Recipient)

inductive Event where
  | denial (delivery : Option Recipient)
  | commit (operand : Bool)
  | abandonment
  | childExported (recipient : Recipient)
  | answer (answer : Answer)
  deriving DecidableEq

inductive Terminal where
  | stopped
  | noPending
  | absentRoot
  | wrongRecipient
  | unavailable
  deriving DecidableEq

structure Trace where
  events : List Event
  terminal : Terminal
  deriving DecidableEq

private def Cut.answer (cut : Cut) (world : World) (package : Package) (query : Query) :
    Except Terminal (Cut × Event) :=
  match Package.observe world package query with
  | some answer => .ok (cut, .answer answer)
  | none => .error .unavailable

/-- Grant and abandonment remove only the pending request. Older exports
stay addressable under their ledger recipients. A supplied acting recipient
is the trusted identity used to route a request to a saved export. -/
def Cut.step (cut : Cut) (world : World) (action : Action) : Except Terminal (Cut × Event) :=
  match action with
  | .deny =>
    match cut.pending with
    | none => .error .noPending
    | some request =>
      match request.denials with
      | [] => .ok (cut, .denial none)
      | reply :: rest =>
        .ok ({ cut with pending := some { request with denials := rest }, saved := cut.saved ++ [reply] },
          .denial (some reply.recipient))
  | .grant =>
    match cut.pending with
    | none => .error .noPending
    | some request =>
      match Package.observe world request.operand .get with
      | some (.bit value) => .ok ({ cut with pending := none }, .commit value)
      | _ => .error .unavailable
  | .abandon =>
    match cut.pending with
    | none => .error .noPending
    | some _ => .ok ({ cut with pending := none }, .abandonment)
  | .inspectReply recipient index query =>
    match cut.saved[index]? with
    | none => .error .absentRoot
    | some reply =>
      if reply.recipient = recipient then cut.answer world reply.package query
      else .error .wrongRecipient
  | .inspectFrame index query =>
    match cut.frame[index]? with
    | none => .error .absentRoot
    | some package => cut.answer world package query
  | .exportChild holder index recipient =>
    match cut.saved[index]? with
    | none => .error .absentRoot
    | some reply =>
      if reply.recipient = holder then
        match reply.package.openChild with
        | none => .error .unavailable
        | some child =>
          .ok ({ cut with saved := cut.saved ++ [⟨recipient, child⟩] }, .childExported recipient)
      else
        .error .wrongRecipient

def Cut.play (cut : Cut) (world : World) (actions : List Action) : Trace :=
  match actions with
  | [] => ⟨[], .stopped⟩
  | action :: rest =>
    match cut.step world action with
    | .error error => ⟨[], error⟩
    | .ok (next, event) =>
      let trace := next.play world rest
      ⟨event :: trace.events, trace.terminal⟩

/-- The runtime check covers registered loans separately from representation
support. Even an unenumerated root with a registered loan can veto surrender.
The allocation provider and the destructor are outside this check. -/
def World.surrender (world : World) (ticket : Ticket) (cut : Cut) : Option World :=
  match world.owner ticket with
  | none => none
  | some owner =>
    if owner.holder = .caller ∧
        ticket ∉ cut.support ∧
        !(world.loans.any fun loan => loan.ref.ticket == ticket) then
      some (world.withoutTicket ticket)
    else
      none

private theorem Cut.request_support {cut : Cut} {request : Request}
    (found : cut.pending = some request) {ticket : Ticket} (used : ticket ∈ request.support) :
    ticket ∈ cut.support := by
  apply List.mem_append_left
  have present : request ∈ cut.pending.toList := by simp [found]
  exact List.mem_flatMap_of_mem present used

private theorem Cut.reply_support {cut : Cut} {reply : Export} (saved : reply ∈ cut.saved)
    {ticket : Ticket} (used : ticket ∈ reply.package.support) : ticket ∈ cut.support := by
  apply List.mem_append_right
  exact List.mem_append_left _ (List.mem_flatMap_of_mem (f := fun item => item.package.support) saved used)

private theorem Cut.frame_support {cut : Cut} {package : Package} (framed : package ∈ cut.frame)
    {ticket : Ticket} (used : ticket ∈ package.support) : ticket ∈ cut.support := by
  apply List.mem_append_right
  exact List.mem_append_right _ (List.mem_flatMap_of_mem framed used)

private theorem Cut.step_withoutTicket (cut : Cut) (world : World) {ticket : Ticket}
    (independent : ticket ∉ cut.support) (action : Action) :
    cut.step (world.withoutTicket ticket) action = cut.step world action := by
  cases action with
  | deny | abandon | exportChild => rfl
  | grant =>
    cases found : cut.pending with
    | none => simp [Cut.step, found]
    | some request =>
      have operand : ticket ∉ request.operand.support :=
        fun used => independent (Cut.request_support found (List.mem_append_left _ used))
      simp only [Cut.step, found, Package.observe_withoutTicket world _ operand]
  | inspectReply recipient index query =>
    cases found : cut.saved[index]? with
    | none => simp [Cut.step, found]
    | some reply =>
      have package : ticket ∉ reply.package.support :=
        fun used => independent (Cut.reply_support (List.mem_of_getElem? found) used)
      simp only [Cut.step, found, Cut.answer, Package.observe_withoutTicket world _ package]
  | inspectFrame index query =>
    cases found : cut.frame[index]? with
    | none => simp [Cut.step, found]
    | some package =>
      have root : ticket ∉ package.support :=
        fun used => independent (Cut.frame_support (List.mem_of_getElem? found) used)
      simp only [Cut.step, found, Cut.answer, Package.observe_withoutTicket world _ root]

private theorem Cut.pending_removed (cut : Cut) {ticket : Ticket}
    (independent : ticket ∉ cut.support) :
    ticket ∉ ({cut with pending := none} : Cut).support := by
  intro used
  apply independent
  apply List.mem_append_right
  simpa only [Cut.support, Option.toList_none, List.flatMap_nil, List.nil_append] using used

private theorem Cut.reply_delivered {cut : Cut} {request : Request} {reply : Export}
    {rest : List Export} (found : cut.pending = some request)
    (scheduled : request.denials = reply :: rest) {ticket : Ticket}
    (independent : ticket ∉ cut.support) :
    ticket ∉ (Cut.mk (some { request with denials := rest }) (cut.saved ++ [reply]) cut.frame).support := by
  have requestIndependent : ticket ∉ request.support :=
    fun used => independent (Cut.request_support found used)
  have previous : ticket ∉ cut.saved.flatMap (fun reply => reply.package.support) :=
    fun used => independent (List.mem_append_right _ (List.mem_append_left _ used))
  have framed : ticket ∉ cut.frame.flatMap Package.support :=
    fun used => independent (List.mem_append_right _ (List.mem_append_right _ used))
  simp only [Request.support, scheduled, List.flatMap_cons, List.mem_append, not_or] at requestIndependent
  simp only [Cut.support, Request.support, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.flatMap_append, List.mem_append, not_or]
  exact ⟨⟨requestIndependent.1, requestIndependent.2.2⟩, ⟨previous, requestIndependent.2.1⟩, framed⟩

private theorem Cut.answer_support (cut : Cut) (world : World) (package : Package)
    (query : Query) {next : Cut} {event : Event}
    (stepped : cut.answer world package query = .ok (next, event)) {ticket : Ticket}
    (independent : ticket ∉ cut.support) : ticket ∉ next.support := by
  unfold Cut.answer at stepped
  split at stepped
  · cases stepped
    exact independent
  · cases stepped

private theorem Cut.child_delivered {cut : Cut} {reply : Export} {child : Package}
    (saved : reply ∈ cut.saved) (opened : reply.package.openChild = some child)
    (recipient : Recipient) {ticket : Ticket} (independent : ticket ∉ cut.support) :
    ticket ∉ ({cut with saved := cut.saved ++ [⟨recipient, child⟩]} : Cut).support := by
  have childIndependent : ticket ∉ child.support :=
    fun used => independent (Cut.reply_support saved (Package.openChild_support opened used))
  simp only [Cut.support, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, not_or] at independent ⊢
  exact ⟨independent.1, ⟨independent.2.1, childIndependent⟩, independent.2.2⟩

/-- Public steps publish scheduled replies and children of saved roots,
consume the pending request, or query a root. Old replies stay in the ledger. -/
private theorem Cut.step_independent (cut : Cut) (world : World) (action : Action)
    {next : Cut} {event : Event} (stepped : cut.step world action = .ok (next, event))
    {ticket : Ticket} (independent : ticket ∉ cut.support) : ticket ∉ next.support := by
  cases action with
  | deny =>
    cases found : cut.pending with
    | none => simp [Cut.step, found] at stepped
    | some request =>
      cases scheduled : request.denials with
      | nil =>
        simp only [Cut.step, found, scheduled] at stepped
        cases stepped
        exact independent
      | cons reply rest =>
        simp only [Cut.step, found, scheduled] at stepped
        cases stepped
        exact Cut.reply_delivered found scheduled independent
  | grant =>
    cases found : cut.pending with
    | none => simp [Cut.step, found] at stepped
    | some request =>
      simp only [Cut.step, found] at stepped
      split at stepped
      · cases stepped
        exact cut.pending_removed independent
      · cases stepped
  | abandon =>
    cases found : cut.pending with
    | none => simp [Cut.step, found] at stepped
    | some request =>
      simp only [Cut.step, found] at stepped
      cases stepped
      exact cut.pending_removed independent
  | inspectReply recipient index query =>
    cases found : cut.saved[index]? with
    | none => simp [Cut.step, found] at stepped
    | some reply =>
      by_cases ownsReply : reply.recipient = recipient
      · simp only [Cut.step, found, ownsReply, if_true] at stepped
        exact cut.answer_support world _ _ stepped independent
      · simp [Cut.step, found, ownsReply] at stepped
  | inspectFrame index query =>
    cases found : cut.frame[index]? with
    | none => simp [Cut.step, found] at stepped
    | some package =>
      simp only [Cut.step, found] at stepped
      exact cut.answer_support world _ _ stepped independent
  | exportChild holder index recipient =>
    cases found : cut.saved[index]? with
    | none => simp [Cut.step, found] at stepped
    | some reply =>
      by_cases ownsReply : reply.recipient = holder
      · cases opened : reply.package.openChild with
        | none => simp [Cut.step, found, ownsReply, opened] at stepped
        | some child =>
          simp only [Cut.step, found, ownsReply, if_true, opened] at stepped
          cases stepped
          exact Cut.child_delivered (List.mem_of_getElem? found) opened recipient independent
      · simp [Cut.step, found, ownsReply] at stepped

/-- With the same supplied denial, grant and observation actions, deleting an
independent ticket preserves the entire observed prefix and terminal result.
Taking more steps cannot expose a reply or child with support missed at the cut. -/
theorem Cut.play_withoutTicket (cut : Cut) (world : World) {ticket : Ticket}
    (independent : ticket ∉ cut.support) (actions : List Action) :
    cut.play (world.withoutTicket ticket) actions = cut.play world actions := by
  induction actions generalizing cut with
  | nil => rfl
  | cons action rest ih =>
    simp only [Cut.play, cut.step_withoutTicket world independent action]
    cases stepped : cut.step world action with
    | error => rfl
    | ok result =>
      obtain ⟨next, event⟩ := result
      simp only [ih next (cut.step_independent world action stepped independent)]

private theorem Cut.step_of_same_reads (cut : Cut) {world linked : World}
    (reads : ∀ origin ref, linked.read origin ref = world.read origin ref) (action : Action) :
    cut.step linked action = cut.step world action := by
  cases action with
  | deny | abandon | exportChild => rfl
  | grant => simp only [Cut.step, Package.observe_same_reads reads]
  | inspectReply | inspectFrame =>
    simp only [Cut.step, Cut.answer, Package.observe_same_reads reads]

/-- A held cut has the same behavior in worlds with equal model reads.
The entire finite action script, including failed reads and subsequent
child publications, keeps its trace and terminal outcome. -/
theorem Cut.play_of_same_reads (cut : Cut) {world linked : World}
    (reads : ∀ origin ref, linked.read origin ref = world.read origin ref) (actions : List Action) :
    cut.play linked actions = cut.play world actions := by
  induction actions generalizing cut with
  | nil => rfl
  | cons action rest ih =>
    simp only [Cut.play, cut.step_of_same_reads reads action]
    cases cut.step world action with
    | error => rfl
    | ok result =>
      obtain ⟨next, event⟩ := result
      simp only [ih]

private theorem World.surrender_facts {world detached : World} {ticket : Ticket} {cut : Cut}
    (checked : world.surrender ticket cut = some detached) :
    detached = world.withoutTicket ticket ∧ ticket ∉ cut.support := by
  unfold World.surrender at checked
  cases found : world.owner ticket with
  | none => simp [found] at checked
  | some owner =>
    simp only [found] at checked
    split at checked
    · rename_i permitted
      cases checked
      exact ⟨rfl, permitted.2.1⟩
    · cases checked

/-- A successful registered-loan read after surrender resolves to a row
in the pre-surrender history. The surrender step changes ticket ownership. -/
theorem World.surrender_read_matches_history {world detached : World} {ticket : Ticket}
    {cut : Cut} (checked : world.surrender ticket cut = some detached)
    {origin : Origin} {ref : LoanRef} {receipt : Receipt}
    (loaded : detached.read origin ref = some receipt) :
    world.historicalReceipt origin = some receipt := by
  rw [(World.surrender_facts checked).1] at loaded
  exact Option.eq_some_of_filter_eq_some loaded

/-- Every actual entry for an independent ticket survives, including
entries for the same block and entries with ambiguous lookup keys. -/
theorem World.surrender_preserves_owner {world detached : World} {ticket : Ticket} {cut : Cut}
    (checked : world.surrender ticket cut = some detached) {owner : Share}
    (registered : owner ∈ world.owners) (distinct : owner.ticket ≠ ticket) :
    owner ∈ detached.owners ∧ detached.retains owner.block = true := by
  rw [(World.surrender_facts checked).1]
  have kept : owner ∈ (world.withoutTicket ticket).owners := by
    simp [World.withoutTicket, registered, distinct]
  exact ⟨kept, List.any_eq_true.mpr ⟨owner, kept, by simp⟩⟩

/-- Surrender retires exactly the checked ticket. Independent owners remain,
and all finite interactions with this cut and its frame have the same trace.
Whether the provider reclaims backing requires additional evidence. -/
theorem World.surrender_sound {world detached : World} {ticket : Ticket} {cut : Cut}
    (checked : world.surrender ticket cut = some detached) :
    detached.owner ticket = none ∧
      (∀ kept : Ticket, kept ≠ ticket → detached.owner kept = world.owner kept) ∧
      ∀ actions : List Action, cut.play detached actions = cut.play world actions := by
  obtain ⟨rfl, support⟩ := World.surrender_facts checked
  exact ⟨owner_retired world ticket, fun _ distinct => owner_withoutTicket world distinct,
    cut.play_withoutTicket world support⟩

/-- Install a designated root at public frame slot zero. Earlier frame roots
remain observable after shifting their indices by one. -/
def Cut.withFrameRoot (cut : Cut) (root : Package) : Cut :=
  { cut with frame := root :: cut.frame }

private def Cut.stepWithFrameRoot (cut : Cut) (world : World) (root : Package) (action : Action) :
    Except Terminal (Cut × Event) :=
  match action with
  | .inspectFrame 0 query => cut.answer world root query
  | .inspectFrame (index + 1) query => cut.step world (.inspectFrame index query)
  | other => cut.step world other

private theorem Cut.frame_step (cut : Cut) (world : World) (root : Package) (action : Action) :
    (cut.withFrameRoot root).step world action =
      (cut.stepWithFrameRoot world root action).map (fun (next, event) =>
        (next.withFrameRoot root, event)) := by
  cases action with
  | deny =>
    cases pending : cut.pending with
    | none => simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, pending, Except.map]
    | some request =>
      cases scheduled : request.denials <;>
        simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, pending, scheduled, Except.map]
  | grant =>
    cases pending : cut.pending with
    | none => simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, pending, Except.map]
    | some request =>
      cases observed : Package.observe world request.operand .get with
      | none => simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, pending, observed, Except.map]
      | some answer =>
        cases answer <;>
          simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, pending, observed, Except.map]
  | abandon =>
    cases pending : cut.pending <;>
      simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, pending, Except.map]
  | inspectReply recipient index query =>
    cases found : cut.saved[index]? with
    | none => simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, Except.map]
    | some reply =>
      by_cases ownsReply : reply.recipient = recipient
      · cases observed : Package.observe world reply.package query <;>
          simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, ownsReply, Cut.answer,
            observed, Except.map]
      · simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, ownsReply, Except.map]
  | inspectFrame index query =>
    cases index with
    | zero =>
      cases observed : Package.observe world root query <;>
        simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, Cut.answer, observed, Except.map]
    | succ index =>
      cases found : cut.frame[index]? with
      | none => simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, Except.map]
      | some frame =>
        cases observed : Package.observe world frame query <;>
          simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, Cut.answer, observed, Except.map]
  | exportChild holder index recipient =>
    cases found : cut.saved[index]? with
    | none => simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, Except.map]
    | some reply =>
      by_cases ownsReply : reply.recipient = holder
      · cases opened : reply.package.openChild <;>
          simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, ownsReply, opened, Except.map]
      · simp [Cut.stepWithFrameRoot, Cut.step, Cut.withFrameRoot, found, ownsReply, Except.map]

private theorem Cut.play_frame_agrees (cut : Cut) (world : World) {left right : Package}
    (answers : ∀ query : Query, Package.observe world left query = Package.observe world right query)
    (actions : List Action) :
    (cut.withFrameRoot left).play world actions = (cut.withFrameRoot right).play world actions := by
  induction actions generalizing cut with
  | nil => rfl
  | cons action rest ih =>
    have same : cut.stepWithFrameRoot world left action = cut.stepWithFrameRoot world right action := by
      cases action with
      | inspectFrame index query =>
        cases index with
        | zero => simp only [Cut.stepWithFrameRoot, Cut.answer, answers]
        | succ => rfl
      | _ => rfl
    simp only [Cut.play, cut.frame_step world left, cut.frame_step world right, same]
    cases cut.stepWithFrameRoot world right action with
    | error => rfl
    | ok result =>
      obtain ⟨next, event⟩ := result
      simp only [Except.map, ih]

private theorem World.surrender_with_support {world detached : World} {ticket : Ticket}
    {cut replacement : Cut} (checked : world.surrender ticket cut = some detached)
    (independent : ticket ∉ replacement.support) :
    world.surrender ticket replacement = some detached := by
  unfold World.surrender at checked ⊢
  cases found : world.owner ticket with
  | none => simp [found] at checked
  | some owner =>
    simp only [found] at checked
    split at checked
    · rename_i permitted
      simp only [permitted.1, independent, permitted.2.2]
      exact checked
    · cases checked

/-- Replace one sealed scalar in the frame with the eager copy of its actual
registered receipt. A successful surrender under the borrowed layout proves
the loan's independence and admits the same surrender under the copy. Every
public query and every finite interaction in the remaining cut agree after
surrender. The context may grant, deny, abandon and export its saved children.
This is a replacement law for one scalar slot in the model. -/
theorem Cut.replace_borrowed_frame (cut : Cut) {world detached : World} {ticket : Ticket}
    {origin : Origin} {ref : LoanRef} {receipt : Receipt}
    (loaded : world.read origin ref = some receipt)
    (checked : world.surrender ticket (cut.withFrameRoot (Package.borrowed origin ref)) =
      some detached) :
    let copy := Package.copied origin receipt.bit
    let borrowed := Package.borrowed origin ref
    Package.copyFrom world origin ref = some copy ∧
    world.surrender ticket (cut.withFrameRoot copy) = some detached ∧
    (∀ query : Query, Package.observe detached copy query = Package.observe detached borrowed query) ∧
    ∀ actions : List Action,
      (cut.withFrameRoot copy).play detached actions = (cut.withFrameRoot borrowed).play detached actions := by
  dsimp only
  obtain ⟨projected, independent⟩ := World.surrender_facts checked
  have otherTicket : ref.ticket ≠ ticket := by
    intro equal
    apply independent
    apply Cut.frame_support (package := Package.borrowed origin ref) (by simp [Cut.withFrameRoot])
    simp [Package.support, Package.borrowed, Representation.support, equal]
  have loadedAfter : detached.read origin ref = some receipt := by
    rw [projected, read_withoutTicket world origin ref otherTicket, loaded]
  have copySafe : ticket ∉ (cut.withFrameRoot (Package.copied origin receipt.bit)).support := by
    simp only [Cut.withFrameRoot, Cut.support, List.flatMap_cons, List.mem_append, not_or,
      Package.support, Package.borrowed, Package.copied, Representation.support, List.nil_append]
      at independent ⊢
    exact ⟨independent.1, independent.2.1, independent.2.2.2⟩
  have answers := (Package.copyFrom_matches_borrowed loadedAfter).2
  exact ⟨(Package.copyFrom_matches_borrowed loaded).1,
    World.surrender_with_support checked copySafe, answers, cut.play_frame_agrees detached answers⟩

end Minerva.Experiments.FutureEvidence.ReceiptShareDischarge

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Package.observe_withoutTicket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Package.observe_withoutTicket

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Package.copyFrom_observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Package.copyFrom_observe

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.copied_get_after_discharge' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.copied_get_after_discharge

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Cut.play_withoutTicket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Cut.play_withoutTicket

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.surrender_preserves_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.surrender_preserves_owner

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.surrender_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.surrender_sound

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Package.copyFrom_matches_borrowed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Package.copyFrom_matches_borrowed

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Cut.replace_borrowed_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Cut.replace_borrowed_frame

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.surrender_read_matches_history' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.surrender_read_matches_history

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.historicalReceipt_member' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.historicalReceipt_member

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.extendHistory_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.World.extendHistory_sound

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Cut.play_of_same_reads' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptShareDischarge.Cut.play_of_same_reads
