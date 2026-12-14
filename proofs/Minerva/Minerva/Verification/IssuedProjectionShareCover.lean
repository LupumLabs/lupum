import Minerva.Experiments.FutureEvidence.ReceiptShareDischarge
import Minerva.Transition.ObservationCover
import Minerva.Verification.IssuedProjectionLifetime

/-! A last-read cover and a symbolic share discharge use the same
authenticated Short receipt field. -/

namespace Minerva.Verification.IssuedProjectionShareCover

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Transition.ObservationCoding
open Minerva.Transition.ObservationCover
open Minerva.Verification.IssuedProjection
open Minerva.Verification.IssuedProjectionLifetime
open Minerva.Verification.IssuedProjectionSpace
open Minerva.Verification.Vave.ReceiptIndexedBind

private def denyRow (capture : Bool) : TransitionRow (Bool × Bool) (Option Bool) (Bool × Bool) :=
  ⟨(false, capture), none, (false, capture)⟩

private def enterRow (capture : Bool) : TransitionRow (Bool × Bool) (Option Bool) (Bool × Bool) :=
  ⟨(false, capture), some (!capture), (true, capture)⟩

private def pendingQuery (capture : Bool) (endpoint : Origin.Endpoint) :
    ObservationRow (Bool × Bool) (Option Bool) Origin.Endpoint Bool :=
  ⟨(false, capture), some (!capture), endpoint, endpoint.shortBit capture⟩

private def enteredQuery (capture : Bool) (endpoint : Origin.Endpoint) :
    ObservationRow (Bool × Bool) (Option Bool) Origin.Endpoint Bool :=
  ⟨(true, capture), none, endpoint, endpoint.shortBit capture⟩

private def model : Lifecycle Bool Bool Unit (Option Bool) Origin.Endpoint Bool (Option Bool) where
  starts := [false, true].map fun capture => ((), false, capture)
  steps := [false, true].flatMap fun capture => [denyRow capture, enterRow capture]
  queries := [false, true].flatMap fun capture =>
    [Origin.Endpoint.first, .last].flatMap fun endpoint =>
      [pendingQuery capture endpoint, enteredQuery capture endpoint]

/-- A single pending symbol suffices. The entry label delivers the final
pending operand. The entered query uses the retained symbol and selector. -/
def handoffMachine : Machine Bool Unit (Option Bool) Origin.Endpoint Bool (Option Bool) Bool where
  issue := fun () => some false
  update := fun (entered, _) input =>
    if entered then none else match input with
    | none => some false
    | some operand => some (!operand)
  query := fun (entered, saved) side endpoint =>
    if entered then some (endpoint.shortBit saved)
    else (side.map Bool.not).map endpoint.shortBit

private def member (cut : Bool × Bool) (symbol : Bool) : Prop :=
  symbol = if cut.1 then cut.2 else false

private theorem handoffCover : ClosedCover model handoffMachine member := by
  constructor
  · intro initial cut hstart
    obtain ⟨_, _, hstart⟩ := List.mem_map.mp hstart
    cases hstart
    exact ⟨false, rfl, rfl⟩
  · intro row supported symbol _
    obtain ⟨capture, _, rows⟩ := List.mem_flatMap.mp supported
    simp only [List.mem_cons, List.not_mem_nil, or_false] at rows
    rcases rows with rfl | rfl
    · exact ⟨false, rfl, rfl⟩
    · exact ⟨capture, by simp [handoffMachine, enterRow], rfl⟩
  · intro row supported symbol contained
    obtain ⟨capture, _, rows⟩ := List.mem_flatMap.mp supported
    obtain ⟨endpoint, _, rows⟩ := List.mem_flatMap.mp rows
    simp only [List.mem_cons, List.not_mem_nil, or_false] at rows
    rcases rows with rfl | rfl
    · simp [handoffMachine, pendingQuery]
    · simpa [handoffMachine, enteredQuery] using congrArg
        (fun value => some (endpoint.shortBit value)) contained

private theorem modelPath (capture : Bool) (retries : Nat) :
    model.Path (false, capture)
      (List.replicate retries (false, none) ++ [(false, some (!capture))]) (true, capture) := by
  have index : capture ∈ [false, true] := by cases capture <;> decide
  have deny : denyRow capture ∈ model.steps := List.mem_flatMap.mpr ⟨capture, index, by simp⟩
  have enter : enterRow capture ∈ model.steps := List.mem_flatMap.mpr ⟨capture, index, by simp⟩
  induction retries with
  | zero => exact .cons enter (.nil _)
  | succ count ih => exact .cons deny ih

/-- Every supported retry prefix and the actual last-read operand lead to the
retained symbol, which answers both endpoints at the entered cut. -/
theorem cover_answers_after_retries {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (retries : Nat) :
    handoffMachine.run () (List.replicate retries (false, none) ++ [(false, shortPendingOperand run)]) =
      some capture ∧
    ∀ endpoint : Origin.Endpoint,
      handoffMachine.query (true, capture) none endpoint = some (endpoint.shortBit capture) := by
  have index : capture ∈ [false, true] := by cases capture <;> decide
  have start : ((), false, capture) ∈ model.starts := List.mem_map.mpr ⟨capture, index, rfl⟩
  rw [pending_operand_eq run]
  obtain ⟨symbol, ran, assigned, answers⟩ := handoffCover.run_answers start (modelPath capture retries)
  change symbol = capture at assigned
  subst symbol
  refine ⟨ran, ?_⟩
  intro endpoint
  have query : enteredQuery capture endpoint ∈ model.queries :=
    List.mem_flatMap.mpr ⟨capture, index, List.mem_flatMap.mpr
      ⟨endpoint, by cases endpoint <;> decide, by simp⟩⟩
  exact answers _ query rfl

/-- Project the source producer's nominal invocation and slot. The
invocation is a caller-supplied ghost name. A physical interpretation depends
on the linker assigning distinct names to actual journals and populating the
projection history from those reached executions. -/
def issuedOrigin {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) : ReceiptShareDischarge.Origin :=
  ⟨run.producer.anchor.invocation, run.producer.anchor.slot⟩

/-- Put the supplied scalar and label in frame slot zero. Other frame
roots have their own representation and provenance. -/
def copiedCut (origin : ReceiptShareDischarge.Origin) (copied : Bool)
    (frame : List ReceiptShareDischarge.Package) : ReceiptShareDischarge.Cut :=
  ⟨none, [], ReceiptShareDischarge.Package.copied origin copied :: frame⟩

/-- Materialize frame slot zero using the checked pending operand and
nominal producer label of the reached run. -/
def copiedCutFromPending {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation)
    (frame : List ReceiptShareDischarge.Package) : Option ReceiptShareDischarge.Cut :=
  (shortPendingOperand run).map fun operand => copiedCut (issuedOrigin run) (!operand) frame

/-- Match a local symbolic row to this reached run. The retiring caller
ticket owns the block of the unique row at its nominal origin. The row's bit
matches the authenticated native getter. Identifying that row with a
particular actual occurrence requires a trusted journal link. Surrender
operates on the symbolic registry. -/
def surrenderIssued {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (frame : List ReceiptShareDischarge.Package)
    (world : ReceiptShareDischarge.World) (ticket : ReceiptShareDischarge.Ticket) :
    Option ReceiptShareDischarge.World :=
  match world.owner ticket, world.historicalReceipt (issuedOrigin run),
      get_record run.native.value (fieldIndex .first) with
  | some owner, some receipt, .ok (some bit) =>
    if owner.holder = .caller ∧ owner.block = receipt.location.block ∧ receipt.bit = bit then
      (copiedCutFromPending run frame).bind (world.surrender ticket)
    else
      none
  | _, _, _ => none

private theorem issued_first_field {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) :
    get_record run.native.value (fieldIndex .first) = ok (some capture) :=
  (run.getter .first).2.trans (congrArg (fun bit => ok (some bit)) run.projections.1)

private theorem copied_cut {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (frame : List ReceiptShareDischarge.Package) :
    copiedCutFromPending run frame = some (copiedCut (issuedOrigin run) capture frame) := by
  simp [copiedCutFromPending, pending_operand_eq run]

private theorem surrenderIssued_facts
    {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (frame : List ReceiptShareDischarge.Package)
    {world detached : ReceiptShareDischarge.World} {ticket : ReceiptShareDischarge.Ticket}
    (checked : surrenderIssued run frame world ticket = some detached) :
      ∃ (owner : ReceiptShareDischarge.Share) (receipt : ReceiptShareDischarge.Receipt),
        world.owner ticket = some owner ∧ owner.holder = .caller ∧
        world.historicalReceipt (issuedOrigin run) = some receipt ∧
        owner.block = receipt.location.block ∧ receipt.bit = capture ∧
        world.surrender ticket (copiedCut (issuedOrigin run) capture frame) = some detached := by
  have firstField := issued_first_field run
  have copied := copied_cut run frame
  cases owns : world.owner ticket with
  | none => simp [surrenderIssued, owns] at checked
  | some owner =>
    cases history : world.historicalReceipt (issuedOrigin run) with
    | none => simp [surrenderIssued, owns, history] at checked
    | some receipt =>
      simp only [surrenderIssued, owns, history, firstField, copied, Option.bind_some] at checked
      split at checked
      · rename_i agrees
        exact ⟨owner, receipt, rfl, agrees.1, rfl, agrees.2.1, agrees.2.2, checked⟩
      · cases checked

/-- The reached Short run supplies the lawful entry label and the native
first field. Surrender checks the matching symbolic row at the nominal label.
The designated frame slot zero and successful registered-loan `World.read`
lookups at that label agree with the native field. Other copied frame roots
carry their own payloads. All modeled traces of the supplied cut are preserved. -/
theorem actual_short_cover_discharge {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation)
    (frame : List ReceiptShareDischarge.Package)
    {world detached : ReceiptShareDischarge.World} {ticket : ReceiptShareDischarge.Ticket}
    (checked : surrenderIssued run frame world ticket = some detached) :
    let cut := copiedCut (issuedOrigin run) capture frame
    let native := run.native
    copiedCutFromPending run frame = some cut ∧
    ReceiptEndpointReplay.resumeAfterDenials Examples.invoker Examples.small Examples.large 2
      native.paused native.middle () = ok (some
        ([(native.paused, native.middle, ()), (native.paused, native.middle, ())],
          (.Stopped native.execution, native.after, ()))) ∧
    resumeWithLastRead run = ok (some capture, .Stopped run.native.execution, run.native.after, ()) ∧
    (handoffMachine.run () [(false, none), (false, none), (false, shortPendingOperand run)]).bind
      (fun symbol => handoffMachine.query (true, symbol) none .first) = some capture ∧
    Residual.record_for_tail run.native.paused 0#usize = ok (some run.native.value) ∧
    get_record run.native.value (fieldIndex .first) = ok (some capture) ∧
    cut.play detached [.inspectFrame 0 .get] = ⟨[.answer (.bit capture)], .stopped⟩ ∧
    detached.owner ticket = none ∧
    (∀ kept : ReceiptShareDischarge.Ticket, kept ≠ ticket → detached.owner kept = world.owner kept) ∧
    (∀ actions : List ReceiptShareDischarge.Action, cut.play detached actions = cut.play world actions) ∧
    (∃ (owner : ReceiptShareDischarge.Share) (receipt : ReceiptShareDischarge.Receipt),
      world.owner ticket = some owner ∧ owner.holder = .caller ∧
      world.historicalReceipt (issuedOrigin run) = some receipt ∧
      owner.block = receipt.location.block ∧ receipt.bit = capture) ∧
    ∀ (ref : ReceiptShareDischarge.LoanRef) (receipt : ReceiptShareDischarge.Receipt),
      detached.read (issuedOrigin run) ref = some receipt → receipt.bit = capture := by
  have firstField := issued_first_field run
  have copied := copied_cut run frame
  obtain ⟨owner, receipt, owns, caller, history, block, bit, checkedCut⟩ :=
    surrenderIssued_facts run frame checked
  obtain ⟨retired, kept, plays⟩ := ReceiptShareDischarge.World.surrender_sound checkedCut
  have native := actual_short_handoff run
  have covered : handoffMachine.run () [(false, none), (false, none), (false, shortPendingOperand run)] =
      some capture := (cover_answers_after_retries run 2).1
  refine ⟨copied, native.1, native.2.2.1, ?_, (run.getter .first).1,
    firstField, ?_, retired, kept, plays, ⟨owner, receipt, owns, caller, history, block, bit⟩, ?_⟩
  · rw [covered, Option.bind_some]
    exact (cover_answers_after_retries run 2).2 .first
  · rw [plays]
    rfl
  · intro ref observed read
    have recorded := ReceiptShareDischarge.World.surrender_read_matches_history checkedCut read
    have same : observed = receipt := Option.some.inj (recorded.symm.trans history)
    exact (congrArg (fun value : ReceiptShareDischarge.Receipt => value.bit) same).trans bit

/-- An entry supplied by the linker for a reached Short run. The external
occurrence key identifies which activation provided the run. The linker
associates actual journals with entries and supplies their symbolic
locations. The ghost invocation is the assigned journal name. -/
structure JournalOccurrence where
  occurrence : Nat
  selection : Origin.Selection
  capture : Bool
  invocation : Nat
  run : ShortIssuedRun selection capture invocation
  location : ReceiptShareDischarge.Location

private def JournalOccurrence.readReceipt (entry : JournalOccurrence) :
    Option ReceiptShareDischarge.Receipt :=
  match get_record entry.run.native.value (fieldIndex .first) with
  | .ok (some bit) => some ⟨issuedOrigin entry.run, entry.location, bit⟩
  | _ => none

private theorem JournalOccurrence.read_eq (entry : JournalOccurrence) :
    entry.readReceipt = some ⟨issuedOrigin entry.run, entry.location, entry.capture⟩ := by
  rw [JournalOccurrence.readReceipt, issued_first_field entry.run]

/-- Incrementally link the selected Short first-field projections. The
trusted roster supplies the actual executions and locations. Its occurrence
keys, journal names and locations must be distinct. The history check reuses
exact rows and appends fresh ones after the archive. External naming across
calls belongs to the linker. Other slots and frames keep their provenance. -/
def linkShortHistory (world : ReceiptShareDischarge.World) (entries : List JournalOccurrence) :
    Option ReceiptShareDischarge.World :=
  if (entries.map JournalOccurrence.occurrence).Nodup ∧
      (entries.map JournalOccurrence.invocation).Nodup ∧
      (entries.map JournalOccurrence.location).Nodup then
    (entries.mapM JournalOccurrence.readReceipt).bind world.extendHistory
  else
    none

private theorem all_short_rows (entries : List JournalOccurrence) :
    entries.mapM JournalOccurrence.readReceipt = some (entries.filterMap JournalOccurrence.readReceipt) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih => simp [entry.read_eq, ih]

private theorem linkShortHistory_facts {world linked : ReceiptShareDischarge.World}
    {entries : List JournalOccurrence} (assembled : linkShortHistory world entries = some linked) :
    (entries.map JournalOccurrence.invocation).Nodup ∧
      world.extendHistory (entries.filterMap JournalOccurrence.readReceipt) = some linked := by
  unfold linkShortHistory at assembled
  split at assembled
  · rename_i unique
    simp only [all_short_rows, Option.bind_some] at assembled
    exact ⟨unique.2.1, assembled⟩
  · cases assembled

private theorem occurrence_of_name {entries : List JournalOccurrence}
    (names : (entries.map JournalOccurrence.invocation).Nodup) {left right : JournalOccurrence}
    (listedLeft : left ∈ entries) (listedRight : right ∈ entries)
    (sameName : left.invocation = right.invocation) : left = right := by
  induction entries with
  | nil => cases listedLeft
  | cons head rest ih =>
    obtain ⟨excluded, tail⟩ := List.nodup_cons.mp names
    rcases List.mem_cons.mp listedLeft with hom | tailLeft
    · subst left
      rcases List.mem_cons.mp listedRight with hom | tailRight
      · exact hom.symm
      · exact False.elim (excluded (sameName.symm ▸ List.mem_map_of_mem (f := JournalOccurrence.invocation) tailRight))
    · rcases List.mem_cons.mp listedRight with hom | tailRight
      · subst right
        exact False.elim (excluded (sameName ▸ List.mem_map_of_mem (f := JournalOccurrence.invocation) tailLeft))
      · exact ih tail tailLeft tailRight

/-- On a checked roster, the matched row equals the listed occurrence's
nominal origin, location and native first bit. Equal archived rows may be
reused. Every entry in this roster with the same label is the same entry.
The linker supplies the physical interpretation across batches. -/
theorem linked_short_identifies_occurrence {world linked detached : ReceiptShareDischarge.World}
    {entries : List JournalOccurrence} (assembled : linkShortHistory world entries = some linked)
    {entry : JournalOccurrence} (listed : entry ∈ entries)
    (frame : List ReceiptShareDischarge.Package) {ticket : ReceiptShareDischarge.Ticket}
    (checked : surrenderIssued entry.run frame linked ticket = some detached) :
    linked.historicalReceipt (issuedOrigin entry.run) =
      some ⟨issuedOrigin entry.run, entry.location, entry.capture⟩ ∧
    ∀ other : JournalOccurrence, other ∈ entries → issuedOrigin other.run = issuedOrigin entry.run → other = entry := by
  obtain ⟨names, extended⟩ := linkShortHistory_facts assembled
  have unique (other : JournalOccurrence) (member : other ∈ entries)
      (sameKey : issuedOrigin other.run = issuedOrigin entry.run) : other = entry :=
    occurrence_of_name names member listed (congrArg ReceiptShareDischarge.Origin.journal sameKey)
  obtain ⟨_, row, _, _, matched, _, _, _⟩ := surrenderIssued_facts entry.run frame checked
  have incoming :
      (⟨issuedOrigin entry.run, entry.location, entry.capture⟩ : ReceiptShareDischarge.Receipt) ∈
        entries.filterMap JournalOccurrence.readReceipt :=
    List.mem_filterMap.mpr ⟨entry, listed, entry.read_eq⟩
  have realized := (ReceiptShareDischarge.World.extendHistory_sound extended).2 _ incoming
  have same := Option.some.inj (matched.symm.trans realized)
  exact ⟨same ▸ matched, unique⟩

/-- Every finite interaction at the held cut agrees before incremental
linking and after checked symbolic surrender. This includes original reads
at off-roster origins through independent registered loans. -/
theorem linked_short_surrender_preserves_cut
    {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (frame : List ReceiptShareDischarge.Package)
    {world linked detached : ReceiptShareDischarge.World} {entries : List JournalOccurrence}
    {ticket : ReceiptShareDischarge.Ticket}
    (assembled : linkShortHistory world entries = some linked)
    (checked : surrenderIssued run frame linked ticket = some detached) :
    ReceiptShareDischarge.World.ExtendsHistory world linked ∧
    ∀ actions : List ReceiptShareDischarge.Action,
      (copiedCut (issuedOrigin run) capture frame).play detached actions =
        (copiedCut (issuedOrigin run) capture frame).play world actions := by
  have extension := (ReceiptShareDischarge.World.extendHistory_sound (linkShortHistory_facts assembled).2).1
  obtain ⟨_, _, _, _, _, _, _, checkedCut⟩ := surrenderIssued_facts run frame checked
  have surrenderTrace := (ReceiptShareDischarge.World.surrender_sound checkedCut).2.2
  refine ⟨extension, fun actions => (surrenderTrace actions).trans ?_⟩
  exact (copiedCut (issuedOrigin run) capture frame).play_of_same_reads extension.readEq actions

/-- A successful first-field replay is not a lawful last-read input for the
cover. Its raw complemented label gives the wrong historical first field. -/
theorem first_field_cannot_supply_cover_entry (capture : Bool) :
    ∃ native : Examples.Replay false capture false,
      pendingAppendLiteral native.paused = ok (some capture) ∧
      Residual.resume_with Examples.invoker native.paused native.middle Examples.large () =
        ok (.Stopped native.execution, native.after, ()) ∧
      get_record native.value (fieldIndex .first) = ok (some capture) ∧
      (handoffMachine.run () [(false, some capture)]).bind
        (fun symbol => handoffMachine.query (true, symbol) none .first) = some (!capture) ∧
      ∀ (selection : Origin.Selection) (invocation : Nat)
        (run : ShortIssuedRun selection capture invocation), run.native.paused ≠ native.paused := by
  obtain ⟨native, pending, resumed, _, historical, _, excluded⟩ :=
    first_field_replay_refutes_raw_handoff capture
  exact ⟨native, pending, resumed, historical, rfl, excluded⟩

private def foreignRef : ReceiptShareDischarge.LoanRef := ⟨1, 20⟩

private def sharedFrame (origin : ReceiptShareDischarge.Origin) : List ReceiptShareDischarge.Package :=
  [ReceiptShareDischarge.Package.borrowed origin foreignRef]

private def sharedWorld (origin : ReceiptShareDischarge.Origin) (bit : Bool)
    (callerBlock : ReceiptShareDischarge.Block) : ReceiptShareDischarge.World :=
  ⟨[⟨0, .caller, callerBlock⟩, ⟨1, .recipient 2, 10⟩],
    [⟨foreignRef, origin⟩], [⟨origin, ⟨10, 0⟩, bit⟩]⟩

/-- An actual reached Short run admits the checked model surrender with two
owners of its symbolic block. The independent reader remains live and
answers the authenticated first field beside the copy. -/
theorem shared_short_surrender (selection : Origin.Selection) (short : selection.display = .short)
    (capture : Bool) :
    ∃ run : ShortIssuedRun selection capture 0,
      let origin := issuedOrigin run
      let world := sharedWorld origin capture 10
      let frame := sharedFrame origin
      let detached := world.withoutTicket 0
      surrenderIssued run frame world 0 = some detached ∧
      detached.owner 0 = none ∧ detached.retains 10 = true ∧
      (copiedCut origin capture frame).play detached [.inspectFrame 0 .get, .inspectFrame 1 .get] =
        ⟨[.answer (.bit capture), .answer (.bit capture)], .stopped⟩ := by
  obtain ⟨run⟩ := short_retry_projection selection short capture 0
  refine ⟨run, ?_, rfl, rfl, rfl⟩
  rw [surrenderIssued, issued_first_field run, copied_cut run]
  cases capture <;> rfl

/-- Plain model surrender accepts the opposite-bit history and its live
foreign reader. The issued bridge rejects it as well as missing or ambiguous
history and a caller share for an unrelated block. -/
theorem mismatched_short_surrender_rejected {selection : Origin.Selection} {capture : Bool}
    (run : ShortIssuedRun selection capture 0) :
    let origin := issuedOrigin run
    let world := sharedWorld origin capture 10
    let frame := sharedFrame origin
    let wrong := sharedWorld origin (!capture) 10
    (copiedCutFromPending run frame).bind (wrong.surrender 0) = some (wrong.withoutTicket 0) ∧
    (copiedCut origin capture frame).play (wrong.withoutTicket 0) [.inspectFrame 0 .get, .inspectFrame 1 .get] =
      ⟨[.answer (.bit capture), .answer (.bit (!capture))], .stopped⟩ ∧
    surrenderIssued run frame {world with history := []} 0 = none ∧
    surrenderIssued run frame wrong 0 = none ∧
    surrenderIssued run frame (sharedWorld origin capture 30) 0 = none ∧
    surrenderIssued run frame {world with history := ⟨origin, ⟨10, 1⟩, capture⟩ :: world.history} 0 = none ∧
    surrenderIssued run frame {world with history := ⟨⟨1, 0⟩, ⟨10, 0⟩, capture⟩ :: world.history} 0 = none := by
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [copied_cut run]
    rfl
  all_goals
    rw [surrenderIssued, issued_first_field run]
    cases capture <;> rfl

private def occurrenceAt {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (tag : Nat) (run : ShortIssuedRun selection capture invocation) (offset : Nat) : JournalOccurrence :=
  ⟨tag, selection, capture, invocation, run, ⟨10, offset⟩⟩

/-- Distinct external occurrence tags can reuse a ghost name and bit. Both
runs then pass the same local row check. The linker rejects that roster and
also rejects using one external tag or location twice. A roster of two
reached runs with distinct assigned names, keys and locations links and
admits the checked surrender for the first projection. -/
theorem short_link_controls {selection otherSelection : Origin.Selection} {capture : Bool}
    (first : ShortIssuedRun selection capture 0) (collision : ShortIssuedRun otherSelection capture 0)
    (separate : ShortIssuedRun otherSelection capture 1) :
    let origin := issuedOrigin first
    let world := sharedWorld origin capture 10
    let frame := sharedFrame origin
    let firstEntry := occurrenceAt 0 first 0
    let collidingEntry := occurrenceAt 1 collision 1
    let separateEntry := occurrenceAt 1 separate 1
    let linked : ReceiptShareDischarge.World :=
      { world with history := [⟨origin, ⟨10, 0⟩, capture⟩, ⟨issuedOrigin separate, ⟨10, 1⟩, capture⟩] }
    firstEntry.occurrence ≠ collidingEntry.occurrence ∧ issuedOrigin first = issuedOrigin collision ∧
    surrenderIssued first frame world 0 = some (world.withoutTicket 0) ∧
    surrenderIssued collision frame world 0 = some (world.withoutTicket 0) ∧
    linkShortHistory world [firstEntry, collidingEntry] = none ∧
    linkShortHistory world [firstEntry, occurrenceAt 0 separate 1] = none ∧
    linkShortHistory world [firstEntry, occurrenceAt 1 separate 0] = none ∧
    linkShortHistory world [firstEntry, separateEntry] = some linked ∧
    surrenderIssued first frame linked 0 = some (linked.withoutTicket 0) := by
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · change (0 : Nat) ≠ 1
    decide
  · rw [surrenderIssued, issued_first_field first, copied_cut first]
    cases capture <;> rfl
  · rw [surrenderIssued, issued_first_field collision, copied_cut collision]
    cases capture <;> rfl
  · simp [linkShortHistory, occurrenceAt, JournalOccurrence.read_eq]
    cases capture <;> rfl
  · rw [surrenderIssued, issued_first_field first, copied_cut first]
    cases capture <;> rfl

/-- Arbitrary scalar frame data can have the same label and the opposite
bit. The designated copy and the registered foreign read still agree with
the native field after the checked surrender. -/
theorem arbitrary_frame_copy_can_disagree {selection : Origin.Selection} {capture : Bool}
    (run : ShortIssuedRun selection capture 0) :
    let origin := issuedOrigin run
    let world := sharedWorld origin capture 10
    let detached := world.withoutTicket 0
    let frame := ReceiptShareDischarge.Package.copied origin (!capture) :: sharedFrame origin
    surrenderIssued run frame world 0 = some detached ∧
    detached.read origin foreignRef = some ⟨origin, ⟨10, 0⟩, capture⟩ ∧
    (copiedCut origin capture frame).play detached
      [.inspectFrame 0 .origin, .inspectFrame 1 .origin,
        .inspectFrame 0 .get, .inspectFrame 1 .get, .inspectFrame 2 .get] =
      ⟨[.answer (.origin origin), .answer (.origin origin),
        .answer (.bit capture), .answer (.bit (!capture)), .answer (.bit capture)], .stopped⟩ := by
  refine ⟨?_, rfl, rfl⟩
  rw [surrenderIssued, issued_first_field run, copied_cut run]
  cases capture <;> rfl

private def archiveOrigin : ReceiptShareDischarge.Origin := ⟨9, 3⟩
private def archiveLocation : ReceiptShareDischarge.Location := ⟨40, 7⟩
private def archiveRow : ReceiptShareDischarge.Receipt := ⟨archiveOrigin, archiveLocation, true⟩
private def archiveRef : ReceiptShareDischarge.LoanRef := ⟨2, 30⟩

private def worldWithArchive (origin : ReceiptShareDischarge.Origin) (bit : Bool) :
    ReceiptShareDischarge.World :=
  let base := sharedWorld origin bit 10
  { base with
    owners := base.owners ++ [⟨2, .recipient 4, 40⟩]
    loans := base.loans ++ [⟨archiveRef, archiveOrigin⟩]
    history := archiveRow :: base.history }

/-- The selected row is reused once, a fresh second projection is appended,
and the independent original at an off-roster origin and offset survives
both the link and surrender. -/
theorem incremental_short_preserves_archived_original
    {selection otherSelection : Origin.Selection} {capture : Bool}
    (run : ShortIssuedRun selection capture 0) (another : ShortIssuedRun otherSelection capture 1) :
    let origin := issuedOrigin run
    let world := worldWithArchive origin capture
    let frame := ReceiptShareDischarge.Package.original archiveOrigin archiveRef :: sharedFrame origin
    let linked : ReceiptShareDischarge.World :=
      { world with history := [archiveRow, ⟨origin, ⟨10, 0⟩, capture⟩,
        ⟨issuedOrigin another, ⟨10, 1⟩, capture⟩] }
    let cut := copiedCut origin capture frame
    let actions : List ReceiptShareDischarge.Action :=
      [.inspectFrame 1 .original, .inspectFrame 0 .get, .inspectFrame 2 .get]
    let trace : ReceiptShareDischarge.Trace :=
      ⟨[.answer (.original archiveOrigin archiveLocation), .answer (.bit capture), .answer (.bit capture)], .stopped⟩
    linkShortHistory world [occurrenceAt 0 run 0, occurrenceAt 1 another 1] = some linked ∧
    surrenderIssued run frame linked 0 = some (linked.withoutTicket 0) ∧
    cut.play world actions = trace ∧ cut.play (linked.withoutTicket 0) actions = trace := by
  let origin := issuedOrigin run
  let world := worldWithArchive origin capture
  let frame := ReceiptShareDischarge.Package.original archiveOrigin archiveRef :: sharedFrame origin
  let linked : ReceiptShareDischarge.World :=
    { world with history := [archiveRow, ⟨origin, ⟨10, 0⟩, capture⟩,
      ⟨issuedOrigin another, ⟨10, 1⟩, capture⟩] }
  have assembled : linkShortHistory world [occurrenceAt 0 run 0, occurrenceAt 1 another 1] = some linked := by
    simp [linkShortHistory, occurrenceAt, JournalOccurrence.read_eq]
    cases capture <;> rfl
  have surrendered : surrenderIssued run frame linked 0 = some (linked.withoutTicket 0) := by
    rw [surrenderIssued, issued_first_field run, copied_cut run]
    cases capture <;> rfl
  exact ⟨assembled, surrendered, rfl,
    ((linked_short_surrender_preserves_cut run frame assembled surrendered).2 _).trans rfl⟩

/-- An incoming row cannot move an archived origin, occupy a different
origin's location, or change an archived bit. Duplicate archived rows
fail validation. The live registered reader with missing history stays
unavailable: inserting a row that could activate it is refused. -/
theorem incremental_short_rejects_conflicts_and_resurrection
    {selection : Origin.Selection} {capture : Bool} (run : ShortIssuedRun selection capture 0) :
    let origin := issuedOrigin run
    let roster := [occurrenceAt 0 run 0]
    let world := sharedWorld origin capture 10
    let quiet := { world with loans := [] }
    let missing := { world with history := [] }
    let moved := { quiet with history := [⟨origin, ⟨10, 1⟩, capture⟩] }
    let aliased := { quiet with history := [⟨archiveOrigin, ⟨10, 0⟩, capture⟩] }
    let wrong := { quiet with history := [⟨origin, ⟨10, 0⟩, !capture⟩] }
    let malformed := { quiet with history := [archiveRow, archiveRow] }
    linkShortHistory moved roster = none ∧
    linkShortHistory aliased roster = none ∧
    linkShortHistory wrong roster = none ∧
    linkShortHistory malformed roster = none ∧
    missing.read origin foreignRef = none ∧
    world.read origin foreignRef = some ⟨origin, ⟨10, 0⟩, capture⟩ ∧
    linkShortHistory missing roster = none := by
  have singleton (world : ReceiptShareDischarge.World) :
      linkShortHistory world [occurrenceAt 0 run 0] =
        world.extendHistory [⟨issuedOrigin run, ⟨10, 0⟩, capture⟩] := by
    simp [linkShortHistory, occurrenceAt, JournalOccurrence.read_eq]
  simp only [singleton]
  cases capture <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Minerva.Verification.IssuedProjectionShareCover

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.cover_answers_after_retries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.cover_answers_after_retries

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.actual_short_cover_discharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.actual_short_cover_discharge

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.first_field_cannot_supply_cover_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.first_field_cannot_supply_cover_entry

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.shared_short_surrender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.shared_short_surrender

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.mismatched_short_surrender_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.mismatched_short_surrender_rejected

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.linked_short_identifies_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.linked_short_identifies_occurrence

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.short_link_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.short_link_controls

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.arbitrary_frame_copy_can_disagree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.arbitrary_frame_copy_can_disagree

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.linked_short_surrender_preserves_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.linked_short_surrender_preserves_cut

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.incremental_short_preserves_archived_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.incremental_short_preserves_archived_original

/-- info: 'Minerva.Verification.IssuedProjectionShareCover.incremental_short_rejects_conflicts_and_resurrection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionShareCover.incremental_short_rejects_conflicts_and_resurrection
