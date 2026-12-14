import Minerva.Verification.DependentPayload.PublicWriterExecution
import Minerva.Verification.DependentPayload.PublicWriterStorage
import Minerva.Verification.DependentPayload.WriterGrantedEntry

/-! Original dependent returns are retained independently of the concrete store.
Machine keys identify returned occurrences, not collection indices or scalar
values. Epoch association is explicit; the producer receipt contains no epoch. -/

namespace Minerva.Verification.DependentPayload.PublicWriterGrantedEntry

open Aeneas Aeneas.Std Result
open dependent_writer.public_writer (Key Cell Store HeldGrant Acquired Consumed UseResult)
open dependent_payload.collection (Input)
open Minerva.Process.Scoped
open MinervaOrder.Spine Minerva.Transition
open PublicWriterExecution

/-- A heterogeneous original return, with its own input, allowance and callbacks.
`named` records agreement with the existing name; no truncation is performed. -/
structure Original where
  input : Input
  capacity : Usize
  index : Usize
  remaining : Usize
  before : U32
  returned : WriterEnvironment.Return Residual input capacity index remaining before
  key : Key
  named : (⟨key.occurrence.val⟩ : Origin) = returned.names.owner

/-- Every phase retains the complete original packet or owner. Queue/slot state
is current data; it does not alter the historical producer return. -/
inductive CellRep (original : Original) : Cell → Prop
  | ready (slot : issy_lifecycle.protocol.Slot) (queued : Option issy_lifecycle.protocol.Event) :
      CellRep original (.Ready original.key slot queued original.returned.receipt.owner)
  | held : CellRep original (.Held original.key)
  | spent : CellRep original (.Spent original.key original.returned.receipt.owner.packet)
  | written (owner : dependent_writer.Written)
      (packet : owner.packet = original.returned.receipt.owner.packet) :
      CellRep original (.Written original.key owner)
  | uncertain (owner : dependent_writer.Uncertain)
      (packet : owner.packet = original.returned.receipt.owner.packet) :
      CellRep original (.Uncertain original.key owner)

theorem CellRep.key {original : Original} {cell : Cell} (represented : CellRep original cell) :
    storedKey cell = some original.key := by
  cases represented <;> rfl

theorem CellRep.packet {original : Original} {cell : Cell} (represented : CellRep original cell) :
    storedPacket cell = if cell matches .Held _ then none
      else some original.returned.receipt.owner.packet := by
  cases represented <;> simp_all [storedPacket]

abbrev Originals := Bool → Option Original

/-- A storage update retains the supplied original return itself. -/
def updateOriginals (originals : Originals) (selected : Bool)
    (replacement : Option Original) : Originals :=
  fun slot => if slot = selected then replacement else originals slot

theorem updateOriginals_selected (originals : Originals) (selected : Bool)
    (replacement : Option Original) :
    updateOriginals originals selected replacement selected = replacement := by
  simp [updateOriginals]

theorem updateOriginals_other (originals : Originals) (selected : Bool)
    (replacement : Option Original) :
    updateOriginals originals selected replacement (!selected) = originals (!selected) := by
  cases selected <;> rfl

/-- Association with an actual returned removal. This historical evidence says
nothing about custody after the caller handles or cancels the returned owner. -/
inductive RemovedRep (original : Original) : dependent_writer.public_writer.Retired → Prop
  | pending (slot : issy_lifecycle.protocol.Slot)
      (queued : Option issy_lifecycle.protocol.Event) :
      RemovedRep original ⟨original.key, .Pending original.returned.receipt.owner slot queued⟩
  | packet : RemovedRep original ⟨original.key, .Packet original.returned.receipt.owner.packet⟩
  | written (owner : dependent_writer.Written)
      (packet : owner.packet = original.returned.receipt.owner.packet) :
      RemovedRep original ⟨original.key, .Written owner⟩
  | uncertain (owner : dependent_writer.Uncertain)
      (packet : owner.packet = original.returned.receipt.owner.packet) :
      RemovedRep original ⟨original.key, .Uncertain owner⟩

/-- Concrete storage and the actual held local are related to retained originals.
This does not turn arbitrary functional events or grants into native authority. -/
structure Rep (originals : Originals) (current : Residual) : Prop where
  occupied : ∀ selected,
    selected ∈ PublicController.fifo current.store.control ↔ originals selected ≠ none
  cells : ∀ selected, match originals selected with
    | none => getCell current.store selected = .Vacant
    | some original => CellRep original (getCell current.store selected)
  issued : ∀ selected original, originals selected = some original →
    IssuedBefore original.key current.store.next_occurrence
  distinct : ∀ first second, originals false = some first → originals true = some second →
    first.key.occurrence ≠ second.key.occurrence
  heldLocal : match current.holding with
    | none => ∀ selected key, getCell current.store selected ≠ .Held key
    | some grant =>
        getCell current.store grant.selected = .Held grant.key ∧
          (∃ original, originals grant.selected = some original ∧
            grant.key = original.key ∧ grant.owner = original.returned.receipt.owner ∧
            grant.event = eventFor original.key) ∧
          ∀ selected, selected ≠ grant.selected → ∀ key,
            getCell current.store selected ≠ .Held key

theorem Original.actual_return (original : Original) :
    dependent_writer.produce original.input original.capacity original.index
      original.remaining original.before =
      ok (.Ok original.returned.receipt.owner, original.returned.receipt.back,
        original.returned.receipt.after) := original.returned.receipt.returned

theorem Original.name_association (original : Original) :
    (⟨original.key.occurrence.val⟩ : Origin) = original.returned.names.owner := original.named

theorem Rep.retains_return {originals : Originals} {current : Residual}
    (_represented : Rep originals current) {selected : Bool} {original : Original}
    (_retained : originals selected = some original) :
    dependent_writer.produce original.input original.capacity original.index
      original.remaining original.before =
      ok (.Ok original.returned.receipt.owner, original.returned.receipt.back,
        original.returned.receipt.after) := original.actual_return

theorem Rep.ready_original {originals : Originals} {current : Residual}
    (represented : Rep originals current) {selected : Bool} {original : Original}
    (retained : originals selected = some original)
    {key : Key} {slot : issy_lifecycle.protocol.Slot}
    {queued : Option issy_lifecycle.protocol.Event} {owner : dependent_writer.Produced}
    (ready : getCell current.store selected = .Ready key slot queued owner) :
    key = original.key ∧ owner = original.returned.receipt.owner := by
  have associated : CellRep original (.Ready key slot queued owner) := by
    simpa only [retained, ready] using represented.cells selected
  cases associated
  exact ⟨rfl, rfl⟩

/-- The actual held local retains the whole original owner, not only its key. -/
theorem Rep.held_original {originals : Originals} {current : Residual}
    (represented : Rep originals current) {grant : HeldGrant}
    (holding : current.holding = some grant) :
    getCell current.store grant.selected = .Held grant.key ∧
      ∃ original, originals grant.selected = some original ∧ grant.key = original.key ∧
        grant.owner = original.returned.receipt.owner ∧ grant.event = eventFor original.key ∧
        (⟨grant.key.occurrence.val⟩ : Origin) = original.returned.names.owner := by
  have localGrant := represented.heldLocal
  rw [holding] at localGrant
  obtain ⟨marker, ⟨original, retained, key, owner, event⟩, _⟩ := localGrant
  exact ⟨marker, original, retained, key, owner, event,
    (congrArg (fun key : Key => (⟨key.occurrence.val⟩ : Origin)) key).trans original.named⟩

/-- The environment records actual generated public calls between entry cuts. -/
inductive Call where
  | install (epoch : U32) (owner : dependent_writer.Produced)
  | maintain (revoke0 revoke1 : Bool)
  | retire
  | use (query : Key)

def CallStep (first : Residual) (call : Call) (last : Residual) : Prop :=
  first.holding = none ∧ last.holding = none ∧ match call with
  | .install epoch owner => ∃ outcome back,
      Store.install first.store epoch owner = ok (outcome, back) ∧ last.store = outcome.store
  | .maintain left right => ∃ outcome back,
      Store.maintain first.store left right = ok (outcome, back) ∧ last.store = outcome.store
  | .retire => ∃ outcome back,
      Store.retire_oldest first.store = ok (outcome, back) ∧ last.store = outcome.store
  | .use query => ∃ outcome back,
      Store.use_query first.store query = ok (outcome, back) ∧ outcome.held = none ∧
        last.store = outcome.store

def environment : LTS Residual Call := ⟨CallStep⟩

structure Acquires (current : Residual)
    (acquired : WriterGrantedEntry.Acquisition Residual HeldGrant) : Prop where
  unheld : current.holding = none
  reached : acquired.held = held current.store acquired.grant
  generated : ∃ back, dependent_writer.public_writer.acquire
    (getCell current.store acquired.grant.selected) acquired.grant.selected =
      ok (.Granted acquired.grant, back)

structure Consumes (current : Residual) (grant : HeldGrant)
    (result : WriterGrantedEntry.ConsumingResult Residual HeldGrant U32 grant) : Prop where
  heldLocal : current.holding = some grant
  marker : getCell current.store grant.selected = .Held grant.key
  generated : ∃ finishBack consumingBack,
    dependent_writer.public_writer.consume grant =
        ok (.Completed grant.key grant.event grant.owner.packet, consumingBack) ∧
      dependent_writer.public_writer.finish current.store grant.selected (enterCode grant.selected) grant =
        ok (completed current.store grant.selected (enterCode grant.selected) grant, finishBack) ∧
      finishBack (completed current.store grant.selected (enterCode grant.selected) grant) =
        (current.store, consumingBack (.Completed grant.key grant.event grant.owner.packet)) ∧
      result.restoration.value =
        (consumingBack (.Completed grant.key grant.event grant.owner.packet)).owner.writer.resource
  write : dependent_writer.Produced.write grant.owner =
    ok (.Written result.response, result.writeBack)
  release : dependent_writer.Written.release result.response =
    ok (.Released grant.owner.packet, result.releaseBack)
  post : result.restoration.residual =
    idle (completed current.store grant.selected (enterCode grant.selected) grant).store

structure Recorded (record : WriterGrantedEntry.Restoration Residual HeldGrant U32) : Prop where
  unheld : record.residual.holding = none
  packet : getCell record.residual.store record.grant.selected =
    .Spent record.grant.key record.response.packet
  occurrence : record.occurrence = (⟨record.grant.key.occurrence.val⟩ : Origin)
  epoch : record.epoch = record.grant.key.epoch
  generated : ∃ back, dependent_writer.public_writer.consume record.grant =
      ok (.Completed record.grant.key record.grant.event record.grant.owner.packet, back) ∧
    record.value = (back (.Completed record.grant.key record.grant.event
      record.grant.owner.packet)).owner.writer.resource

/-- Each local service relation is the equation of its actual generated helper.
The held local names the whole grant, so a same-key substitute does not suffice. -/
def policy : WriterGrantedEntry.Policy Residual Call U32 where
  environment := environment
  Grant := HeldGrant
  grantOccurrence grant := ⟨grant.key.occurrence.val⟩
  grantEpoch grant := grant.key.epoch
  acquire := Acquires
  consume := Consumes
  recorded := Recorded

def originalGrant (original : Original) (selected : Bool) : HeldGrant :=
  ⟨selected, original.key, eventFor original.key, original.returned.receipt.owner⟩

def successor (original : Original) (selected : Bool) (store : Store) : Residual :=
  idle (completed store selected (enterCode selected) (originalGrant original selected)).store

/-- Construct the old strong entry from the concrete source acquisition and both
generated consuming calls. No acquisition witness is selected from a proposition. -/
def entry (original : Original) (selected : Bool) (store : Store)
    (current : getCell store selected = .Ready original.key (.Active original.key.epoch)
      (some (eventFor original.key)) original.returned.receipt.owner) :
    WriterGrantedEntry.Entry original.returned original.key.epoch policy := by
  let grant := originalGrant original selected
  let acquired : WriterGrantedEntry.Acquisition Residual HeldGrant := ⟨held store grant, grant⟩
  refine WriterGrantedEntry.Entry.ofAcquisition original.returned original.key.epoch policy
    (idle store) acquired ?_ (successor original selected store) ?_ ?_
  · refine ⟨⟨rfl, rfl, ?_⟩, original.named, rfl⟩
    refine ⟨acquireBack original.key (.Active original.key.epoch)
      (some (eventFor original.key)) original.returned.receipt.owner, ?_⟩
    dsimp only [acquired, grant, originalGrant, idle]
    rw [current]
    exact acquire_ready selected original.key original.returned.receipt.owner
  · have valid := original.returned.receipt.laws.1
    obtain ⟨finishBack, finished, backwards⟩ := finish_valid (held store grant).store
      (enterCode selected) grant (at_put store selected (.Held original.key)) rfl rfl valid
    refine ⟨rfl, at_put _ _ _, ?_, ?_, ?_, ?_⟩
    · exact ⟨finishBack, consumeBack grant, consume_valid grant valid, finished, backwards, rfl⟩
    · exact (WriterGrantedEntry.generatedResult_calls original.returned grant original.key.epoch
        (successor original selected store)).1
    · exact (WriterGrantedEntry.generatedResult_calls original.returned grant original.key.epoch
        (successor original selected store)).2.1
    · cases selected <;> rfl
  · refine ⟨rfl, at_put _ _ _, original.named.symm, rfl, ?_⟩
    exact ⟨consumeBack grant, consume_valid grant original.returned.receipt.laws.1, rfl⟩

theorem entry_grant (original : Original) (selected : Bool) (store : Store)
    (current : getCell store selected = .Ready original.key (.Active original.key.epoch)
      (some (eventFor original.key)) original.returned.receipt.owner) :
    (entry original selected store current).acquisition.grant = originalGrant original selected ∧
      (entry original selected store current).pre = idle store ∧
      (entry original selected store current).post = successor original selected store :=
  ⟨rfl, rfl, rfl⟩

/-- Exact actual public caller and its backwards callback for this same entry. -/
theorem entry_public_call (original : Original) (selected : Bool) (store : Store)
    (query : Key) (boundary : _root_.public_controller.Boundary)
    (current : getCell store selected = .Ready original.key (.Active original.key.epoch)
      (some (eventFor original.key)) original.returned.receipt.owner)
    (observed : dependent_writer.public_writer.observe_use store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok (enterCode selected)) :
    ∃ back, Store.use_query store query =
      ok (completed store selected (enterCode selected) (originalGrant original selected), back) ∧
      (entry original selected store current).post.store =
        (completed store selected (enterCode selected) (originalGrant original selected)).store ∧
      back (completed store selected (enterCode selected) (originalGrant original selected)) =
        restoredStore store selected original.key original.returned.receipt.owner := by
  obtain ⟨back, called, restored⟩ := use_valid store query boundary selected original.key
    original.returned.receipt.owner current original.returned.receipt.laws.1 observed chosen
  exact ⟨back, called, rfl, restored⟩

theorem Rep.cell_key {originals : Originals} {current : Residual}
    (represented : Rep originals current) {selected : Bool} {original : Original}
    (retained : originals selected = some original) :
    storedKey (getCell current.store selected) = some original.key := by
  have associated : CellRep original (getCell current.store selected) := by
    simpa only [retained] using represented.cells selected
  exact associated.key

theorem Rep.match_original {originals : Originals} {current : Residual}
    (represented : Rep originals current) (selected : Bool) (query : Key)
    (matched : keyMatches (storedKey (getCell current.store selected)) query = true) :
    ∃ original, originals selected = some original ∧ original.key = query := by
  cases retained : originals selected with
  | none =>
      have vacant : getCell current.store selected = .Vacant := by
        simpa only [retained] using represented.cells selected
      rw [vacant] at matched
      cases matched
  | some original =>
      rw [represented.cell_key retained] at matched
      exact ⟨original, rfl, (keyMatches_some original.key query).mp matched⟩

theorem Rep.match_enrolled {originals : Originals} {current : Residual}
    (represented : Rep originals current) (selected : Bool) (query : Key)
    (matched : keyMatches (storedKey (getCell current.store selected)) query = true) :
    selected ∈ PublicController.fifo current.store.control := by
  obtain ⟨original, retained, _⟩ := represented.match_original selected query matched
  exact (represented.occupied selected).mpr (by rw [retained]; simp)

theorem Rep.use_domain {originals : Originals} {current : Residual}
    (represented : Rep originals current) (query : Key)
    (view : _root_.public_controller.Store)
    (snapshot : dependent_writer.public_writer.snapshot current.store = ok view) :
    PublicController.EnvironmentalDomain view (useRequest current.store query) := by
  obtain ⟨actualView, actualSnapshot, actualMode⟩ := PublicWriterStorage.snapshot_total current.store
  have same := Result.ok.inj (snapshot.symm.trans actualSnapshot)
  have mode : PublicController.mode view = current.store.control := by rw [same]; exact actualMode
  refine ⟨?_, ?_, ?_⟩
  · intro matched
    rw [mode]
    exact represented.match_enrolled false query matched
  · intro matched
    rw [mode]
    exact represented.match_enrolled true query matched
  · rintro ⟨first, second⟩
    obtain ⟨left, leftAt, leftKey⟩ := represented.match_original false query first
    obtain ⟨right, rightAt, rightKey⟩ := represented.match_original true query second
    exact represented.distinct left right leftAt rightAt
      (congrArg Key.occurrence (leftKey.trans rightKey.symm))

/-- Every represented query, including a miss, spent cell or revoked epoch,
has an accepted *current* generated observation. -/
theorem Rep.observe_accepted {originals : Originals} {current : Residual}
    (represented : Rep originals current) (query : Key) :
    ∃ boundary, dependent_writer.public_writer.observe_use current.store query = ok (some boundary) := by
  obtain ⟨view, snapshot, _⟩ := PublicWriterStorage.snapshot_total current.store
  obtain ⟨boundary, observed⟩ := (PublicController.observe_some_iff view
    (useRequest current.store query)).mpr (represented.use_domain query view snapshot)
  exact ⟨boundary, (observe_exact current.store query view snapshot).trans observed⟩

theorem view_permission (control : _root_.public_controller.Control) (left right selected : Bool)
    (enrolled : selected ∈ PublicController.fifo control) :
    PublicController.permission (PublicWriterStorage.viewOf control left right) selected =
      if selected then right else left := by
  cases control <;> cases selected <;>
    simp_all [PublicWriterStorage.viewOf, PublicController.permission, PublicController.fifo]

/-- Public selection is linked to the exact selected current cell. -/
theorem selected_available (store : Store) (query : Key)
    (boundary : _root_.public_controller.Boundary) (selected : Bool)
    (observed : dependent_writer.public_writer.observe_use store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok (enterCode selected)) :
    dependent_writer.public_writer.available (getCell store selected) = ok true ∧
      keyMatches (storedKey (getCell store selected)) query = true := by
  obtain ⟨left, first⟩ := PublicWriterStorage.available_total store.cell0
  obtain ⟨right, second⟩ := PublicWriterStorage.available_total store.cell1
  have snapshot := PublicWriterStorage.snapshot_exact store left right first second
  have publicObserved := (observe_exact store query _ snapshot).symm.trans observed
  have domain := (PublicController.choose_exact publicObserved (enterCode selected)).mp chosen
  have available : PublicController.EntryAvailable (PublicWriterStorage.viewOf store.control left right)
      (useRequest store query) selected := by
    cases selected <;> simpa only [enterCode, PublicController.CodeDomain, Bool.false_eq_true,
      if_false, if_true] using domain
  change selected ∈ PublicController.fifo (PublicController.mode
      (PublicWriterStorage.viewOf store.control left right)) ∧
    (if selected then keyMatches (storedKey store.cell1) query else
      keyMatches (storedKey store.cell0) query) = true ∧
    PublicController.permission (PublicWriterStorage.viewOf store.control left right) selected = true
    at available
  rw [PublicWriterStorage.view_mode] at available
  rw [view_permission store.control left right selected available.1] at available
  cases selected <;> simp_all [getCell]

theorem Rep.selected_original {originals : Originals} {current : Residual}
    (represented : Rep originals current) (query : Key)
    (boundary : _root_.public_controller.Boundary) (selected : Bool)
    (observed : dependent_writer.public_writer.observe_use current.store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok (enterCode selected)) :
    ∃ original, originals selected = some original ∧ original.key = query ∧
      getCell current.store selected = .Ready original.key (.Active original.key.epoch)
        (some (eventFor original.key)) original.returned.receipt.owner := by
  obtain ⟨available, matched⟩ := selected_available current.store query boundary selected observed chosen
  obtain ⟨original, retained, key⟩ := represented.match_original selected query matched
  obtain ⟨machineKey, owner, actual⟩ := available_success_frame _ available
  obtain ⟨sameKey, sameOwner⟩ := represented.ready_original retained actual
  refine ⟨original, retained, key, ?_⟩
  simpa only [sameKey, sameOwner] using actual

theorem Rep.use_preserved {originals : Originals} {store : Store}
    (represented : Rep originals (idle store)) (selected : Bool) (original : Original)
    (retained : originals selected = some original) :
    Rep originals (successor original selected store) := by
  have frame := completed_frame store selected (enterCode selected) (originalGrant original selected)
  refine ⟨?_, ?_, ?_, represented.distinct, ?_⟩
  · intro slot
    simpa only [successor, idle, frame.2.2.1] using represented.occupied slot
  · intro slot
    by_cases same : slot = selected
    · subst slot
      rw [retained]
      change CellRep original (getCell (completed store selected (enterCode selected)
        (originalGrant original selected)).store selected)
      rw [frame.1]
      exact .spent
    · have other : slot = !selected := by cases slot <;> cases selected <;> simp_all
      subst slot
      simpa only [successor, idle, frame.2.1] using represented.cells (!selected)
  · intro slot old atSlot
    simpa only [successor, idle, frame.2.2.2.1] using represented.issued slot old atSlot
  · intro slot key
    by_cases same : slot = selected
    · subst slot
      change getCell (completed store selected (enterCode selected)
        (originalGrant original selected)).store selected ≠ .Held key
      rw [frame.1]
      intro impossible
      cases impossible
    · have other : slot = !selected := by cases slot <;> cases selected <;> simp_all
      subst slot
      simpa only [successor, idle, frame.2.1] using represented.heldLocal (!selected) key

theorem withResource_pending (original : Original) (latest : U32) :
    PublicWriterStorage.withResource original.returned.receipt.owner latest =
      WriterCorrespondence.pending original.returned.receipt.owner.packet latest := by
  have valid := original.returned.receipt.laws.1
  rw [WriterCorrespondence.produced_representation _ valid]
  rfl

/-- The actual Use backwards view is an update of precisely the owner installed
by that source call. Other cells, the FIFO and the issuer retain that output. -/
theorem installed_use_restoration (store : Store) (original : Original)
    (room : PublicWriterStorage.Room store.control) :
    restoredStore (PublicWriterStorage.installed store original.key.epoch original.key.occurrence
        original.returned.receipt.owner).store (PublicWriterStorage.nextSlot store.control)
        original.key original.returned.receipt.owner =
      (PublicWriterStorage.installed store original.key.epoch original.key.occurrence
        (PublicWriterStorage.withResource original.returned.receipt.owner
          (WriterModel.numeral original.returned.receipt.owner.packet.completion))).store := by
  rw [withResource_pending]
  cases control : store.control <;>
    simp_all [PublicWriterStorage.Room, PublicWriterStorage.installed,
      PublicWriterStorage.nextSlot, PublicWriterStorage.afterInstall, restoredStore,
      put]

/-- Complete generated producer-install/use restoration, including the actual
storage callback. This theorem covers this explicit source prefix; the finite
round fold below retains histories without asserting native archive custody. -/
theorem produce_use_restoration (store : Store) (original : Original) (query : Key)
    (boundary : _root_.public_controller.Boundary)
    (room : PublicWriterStorage.Room store.control)
    (next : store.next_occurrence = some original.key.occurrence)
    (free : getCell store (PublicWriterStorage.nextSlot store.control) = .Vacant)
    (observed : dependent_writer.public_writer.observe_use
      (PublicWriterStorage.installed store original.key.epoch original.key.occurrence
        original.returned.receipt.owner).store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary =
      ok (enterCode (PublicWriterStorage.nextSlot store.control))) :
    let installed := PublicWriterStorage.installed store original.key.epoch original.key.occurrence
      original.returned.receipt.owner
    let grant := originalGrant original (PublicWriterStorage.nextSlot store.control)
    let output := completed installed.store grant.selected (enterCode grant.selected) grant
    ∃ producerBack useBack,
      dependent_writer.public_writer.produce_install store original.key.epoch original.input
        original.capacity original.index original.remaining original.before =
          ok (.Installed installed, producerBack, original.returned.receipt.after) ∧
      Store.use_query installed.store query = ok (output, useBack) ∧
      producerBack (.Installed { installed with store := useBack output }) =
        (store, WriterModel.numeral original.returned.receipt.owner.packet.completion) := by
  dsimp only
  have current := PublicWriterStorage.installed_selected store original.key.epoch
    original.key.occurrence original.returned.receipt.owner
  have key : (⟨original.key.occurrence, original.key.epoch⟩ : Key) = original.key := by
    cases original.key
    rfl
  rw [key] at current
  obtain ⟨useBack, used, restored⟩ := use_valid _ query boundary
    (PublicWriterStorage.nextSlot store.control) original.key original.returned.receipt.owner
    current original.returned.receipt.laws.1 observed chosen
  obtain ⟨producerBack, produced, producedBack⟩ := PublicWriterStorage.produce_resource store
    original.key.epoch original.key.occurrence original.input original.capacity original.index
    original.remaining original.returned.receipt.after original.before
    (WriterModel.numeral original.returned.receipt.owner.packet.completion)
    original.returned.receipt.owner original.returned.receipt.back room next free original.actual_return
  refine ⟨producerBack, useBack, produced, used, ?_⟩
  dsimp only [originalGrant]
  rw [restored, installed_use_restoration store original room]
  have outputEq :
      { PublicWriterStorage.installed store original.key.epoch original.key.occurrence
          original.returned.receipt.owner with
        store := (PublicWriterStorage.installed store original.key.epoch original.key.occurrence
          (PublicWriterStorage.withResource original.returned.receipt.owner
            (WriterModel.numeral original.returned.receipt.owner.packet.completion))).store } =
      PublicWriterStorage.installed store original.key.epoch original.key.occurrence
          (PublicWriterStorage.withResource original.returned.receipt.owner
            (WriterModel.numeral original.returned.receipt.owner.packet.completion)) := rfl
  rw [outputEq, producedBack, original.returned.receipt.laws.2.2.2.2]
  rfl

end Minerva.Verification.DependentPayload.PublicWriterGrantedEntry

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.CellRep.key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.CellRep.key

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.CellRep.packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.CellRep.packet

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Originals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Originals

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.updateOriginals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.updateOriginals

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.updateOriginals_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.updateOriginals_selected

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.updateOriginals_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.updateOriginals_other

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Original.actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Original.actual_return

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Original.name_association' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Original.name_association

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.retains_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.retains_return

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.ready_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.ready_original

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.held_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.held_original

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.CallStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.CallStep

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.environment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.environment

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.policy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.policy

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.originalGrant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.originalGrant

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.successor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.successor

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.entry

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.entry_grant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.entry_grant

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.entry_public_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.entry_public_call

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.cell_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.cell_key

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.match_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.match_original

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.match_enrolled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.match_enrolled

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.use_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.use_domain

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.observe_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.observe_accepted

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.view_permission' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.view_permission

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.selected_available' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.selected_available

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.selected_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.selected_original

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.use_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.Rep.use_preserved

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.withResource_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.withResource_pending

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.installed_use_restoration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.installed_use_restoration

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.produce_use_restoration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterGrantedEntry.produce_use_restoration
