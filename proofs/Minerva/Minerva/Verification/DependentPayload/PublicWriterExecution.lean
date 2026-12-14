import DependentPayload.PublicWriter.Funs
import Minerva.Verification.DependentPayload.PublicController
import Minerva.Verification.DependentPayload.WriterCorrespondence
import Minerva.Verification.Issy.LifecycleQueue

/-! Source control-flow data for the concrete two-cell writer consumer.
The held phase retains the actual generated local grant, in addition to the
store's key-only marker. Generated values alone are not native capabilities. -/

namespace Minerva.Verification.DependentPayload.PublicWriterExecution

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written WriteOutcome ReleaseOutcome)
open dependent_writer.public_writer (Key Cell Store HeldGrant Acquired Consumed UseResult)
open issy_lifecycle.protocol (Event)

/-- Read the selected concrete cell; `false` is slot 0. -/
def getCell (store : Store) (selected : Bool) : Cell :=
  if selected then store.cell1 else store.cell0

/-- The concrete record update used to describe the generated successor. -/
def put (store : Store) (selected : Bool) (value : Cell) : Store :=
  if selected then { store with cell1 := value } else { store with cell0 := value }

theorem at_put (store : Store) (selected : Bool) (value : Cell) :
    getCell (put store selected value) selected = value := by
  cases selected <;> rfl

theorem other_put (store : Store) (selected : Bool) (value : Cell) :
    getCell (put store selected value) (!selected) = getCell store (!selected) := by
  cases selected <;> rfl

theorem put_control (store : Store) (selected : Bool) (value : Cell) :
    (put store selected value).control = store.control ∧
      (put store selected value).next_occurrence = store.next_occurrence := by
  cases selected <;> exact ⟨rfl, rfl⟩

theorem put_current (store : Store) (selected : Bool) :
    put store selected (getCell store selected) = store := by
  cases selected <;> rfl

theorem put_put (store : Store) (selected : Bool) (first last : Cell) :
    put (put store selected first) selected last = put store selected last := by
  cases selected <;> rfl

theorem cell_exact (store : Store) (selected : Bool) :
    dependent_writer.public_writer.cell store selected = ok (getCell store selected) := by
  cases selected <;> rfl

/-- This is the event installed by the source issuer, not a native capability. -/
def eventFor (key : Key) : Event := ⟨key.epoch, key.occurrence⟩

def enterCode (selected : Bool) : _root_.public_controller.ReplyCode :=
  if selected then .Enter1 else .Enter0

def storedKey : Cell → Option Key
  | .Vacant => none
  | .Ready key _ _ _ | .Held key | .Spent key _ | .Written key _ | .Uncertain key _ => some key

def storedPacket : Cell → Option Packet
  | .Vacant | .Held _ => none
  | .Ready _ _ _ owner => some owner.packet
  | .Spent _ packet => some packet
  | .Written _ owner => some owner.packet
  | .Uncertain _ owner => some owner.packet

theorem key_exact (cell : Cell) :
    dependent_writer.public_writer.key cell = ok (storedKey cell) := by
  cases cell <;> rfl

theorem packet_exact (store : Store) (selected : Bool) :
    Store.packet store selected = ok (storedPacket (getCell store selected)) := by
  simp only [Store.packet, cell_exact]
  cases getCell store selected <;> rfl

def replaceBack (store : Store) (selected : Bool) (result : Cell × Store) : Store × Cell :=
  (put { store with cell0 := result.2.cell0, cell1 := result.2.cell1 } selected result.1,
    getCell result.2 selected)

theorem replace_exact (store : Store) (selected : Bool) (cell : Cell) :
    dependent_writer.public_writer.replace_cell store selected cell =
      ok ((getCell store selected, put store selected cell), replaceBack store selected) := by
  cases selected <;> rfl

/-- Successful acquisition calls the canonical queue consumer on this exact cell.
Its backwards view retains the original queue; the forward held phase does not. -/
def acquireBack (key : Key) (slot : issy_lifecycle.protocol.Slot)
    (queued : Option Event) (owner : dependent_writer.Produced) : Acquired → Cell :=
  fun result => .Ready key slot queued
    { owner with writer := match result with
      | .Granted grant => grant.owner.writer
      | _ => owner.writer }

theorem available_ready (key : Key) (owner : dependent_writer.Produced) :
    dependent_writer.public_writer.available
      (.Ready key (.Active key.epoch) (some (eventFor key)) owner) = ok true := by
  simp [dependent_writer.public_writer.available, eventFor, Issy.Lifecycle.dispatch_live]

theorem acquire_ready (selected : Bool) (key : Key) (owner : dependent_writer.Produced) :
    dependent_writer.public_writer.acquire
      (.Ready key (.Active key.epoch) (some (eventFor key)) owner) selected =
      ok (.Granted ⟨selected, key, eventFor key, owner⟩,
        acquireBack key (.Active key.epoch) (some (eventFor key)) owner) := by
  have taken : issy_lifecycle.protocol.take (.Active key.epoch) (some (eventFor key)) key.epoch =
      ok (.Ok (eventFor key), none) := Issy.LifecycleQueue.take_ready (eventFor key)
  dsimp only [dependent_writer.public_writer.acquire]
  simp only [dependent_writer.protocol.take, dependent_writer.protocol.Slot.Active]
  rw [taken]
  simp [eventFor]
  funext result
  cases result with
  | Granted grant => rcases grant with ⟨_, _, _, ⟨_, _⟩⟩; rfl
  | Refused _ _ => rfl
  | WrongOccurrence _ _ => rfl
  | WrongPhase _ => rfl

theorem available_success_frame (cell : Cell)
    (available : dependent_writer.public_writer.available cell = ok true) :
    ∃ key owner, cell = .Ready key (.Active key.epoch) (some (eventFor key)) owner := by
  cases cell with
  | Vacant => cases available
  | Held _ => cases available
  | Spent _ _ => cases available
  | Written _ _ => cases available
  | Uncertain _ _ => cases available
  | Ready key slot queued owner =>
      cases queued with
      | none => cases available
      | some event =>
          by_cases value : event.value = key.occurrence
          · by_cases epoch : event.incarnation = key.epoch
            · simp only [dependent_writer.public_writer.available, if_pos value, if_pos epoch]
                at available
              have dispatched : issy_lifecycle.protocol.dispatch slot event.incarnation
                  (some key.epoch) = ok .Ready := by
                cases actual : issy_lifecycle.protocol.dispatch slot event.incarnation
                    (some key.epoch) with
                | fail _ => simp [actual] at available
                | div => simp [actual] at available
                | ok decision => cases decision <;> simp_all
              have active := (Issy.Lifecycle.ready_iff slot event.incarnation
                (some key.epoch)).mp dispatched
              have sameEvent : event = eventFor key := by
                cases event
                simp_all [eventFor]
              exact ⟨key, owner, by rw [sameEvent, active.1, epoch]⟩
            · simp [dependent_writer.public_writer.available, value, epoch] at available
          · simp [dependent_writer.public_writer.available, value] at available

/-- Availability produces actual computational acquisition data in the generated
model. It does not assert any external native permission or protected interval. -/
theorem available_acquires (cell : Cell) (selected : Bool)
    (available : dependent_writer.public_writer.available cell = ok true) :
    ∃ grant back, dependent_writer.public_writer.acquire cell selected = ok (.Granted grant, back) ∧
      grant.selected = selected ∧
      cell = .Ready grant.key (.Active grant.key.epoch) (some grant.event) grant.owner ∧
      grant.event = eventFor grant.key := by
  obtain ⟨key, owner, rfl⟩ := available_success_frame cell available
  exact ⟨⟨selected, key, eventFor key, owner⟩, _, acquire_ready selected key owner, rfl, rfl, rfl⟩

theorem acquire_success_frame (cell : Cell) (selected : Bool) (grant : HeldGrant)
    (back : Acquired → Cell)
    (acquired : dependent_writer.public_writer.acquire cell selected = ok (.Granted grant, back)) :
    cell = .Ready grant.key (.Active grant.key.epoch) (some grant.event) grant.owner ∧
      grant.selected = selected ∧ grant.event = eventFor grant.key ∧
      issy_lifecycle.protocol.take (.Active grant.key.epoch) (some grant.event) grant.key.epoch =
        ok (.Ok grant.event, none) := by
  cases cell with
  | Vacant => cases acquired
  | Held _ => cases acquired
  | Spent _ _ => cases acquired
  | Written _ _ => cases acquired
  | Uncertain _ _ => cases acquired
  | Ready key slot queued owner =>
      simp only [dependent_writer.public_writer.acquire] at acquired
      cases taken : issy_lifecycle.protocol.take slot queued key.epoch with
      | fail _ => simp [taken] at acquired
      | div => simp [taken] at acquired
      | ok result =>
          rcases result with ⟨outcome, after⟩
          cases outcome with
          | Err reason => simp [taken] at acquired
          | Ok event =>
              by_cases value : event.value = key.occurrence
              · by_cases epoch : event.incarnation = key.epoch
                · simp [taken, value, epoch] at acquired
                  have same := acquired.1
                  subst grant
                  have frame := Issy.LifecycleQueue.take_success_frame slot queued key.epoch
                    event after taken
                  have sameEvent : event = eventFor key := by
                    cases event
                    simp_all [eventFor]
                  refine ⟨?_, rfl, sameEvent, ?_⟩
                  · rw [frame.1, frame.2.1, epoch]
                  · rw [frame.1, frame.2.1, epoch, frame.2.2.2] at taken
                    exact taken
                · simp [taken, value, epoch] at acquired
              · simp [taken, value] at acquired

def writeBack (packet : Packet) : WriteOutcome → Produced :=
  fun outcome => WriterCorrespondence.pending packet (match outcome with
    | .Written owner => owner.writer.resource
    | _ => WriterModel.numeral packet.completion)

def releaseBack (packet : Packet) : ReleaseOutcome → Written :=
  fun _ => WriterCorrespondence.written packet

/-- The reconstructed pre-call owner is a backwards view, not a reusable forward
grant. The forward successor is a spent cell. -/
def consumeBack (grant : HeldGrant) : Consumed → HeldGrant :=
  fun _ => { grant with owner := (WriterCorrespondence.pending grant.owner.packet
    (WriterModel.numeral grant.owner.packet.completion)) }

theorem write_valid (owner : Produced) (valid : WriterCorrespondence.ProducedValid owner) :
    Produced.write owner = ok (.Written (WriterCorrespondence.written owner.packet),
      writeBack owner.packet) := by
  conv_lhs => rw [WriterCorrespondence.produced_representation owner valid]
  exact WriterCorrespondence.write_exact _ _

/-- Actual generated consumption, universally over every source-certified owner.
The whole acquired key/event/owner determines the calls and their backwards view. -/
theorem consume_valid (grant : HeldGrant)
    (valid : WriterCorrespondence.ProducedValid grant.owner) :
    dependent_writer.public_writer.consume grant =
      ok (.Completed grant.key grant.event grant.owner.packet, consumeBack grant) := by
  simp [dependent_writer.public_writer.consume, write_valid grant.owner valid,
    WriterCorrespondence.release_exact, writeBack]
  rfl

def completed (store : Store) (selected : Bool) (code : _root_.public_controller.ReplyCode)
    (grant : HeldGrant) : UseResult :=
  ⟨put store selected (.Spent grant.key grant.owner.packet),
    .Entered code grant.key grant.event, none⟩

theorem check_grant_ready (grant : HeldGrant) (value : grant.event.value = grant.key.occurrence)
    (epoch : grant.event.incarnation = grant.key.epoch) :
    dependent_writer.public_writer.check_grant (.Held grant.key) grant.selected grant = ok true := by
  simp [dependent_writer.public_writer.check_grant, value, epoch]

theorem complete_actual (store : Store) (selected : Bool) (cell : Cell)
    (reply : dependent_writer.public_writer.UseReply) :
    ∃ back, dependent_writer.public_writer.complete store selected cell reply =
      ok (⟨put store selected cell, reply, none⟩, back) ∧
      back ⟨put store selected cell, reply, none⟩ = (store, cell) := by
  cases selected <;>
    simp [dependent_writer.public_writer.complete, dependent_writer.public_writer.replace_cell,
      put]

theorem finish_valid (store : Store) (code : _root_.public_controller.ReplyCode)
    (grant : HeldGrant) (marker : getCell store grant.selected = .Held grant.key)
    (value : grant.event.value = grant.key.occurrence)
    (epoch : grant.event.incarnation = grant.key.epoch)
    (valid : WriterCorrespondence.ProducedValid grant.owner) :
    ∃ back, dependent_writer.public_writer.finish store grant.selected code grant =
      ok (completed store grant.selected code grant, back) ∧
      back (completed store grant.selected code grant) =
        (store, consumeBack grant (.Completed grant.key grant.event grant.owner.packet)) := by
  have checked : dependent_writer.public_writer.check_grant
      (getCell store grant.selected) grant.selected grant = ok true := by
    rw [marker]
    exact check_grant_ready grant value epoch
  obtain ⟨back, completeCall, restored⟩ := complete_actual store grant.selected
    (.Spent grant.key grant.owner.packet) (.Entered code grant.key grant.event)
  simp [dependent_writer.public_writer.finish, cell_exact, checked,
    consume_valid grant valid, completeCall]
  dsimp only [completed]
  rw [restored]
  cases grant
  cases store
  exact ⟨rfl, rfl, rfl⟩

def restoredStore (store : Store) (selected : Bool) (key : Key) (owner : Produced) : Store :=
  put store selected (.Ready key (.Active key.epoch) (some (eventFor key))
    (WriterCorrespondence.pending owner.packet (WriterModel.numeral owner.packet.completion)))

/-- Exact public-entry helper output and actual backwards view of the original
cell. The selected forward cell is spent, and the other cell is unchanged. -/
theorem enter_valid (store : Store) (selected : Bool) (key : Key) (owner : Produced)
    (code : _root_.public_controller.ReplyCode)
    (current : getCell store selected =
      .Ready key (.Active key.epoch) (some (eventFor key)) owner)
    (valid : WriterCorrespondence.ProducedValid owner) :
    let grant : HeldGrant := ⟨selected, key, eventFor key, owner⟩
    ∃ back, dependent_writer.public_writer.enter store selected code =
      ok (completed store selected code grant, back) ∧
      back (completed store selected code grant) = restoredStore store selected key owner := by
  dsimp only
  obtain ⟨finishBack, finished, finishedBack⟩ := finish_valid
    (put store selected (.Held key)) code ⟨selected, key, eventFor key, owner⟩
    (at_put store selected (.Held key)) rfl rfl valid
  have sameOut : completed (put store selected (.Held key)) selected code
      ⟨selected, key, eventFor key, owner⟩ =
      completed store selected code ⟨selected, key, eventFor key, owner⟩ := by
    cases selected <;> rfl
  dsimp only at finished finishedBack
  rw [sameOut] at finished finishedBack
  simp [dependent_writer.public_writer.enter, replace_exact, current, acquire_ready,
    put_put, finished]
  rw [finishedBack]
  cases selected <;> cases store <;> rcases owner with ⟨_, _⟩ <;>
    simp [replaceBack, getCell, put, acquireBack, consumeBack, restoredStore] <;> rfl

def keyMatches (candidate : Option Key) (query : Key) : Bool :=
  match candidate with
  | none => false
  | some present => decide (present.occurrence = query.occurrence ∧ present.epoch = query.epoch)

theorem equal_key_exact (candidate : Option Key) (query : Key) :
    dependent_writer.public_writer.equal_key candidate query = ok (keyMatches candidate query) := by
  cases candidate with
  | none => rfl
  | some present =>
      by_cases occurrence : present.occurrence = query.occurrence <;>
        simp [dependent_writer.public_writer.equal_key, keyMatches, occurrence]

theorem keyMatches_some (present query : Key) :
    keyMatches (some present) query = true ↔ present = query := by
  cases present
  cases query
  simp [keyMatches, Key.mk.injEq]

def useRequest (store : Store) (query : Key) : _root_.public_controller.Request :=
  .Use (keyMatches (storedKey store.cell0) query) (keyMatches (storedKey store.cell1) query)

/-- The concrete observer invokes the already certified public observer on its
actual snapshot and truthful issued-key equality classes. -/
theorem observe_exact (store : Store) (query : Key) (view : _root_.public_controller.Store)
    (snapshot : dependent_writer.public_writer.snapshot store = ok view) :
    dependent_writer.public_writer.observe_use store query =
      _root_.public_controller.observe view (useRequest store query) := by
  simp [dependent_writer.public_writer.observe_use, snapshot, key_exact, equal_key_exact,
    useRequest]

theorem use_query_enter (store : Store) (query : Key) (boundary : _root_.public_controller.Boundary)
    (selected : Bool) (outcome : UseResult) (back : UseResult → Store)
    (observed : dependent_writer.public_writer.observe_use store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok (enterCode selected))
    (entered : dependent_writer.public_writer.enter store selected (enterCode selected) =
      ok (outcome, back)) :
    ∃ actualBack, Store.use_query store query = ok (outcome, actualBack) ∧
      actualBack outcome = { store with cell0 := (back outcome).cell0, cell1 := (back outcome).cell1 } := by
  cases selected <;>
    simp_all [Store.use_query, dependent_writer.public_controller.choose, enterCode]

/-- The actual public consumer re-observes, selects, acquires, writes and releases.
Only the accepted public descriptor reaches the chooser. -/
theorem use_valid (store : Store) (query : Key) (boundary : _root_.public_controller.Boundary)
    (selected : Bool) (key : Key) (owner : Produced)
    (current : getCell store selected =
      .Ready key (.Active key.epoch) (some (eventFor key)) owner)
    (valid : WriterCorrespondence.ProducedValid owner)
    (observed : dependent_writer.public_writer.observe_use store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok (enterCode selected)) :
    let grant : HeldGrant := ⟨selected, key, eventFor key, owner⟩
    ∃ back, Store.use_query store query =
      ok (completed store selected (enterCode selected) grant, back) ∧
      back (completed store selected (enterCode selected) grant) =
        restoredStore store selected key owner := by
  dsimp only
  obtain ⟨back, entered, restored⟩ := enter_valid store selected key owner
    (enterCode selected) current valid
  obtain ⟨actualBack, actual, backwards⟩ :=
    use_query_enter store query boundary selected _ back observed chosen entered
  refine ⟨actualBack, actual, ?_⟩
  rw [backwards, restored]
  cases selected <;> rfl

theorem completed_frame (store : Store) (selected : Bool)
    (code : _root_.public_controller.ReplyCode) (grant : HeldGrant) :
    getCell (completed store selected code grant).store selected =
        .Spent grant.key grant.owner.packet ∧
      getCell (completed store selected code grant).store (!selected) =
        getCell store (!selected) ∧
      (completed store selected code grant).store.control = store.control ∧
      (completed store selected code grant).store.next_occurrence = store.next_occurrence ∧
      (completed store selected code grant).held = none := by
  exact ⟨at_put _ _ _, other_put _ _ _, (put_control _ _ _).1,
    (put_control _ _ _).2, rfl⟩

theorem restored_frame (store : Store) (selected : Bool) (key : Key) (owner : Produced) :
    getCell (restoredStore store selected key owner) selected =
        .Ready key (.Active key.epoch) (some (eventFor key))
          (WriterCorrespondence.pending owner.packet (WriterModel.numeral owner.packet.completion)) ∧
      getCell (restoredStore store selected key owner) (!selected) = getCell store (!selected) :=
  ⟨at_put _ _ _, other_put _ _ _⟩

/-- Unavailable preserves every current cell and retains no grant. -/
theorem use_query_unavailable (store : Store) (query : Key)
    (boundary : _root_.public_controller.Boundary)
    (observed : dependent_writer.public_writer.observe_use store query = ok (some boundary))
    (chosen : _root_.public_controller.choose boundary = ok .Unavailable) :
    ∃ back, Store.use_query store query = ok (⟨store, .Unavailable query, none⟩, back) ∧
      back ⟨store, .Unavailable query, none⟩ = store := by
  simp [Store.use_query, observed, dependent_writer.public_controller.choose, chosen]

/-- Rejected observation is the separate input-contract refusal. -/
theorem use_query_bad_observation (store : Store) (query : Key)
    (observed : dependent_writer.public_writer.observe_use store query = ok none) :
    ∃ back, Store.use_query store query = ok (⟨store, .BadObservation, none⟩, back) ∧
      back ⟨store, .BadObservation, none⟩ = store := by
  simp [Store.use_query, observed]

/-- A rejected finish returns the whole supplied grant for cancellation. -/
theorem finish_wrong_grant (store : Store) (selected : Bool)
    (code : _root_.public_controller.ReplyCode) (grant : HeldGrant)
    (refused : dependent_writer.public_writer.check_grant (getCell store selected) selected grant =
      ok false) :
    ∃ back, dependent_writer.public_writer.finish store selected code grant =
      ok (⟨store, .Fault code .WrongGrant, some grant⟩, back) ∧
      back ⟨store, .Fault code .WrongGrant, some grant⟩ = (store, grant) := by
  simp [dependent_writer.public_writer.finish, cell_exact, refused]

/-- A source cut before acquisition or while the generated local grant is held.
The store marker alone cannot identify a whole grant or its owner. -/
structure Residual where
  store : Store
  holding : Option HeldGrant

def idle (store : Store) : Residual := ⟨store, none⟩

def held (store : Store) (grant : HeldGrant) : Residual :=
  ⟨put store grant.selected (.Held grant.key), some grant⟩

/-- `none` is permanent source-identifier exhaustion, not a protocol reply. -/
def IssuedBefore (key : Key) (next : Option U32) : Prop :=
  match next with
  | none => True
  | some future => key.occurrence.val < future.val

theorem issued_after (key : Key) :
    IssuedBefore key (U32.checked_add key.occurrence 1#u32) := by
  cases advanced : U32.checked_add key.occurrence 1#u32 with
  | none => trivial
  | some next => exact Issy.Lifecycle.successor_strict key.occurrence next advanced

theorem previously_issued_after (key : Key) (current : U32)
    (prior : IssuedBefore key (some current)) :
    IssuedBefore key (U32.checked_add current 1#u32) := by
  cases advanced : U32.checked_add current 1#u32 with
  | none => trivial
  | some next =>
      exact Nat.lt_trans prior (Issy.Lifecycle.successor_strict current next advanced)

/-- The source issuer's occurrence is independent of the packet's numeric index.
An older issued name cannot equal a newly issued key even when epochs repeat. -/
theorem issued_key_ne (key : Key) (current epoch : U32)
    (prior : IssuedBefore key (some current)) : key ≠ ⟨current, epoch⟩ := by
  intro same
  have equal := congrArg (fun key : Key => key.occurrence.val) same
  exact (Nat.ne_of_lt prior) equal

end Minerva.Verification.DependentPayload.PublicWriterExecution

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.getCell' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.getCell

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.put' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.put

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.at_put' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.at_put

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.other_put' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.other_put

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.put_control' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.put_control

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.put_current' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.put_current

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.put_put' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.put_put

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.cell_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.cell_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.eventFor' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.eventFor

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.enterCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.enterCode

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.storedKey' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.storedKey

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.storedPacket' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.storedPacket

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.key_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.key_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.packet_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.packet_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.replaceBack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.replaceBack

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.replace_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.replace_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.acquireBack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.acquireBack

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.available_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.available_ready

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.acquire_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.acquire_ready

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.available_success_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.available_success_frame

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.available_acquires' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.available_acquires

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.acquire_success_frame' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.acquire_success_frame

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.writeBack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.writeBack

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.releaseBack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.releaseBack

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.consumeBack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.consumeBack

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.write_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.write_valid

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.consume_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.consume_valid

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.completed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.completed

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.check_grant_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.check_grant_ready

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.complete_actual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.complete_actual

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.finish_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.finish_valid

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.restoredStore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.restoredStore

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.enter_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.enter_valid

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.keyMatches' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.keyMatches

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.equal_key_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.equal_key_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.keyMatches_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.keyMatches_some

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.useRequest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.useRequest

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.observe_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.observe_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.use_query_enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.use_query_enter

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.use_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.use_valid

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.completed_frame' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.completed_frame

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.restored_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.restored_frame

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.use_query_unavailable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.use_query_unavailable

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.use_query_bad_observation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.use_query_bad_observation

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.finish_wrong_grant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.finish_wrong_grant

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.idle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.idle

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.held' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.held

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.IssuedBefore' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.IssuedBefore

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.issued_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.issued_after

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.previously_issued_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.previously_issued_after

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExecution.issued_key_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExecution.issued_key_ne
