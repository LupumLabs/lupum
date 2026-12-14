import Minerva.Verification.DependentPayload.PublicWriterExecution

/-! Storage-side equations for the actual generated public writer consumer.
Identifier preparation is distinct from the controller's Return domain. These
laws retain actual owners and backwards functions; they make no native grant,
atomic scheduler or compiler-adequacy assertion. -/

namespace Minerva.Verification.DependentPayload.PublicWriterStorage

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Produced Written Uncertain)
open dependent_writer.public_writer
open _root_.public_controller (Control ReplyCode Boundary)
open PublicWriterExecution

def Room (control : Control) : Prop :=
  control ≠ .Both01 ∧ control ≠ .Both10

/-- The independent source admission result, before Return or producer work. -/
def admission (store : Store) : core.result.Result U32 PreparationError :=
  match store.control with
  | .Both01 | .Both10 => .Err .Full
  | _ => match store.next_occurrence with
    | none => .Err .Exhausted
    | some occurrence => .Ok occurrence

theorem new_exact : Store.new = ok (⟨.Empty, some 0#u32, .Vacant, .Vacant⟩,
    fun _ => ()) := rfl

theorem preparation_exact (store : Store) : preparation store = ok (admission store) := by
  rcases store with ⟨control, counter, left, right⟩
  cases control <;> cases counter <;> rfl

theorem preparation_full (store : Store) (full : ¬ Room store.control) :
    preparation store = ok (.Err .Full) := by
  cases control : store.control <;> simp_all [Room, preparation_exact, admission]

theorem preparation_exhausted (store : Store) (room : Room store.control)
    (exhausted : store.next_occurrence = none) :
    preparation store = ok (.Err .Exhausted) := by
  cases control : store.control <;> simp_all [Room, preparation_exact, admission]

theorem preparation_ready (store : Store) (room : Room store.control) (occurrence : U32)
    (next : store.next_occurrence = some occurrence) :
    preparation store = ok (.Ok occurrence) := by
  cases control : store.control <;> simp_all [Room, preparation_exact, admission]

/-- Failed source preparation returns the complete supplied owner and store.
The actual generated backwards function at that actual result is the identity. -/
theorem install_not_admitted (store : Store) (epoch : U32) (owner : Produced)
    (error : PreparationError) (refused : preparation store = ok (.Err error)) :
    ∃ back, Store.install store epoch owner =
      ok (⟨store, .NotAdmitted error, some owner⟩, back) ∧
      back ⟨store, .NotAdmitted error, some owner⟩ = (store, owner) := by
  simp only [Store.install, refused, bind_tc_ok]
  refine ⟨_, rfl, ?_⟩
  cases store
  cases owner
  rfl

theorem available_total (cell : Cell) : ∃ bit, available cell = ok bit := by
  cases cell with
  | Vacant => exact ⟨false, rfl⟩
  | Held _ => exact ⟨false, rfl⟩
  | Spent _ _ => exact ⟨false, rfl⟩
  | Written _ _ => exact ⟨false, rfl⟩
  | Uncertain _ _ => exact ⟨false, rfl⟩
  | Ready key slot queued owner =>
      cases queued with
      | none => exact ⟨false, rfl⟩
      | some event =>
          by_cases value : event.value = key.occurrence
          · by_cases epoch : event.incarnation = key.epoch
            · cases slot <;>
                simp_all [available, dependent_writer.protocol.dispatch,
                  issy_lifecycle.protocol.dispatch]
              split <;> simp_all
            · simp [available, value, epoch]
          · simp [available, value]

theorem snapshot_total (store : Store) :
    ∃ view, snapshot store = ok view ∧ PublicController.mode view = store.control := by
  obtain ⟨left, first⟩ := available_total store.cell0
  obtain ⟨right, second⟩ := available_total store.cell1
  cases control : store.control <;>
    simp [snapshot, control, first, second, PublicController.mode]

def viewOf (control : Control) (left right : Bool) : _root_.public_controller.Store :=
  match control with
  | .Empty => .Empty
  | .Only0 => .Only0 left
  | .Only1 => .Only1 right
  | .Both01 => .Both01 left right
  | .Both10 => .Both10 left right

theorem snapshot_exact (store : Store) (left right : Bool)
    (first : available store.cell0 = ok left) (second : available store.cell1 = ok right) :
    snapshot store = ok (viewOf store.control left right) := by
  cases control : store.control <;> simp [snapshot, viewOf, control, first, second]

theorem view_mode (control : Control) (left right : Bool) :
    PublicController.mode (viewOf control left right) = control := by
  cases control <;> rfl

/-- Controller Return capacity and finite source identifier preparation are
independent domains; exhaustion is not a protocol response. -/
theorem return_domain (control : Control) (left right : Bool) :
    PublicController.EnvironmentalDomain (viewOf control left right) .Return ↔ Room control := by
  cases control <;> simp [PublicController.EnvironmentalDomain, viewOf, Room,
    PublicController.mode, PublicController.fifo]

def nextSlot : Control → Bool
  | .Only0 => true
  | _ => false

def keepCode (control : Control) : ReplyCode :=
  if nextSlot control then .Keep1 else .Keep0

def afterInstall : Control → Control
  | .Empty => .Only0
  | .Only0 => .Both01
  | .Only1 => .Both10
  | control => control

def installed (store : Store) (epoch occurrence : U32) (owner : Produced) : InstallResult :=
  let key : Key := ⟨occurrence, epoch⟩
  ⟨{ put store (nextSlot store.control)
       (.Ready key (.Active epoch) (some (eventFor key)) owner) with
       control := afterInstall store.control,
       next_occurrence := U32.checked_add occurrence 1#u32 },
    .Kept (keepCode store.control) key, none⟩

/-- Every admitted Return installs its actual owner in the chooser's free slot.
No assumption about a whole successful install is supplied to this theorem. -/
theorem install_ready (store : Store) (epoch occurrence : U32) (owner : Produced)
    (room : Room store.control) (next : store.next_occurrence = some occurrence)
    (free : getCell store (nextSlot store.control) = .Vacant) :
    ∃ back, Store.install store epoch owner = ok (installed store epoch occurrence owner, back) ∧
      back (installed store epoch occurrence owner) = (store, owner) := by
  rcases store with ⟨control, counter, left, right⟩
  obtain ⟨bit0, open0⟩ := available_total left
  obtain ⟨bit1, open1⟩ := available_total right
  cases control <;> simp only [Room, nextSlot, getCell, Bool.false_eq_true, if_false,
    if_true] at room next free
  all_goals try exact False.elim (room.1 rfl)
  all_goals try exact False.elim (room.2 rfl)
  all_goals cases next
  all_goals cases free
  all_goals
    cases owner
    simp [Store.install, preparation, snapshot, open0, open1, bind_tc_ok,
      _root_.public_controller.observe, _root_.public_controller.choose,
      _root_.public_controller.next_control, cell, vacant, replace_cell, lift,
      installed, put, nextSlot, afterInstall, keepCode, eventFor]

theorem installed_selected (store : Store) (epoch occurrence : U32) (owner : Produced) :
    getCell (installed store epoch occurrence owner).store (nextSlot store.control) =
      .Ready ⟨occurrence, epoch⟩ (.Active epoch) (some (eventFor ⟨occurrence, epoch⟩)) owner := by
  cases choice : nextSlot store.control <;> simp [installed, put, choice, getCell]

theorem installed_other (store : Store) (epoch occurrence : U32) (owner : Produced) :
    getCell (installed store epoch occurrence owner).store (!(nextSlot store.control)) =
      getCell store (!(nextSlot store.control)) := by
  cases choice : nextSlot store.control <;> simp [installed, put, choice, getCell]

theorem installed_control_issuer (store : Store) (epoch occurrence : U32) (owner : Produced) :
    (installed store epoch occurrence owner).store.control = afterInstall store.control ∧
    (installed store epoch occurrence owner).store.next_occurrence =
      U32.checked_add occurrence 1#u32 := by
  exact ⟨rfl, rfl⟩

theorem installed_fifo (control : Control) (room : Room control) :
    PublicController.fifo (afterInstall control) =
      PublicController.fifo control ++ [nextSlot control] := by
  cases control <;> simp_all [Room, PublicController.fifo, afterInstall, nextSlot]

/-- No producer call is made after source admission failure: allowance and source
scalar are returned unchanged by the actual generated backwards function. -/
theorem produce_not_admitted (store : Store) (epoch : U32)
    (input : dependent_writer.collection.Input) (capacity index remaining : Usize)
    (scalar : U32) (error : PreparationError)
    (refused : preparation store = ok (.Err error)) :
    ∃ back, produce_install store epoch input capacity index remaining scalar =
      ok (.NotAdmitted store error, back, remaining) ∧
      back (.NotAdmitted store error) = (store, scalar) := by
  simp only [produce_install, refused, bind_tc_ok]
  exact ⟨_, rfl, rfl⟩

theorem produce_refused (store : Store) (epoch occurrence : U32)
    (input : dependent_writer.collection.Input) (capacity index remaining final : Usize)
    (scalar : U32) (error : dependent_writer.continuation.Error)
    (producerBack : core.result.Result Produced dependent_writer.continuation.Error → U32)
    (prepared : preparation store = ok (.Ok occurrence))
    (producer : dependent_writer.produce input capacity index remaining scalar =
      ok (.Err error, producerBack, final)) :
    ∃ back, produce_install store epoch input capacity index remaining scalar =
      ok (.Refused store error, back, final) ∧
      back (.Refused store error) = (store, producerBack (.Err error)) := by
  simp only [produce_install, prepared, producer, bind_tc_ok]
  exact ⟨_, rfl, rfl⟩

def close (slot : issy_lifecycle.protocol.Slot) (epoch : U32) :
    Bool × issy_lifecycle.protocol.Slot :=
  match slot with
  | .Active current => if current = epoch then (true, .Retiring current) else (false, slot)
  | _ => (false, slot)

theorem close_exact (slot : issy_lifecycle.protocol.Slot) (epoch : U32) :
    issy_lifecycle.protocol.retire slot epoch = ok (close slot epoch) := by
  cases slot <;> simp [issy_lifecycle.protocol.retire, close]
  split <;> rfl

def revoked : Cell → Cell
  | .Ready key slot queued owner =>
      let closed := close slot key.epoch
      .Ready key closed.2 (if closed.1 then none else queued) owner
  | cell => cell

/-- Closing the modeled gate preserves the complete owner and can reconstruct
the exact prior cell through the generated backwards function. -/
theorem revoke_exact (cell : Cell) :
    ∃ back, revoke_cell cell = ok (revoked cell, back) ∧ back (revoked cell) = cell := by
  cases cell with
  | Ready key slot queued owner =>
      cases owner
      simp only [revoke_cell, dependent_writer.protocol.retire, close_exact, bind_tc_ok]
      cases closed : close slot key.epoch
      rename_i bit after
      cases bit <;> simp [revoked, closed]
  | Written key owner => cases owner; exact ⟨_, rfl, rfl⟩
  | Uncertain key owner => cases owner; exact ⟨_, rfl, rfl⟩
  | _ => exact ⟨_, rfl, rfl⟩

theorem revoked_key_packet (cell : Cell) :
    storedKey (revoked cell) = storedKey cell ∧
      storedPacket (revoked cell) = storedPacket cell := by
  cases cell <;> simp [revoked, storedKey, storedPacket]

theorem revoked_unavailable (cell : Cell) : available (revoked cell) = ok false := by
  cases cell with
  | Ready key slot queued owner =>
      cases slot with
      | Active current =>
          by_cases same : current = key.epoch
          · simp [revoked, close, same, available]
          · cases queued with
            | none => simp [revoked, close, same, available]
            | some event =>
                by_cases value : event.value = key.occurrence
                · by_cases epoch : event.incarnation = key.epoch <;>
                    simp_all [revoked, close, available, dependent_writer.protocol.dispatch,
                      issy_lifecycle.protocol.dispatch]
                · simp [revoked, close, same, available, value]
      | _ => cases queued <;>
          simp [revoked, close, available, dependent_writer.protocol.dispatch,
            issy_lifecycle.protocol.dispatch]
  | _ => rfl

def maintained (store : Store) (first second : Bool) : MaintainResult :=
  ⟨{ store with
      cell0 := (if first then revoked store.cell0 else store.cell0),
      cell1 := (if second then revoked store.cell1 else store.cell1) }, .Tick⟩

theorem maintain_exact (store : Store) (first second : Bool) :
    ∃ back, Store.maintain store first second = ok (maintained store first second, back) ∧
      back (maintained store first second) = store := by
  obtain ⟨back0, closed0, restored0⟩ := revoke_exact store.cell0
  obtain ⟨back1, closed1, restored1⟩ := revoke_exact store.cell1
  cases first <;> cases second <;>
    simp [Store.maintain, closed0, closed1, maintained,
      _root_.public_controller.choose, _root_.public_controller.next_control, restored0, restored1]

theorem maintained_control_issuer (store : Store) (first second : Bool) :
    (maintained store first second).store.control = store.control ∧
      (maintained store first second).store.next_occurrence = store.next_occurrence := by
  exact ⟨rfl, rfl⟩

theorem maintained_key_packet (store : Store) (first second selected : Bool) :
    storedKey (getCell (maintained store first second).store selected) =
        storedKey (getCell store selected) ∧
      storedPacket (getCell (maintained store first second).store selected) =
        storedPacket (getCell store selected) := by
  cases selected <;> cases first <;> cases second <;>
    simp [maintained, getCell, revoked_key_packet]

def removal : Cell → core.result.Result Retired Cell
  | .Vacant => .Err .Vacant
  | .Held key => .Err (.Held key)
  | .Ready key slot queued owner =>
      .Ok ⟨key, .Pending owner (close slot key.epoch).2 queued⟩
  | .Spent key packet => .Ok ⟨key, .Packet packet⟩
  | .Written key owner => .Ok ⟨key, .Written owner⟩
  | .Uncertain key owner => .Ok ⟨key, .Uncertain owner⟩

theorem remove_exact (cell : Cell) :
    ∃ back, remove cell = ok (removal cell, back) ∧ back (removal cell) = cell := by
  cases cell with
  | Ready key slot queued owner =>
      cases owner
      cases closed : close slot key.epoch
      simp [remove, dependent_writer.protocol.retire, close_exact, removal, closed]
  | Written key owner => cases owner; exact ⟨_, rfl, rfl⟩
  | Uncertain key owner => cases owner; exact ⟨_, rfl, rfl⟩
  | _ => exact ⟨_, rfl, rfl⟩

theorem removal_refused (cell after : Cell) (refused : removal cell = .Err after) :
    after = cell := by
  cases cell <;> simp_all [removal]

def retiredPacket (removed : Retired) : Packet :=
  match removed.owner with
  | .Pending owner _ _ => owner.packet
  | .Written owner => owner.packet
  | .Uncertain owner => owner.packet
  | .Packet packet => packet

theorem removal_key_packet (cell : Cell) (removed : Retired)
    (success : removal cell = .Ok removed) :
    storedKey cell = some removed.key ∧ storedPacket cell = some (retiredPacket removed) := by
  cases cell <;> simp [removal] at success
  all_goals cases success; exact ⟨rfl, rfl⟩

def oldest : Control → Option Bool
  | .Empty => none
  | .Only0 | .Both01 => some false
  | .Only1 | .Both10 => some true

def dropCode (selected : Bool) : ReplyCode := if selected then .Drop1 else .Drop0

def afterRetire : Control → Control
  | .Both01 => .Only1
  | .Both10 => .Only0
  | _ => .Empty

def retired (store : Store) : RetireResult :=
  match oldest store.control with
  | none => ⟨store, .Empty, none⟩
  | some selected => match removal (getCell store selected) with
    | .Ok removed =>
        ⟨{ put store selected .Vacant with control := afterRetire store.control },
          .Dropped (dropCode selected), some removed⟩
    | .Err after => ⟨put store selected after, .Inconsistent, none⟩

/-- Complete finite phase coverage: retirement returns the exact removed owner
or restores the refused cell, with the generated callback recovering its input. -/
theorem retire_exact (store : Store) :
    ∃ back, Store.retire_oldest store = ok (retired store, back) ∧
      back (retired store) = store := by
  rcases store with ⟨control, counter, left, right⟩
  obtain ⟨bit0, open0⟩ := available_total left
  obtain ⟨bit1, open1⟩ := available_total right
  obtain ⟨back0, removed0, restored0⟩ := remove_exact left
  obtain ⟨back1, removed1, restored1⟩ := remove_exact right
  cases control
  all_goals
    simp only [Store.retire_oldest, snapshot, open0, open1, bind_tc_ok, uncurry_apply_pair,
      _root_.public_controller.observe, _root_.public_controller.choose,
      _root_.public_controller.next_control, replace_exact, getCell, put,
      Bool.false_eq_true, if_false, if_true]
  all_goals try exact ⟨_, rfl, rfl⟩
  all_goals cases out0 : removal left <;> cases out1 : removal right
  all_goals
    simp only [out0] at restored0
    simp only [out1] at restored1
    simp only [removed0, removed1, out0, out1, bind_tc_ok, uncurry_apply_pair,
      retired, oldest, getCell, put, dropCode, afterRetire,
      Bool.false_eq_true, if_false, if_true]
    refine ⟨_, rfl, ?_⟩
    simp only [replaceBack, getCell, put, Bool.false_eq_true, if_false, if_true,
      restored0, restored1]

theorem retired_issuer (store : Store) :
    (retired store).store.next_occurrence = store.next_occurrence := by
  unfold retired
  split
  · rfl
  · split <;> cases ‹Bool› <;> rfl

theorem retired_other (store : Store) (selected : Bool)
    (selectedOldest : oldest store.control = some selected) :
    getCell (retired store).store (!selected) = getCell store (!selected) := by
  simp only [retired, selectedOldest]
  cases removal (getCell store selected) <;> cases selected <;> rfl

theorem retired_refusal_store (store : Store) (selected : Bool) (after : Cell)
    (selectedOldest : oldest store.control = some selected)
    (refused : removal (getCell store selected) = .Err after) :
    retired store = ⟨store, .Inconsistent, none⟩ := by
  have same := removal_refused (getCell store selected) after refused
  simp [retired, selectedOldest, refused, same, put_current]

theorem retired_success (store : Store) (selected : Bool) (removed : Retired)
    (selectedOldest : oldest store.control = some selected)
    (success : removal (getCell store selected) = .Ok removed) :
    (retired store).removed = some removed ∧
      (retired store).reply = .Dropped (dropCode selected) ∧
      (retired store).store.control = afterRetire store.control ∧
      getCell (retired store).store selected = .Vacant ∧
      storedKey (getCell store selected) = some removed.key ∧
      storedPacket (getCell store selected) = some (retiredPacket removed) := by
  obtain ⟨key, packet⟩ := removal_key_packet (getCell store selected) removed success
  have whole : retired store =
      ⟨{ put store selected .Vacant with control := afterRetire store.control },
        .Dropped (dropCode selected), some removed⟩ := by
    simp only [retired, selectedOldest, success]
  rw [whole]
  refine ⟨rfl, rfl, rfl, ?_, key, packet⟩
  cases selected <;> rfl

theorem retired_fifo (store : Store) (removed : Retired)
    (success : (retired store).removed = some removed) :
    PublicController.fifo (retired store).store.control =
      (PublicController.fifo store.control).tail := by
  cases control : store.control <;>
    simp only [retired, control, oldest, getCell] at success ⊢
  · cases success
  all_goals split at success
  all_goals simp_all [PublicController.fifo, afterRetire]

/-- A prepared actual producer return is installed by the source computation;
the producer's real allowance and backwards callback are preserved. -/
theorem produce_installed (store : Store) (epoch occurrence : U32)
    (input : dependent_writer.collection.Input) (capacity index remaining final : Usize)
    (scalar : U32) (owner : Produced)
    (producerBack : core.result.Result Produced dependent_writer.continuation.Error → U32)
    (room : Room store.control) (next : store.next_occurrence = some occurrence)
    (free : getCell store (nextSlot store.control) = .Vacant)
    (producer : dependent_writer.produce input capacity index remaining scalar =
      ok (.Ok owner, producerBack, final)) :
    ∃ back, produce_install store epoch input capacity index remaining scalar =
      ok (.Installed (installed store epoch occurrence owner), back, final) ∧
      back (.Installed (installed store epoch occurrence owner)) =
        (store, producerBack (.Ok owner)) := by
  obtain ⟨installBack, installEq, restored⟩ := install_ready store epoch occurrence owner room next free
  have prepared := preparation_ready store room occurrence next
  simp only [produce_install, prepared, producer, bind_tc_ok, uncurry_apply_pair, installEq]
  refine ⟨_, rfl, ?_⟩
  simp only [installed] at restored ⊢
  rw [restored]

/-- The one source scalar restored after using the selected original owner.
Packet and capability are retained exactly. -/
def withResource (owner : Produced) (latest : U32) : Produced :=
  { owner with writer := { owner.writer with resource := latest } }

theorem withResource_fields (owner : Produced) (latest : U32) :
    (withResource owner latest).packet = owner.packet ∧
      (withResource owner latest).writer.capability = owner.writer.capability ∧
      (withResource owner latest).writer.resource = latest := by
  exact ⟨rfl, rfl, rfl⟩

/-- The actual install callback transports a change to only the selected
owner's scalar, with all other output cells left at their actual result. -/
theorem install_resource (store : Store) (epoch occurrence : U32) (owner : Produced)
    (latest : U32) (room : Room store.control)
    (next : store.next_occurrence = some occurrence)
    (free : getCell store (nextSlot store.control) = .Vacant) :
    ∃ back, Store.install store epoch owner = ok (installed store epoch occurrence owner, back) ∧
      back (installed store epoch occurrence (withResource owner latest)) =
        (store, withResource owner latest) := by
  rcases store with ⟨control, counter, left, right⟩
  obtain ⟨bit0, open0⟩ := available_total left
  obtain ⟨bit1, open1⟩ := available_total right
  cases control <;> simp only [Room, nextSlot, getCell, Bool.false_eq_true, if_false,
    if_true] at room next free
  all_goals try exact False.elim (room.1 rfl)
  all_goals try exact False.elim (room.2 rfl)
  all_goals cases next
  all_goals cases free
  all_goals
    cases owner
    simp [Store.install, preparation, snapshot, open0, open1, bind_tc_ok,
      _root_.public_controller.observe, _root_.public_controller.choose,
      _root_.public_controller.next_control, cell, vacant, replace_cell, lift,
      installed, put, nextSlot, afterInstall, keepCode, eventFor, withResource]

theorem install_resource_back (store : Store) (epoch occurrence : U32) (owner : Produced)
    (latest : U32) (room : Room store.control)
    (next : store.next_occurrence = some occurrence)
    (free : getCell store (nextSlot store.control) = .Vacant)
    (back : InstallResult → Store × Produced)
    (actual : Store.install store epoch owner = ok (installed store epoch occurrence owner, back)) :
    back (installed store epoch occurrence (withResource owner latest)) =
      (store, withResource owner latest) := by
  obtain ⟨sourceBack, source, restored⟩ := install_resource store epoch occurrence owner latest room next free
  have same : sourceBack = back := congrArg Prod.snd (Result.ok.inj (source.symm.trans actual))
  simpa only [same] using restored

/-- The same selected scalar then passes through the original producer callback;
the generated producer allowance remains its actual returned allowance. -/
theorem produce_resource (store : Store) (epoch occurrence : U32)
    (input : dependent_writer.collection.Input) (capacity index remaining final : Usize)
    (scalar latest : U32) (owner : Produced)
    (producerBack : core.result.Result Produced dependent_writer.continuation.Error → U32)
    (room : Room store.control) (next : store.next_occurrence = some occurrence)
    (free : getCell store (nextSlot store.control) = .Vacant)
    (producer : dependent_writer.produce input capacity index remaining scalar =
      ok (.Ok owner, producerBack, final)) :
    ∃ back, produce_install store epoch input capacity index remaining scalar =
      ok (.Installed (installed store epoch occurrence owner), back, final) ∧
      back (.Installed (installed store epoch occurrence (withResource owner latest))) =
        (store, producerBack (.Ok (withResource owner latest))) := by
  obtain ⟨installBack, installEq, restored⟩ := install_resource store epoch occurrence owner latest room next free
  have prepared := preparation_ready store room occurrence next
  simp only [produce_install, prepared, producer, bind_tc_ok, uncurry_apply_pair, installEq]
  refine ⟨_, rfl, ?_⟩
  simp only [installed, withResource] at restored ⊢
  rw [restored]

theorem produce_resource_back (store : Store) (epoch occurrence : U32)
    (input : dependent_writer.collection.Input) (capacity index remaining final : Usize)
    (scalar latest : U32) (owner : Produced)
    (producerBack : core.result.Result Produced dependent_writer.continuation.Error → U32)
    (room : Room store.control) (next : store.next_occurrence = some occurrence)
    (free : getCell store (nextSlot store.control) = .Vacant)
    (producer : dependent_writer.produce input capacity index remaining scalar =
      ok (.Ok owner, producerBack, final))
    (back : ProduceResult → Store × U32)
    (actual : produce_install store epoch input capacity index remaining scalar =
      ok (.Installed (installed store epoch occurrence owner), back, final)) :
    back (.Installed (installed store epoch occurrence (withResource owner latest))) =
      (store, producerBack (.Ok (withResource owner latest))) := by
  obtain ⟨sourceBack, source, restored⟩ := produce_resource store epoch occurrence input capacity index
    remaining final scalar latest owner producerBack room next free producer
  have same : sourceBack = back :=
    congrArg (fun pair => pair.2.1) (Result.ok.inj (source.symm.trans actual))
  simpa only [same] using restored

end Minerva.Verification.DependentPayload.PublicWriterStorage

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.Room' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.Room

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.admission' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.admission

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.new_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.new_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_full' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_full

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_exhausted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_exhausted

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_ready' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.preparation_ready

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.install_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.install_not_admitted

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.available_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.available_total

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.snapshot_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.snapshot_total

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.viewOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.viewOf

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.snapshot_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.snapshot_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.view_mode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.view_mode

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.return_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.return_domain

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.nextSlot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.nextSlot

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.keepCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.keepCode

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.afterInstall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.afterInstall

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.installed

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.install_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.install_ready

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.installed_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.installed_selected

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.installed_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.installed_other

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.installed_control_issuer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.installed_control_issuer

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.installed_fifo' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.installed_fifo

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.produce_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.produce_not_admitted

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.produce_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.produce_refused

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.close' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.close

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.close_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.close_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.revoked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.revoked

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.revoke_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.revoke_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.revoked_key_packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.revoked_key_packet

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.revoked_unavailable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.revoked_unavailable

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.maintained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.maintained

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.maintain_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.maintain_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.maintained_control_issuer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.maintained_control_issuer

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.maintained_key_packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.maintained_key_packet

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.removal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.removal

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.remove_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.remove_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.removal_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.removal_refused

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retiredPacket' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retiredPacket

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.removal_key_packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.removal_key_packet

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.oldest' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.oldest

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.dropCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.dropCode

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.afterRetire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.afterRetire

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retired' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retired

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retire_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retire_exact

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retired_issuer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retired_issuer

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retired_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retired_other

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retired_refusal_store' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retired_refusal_store

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retired_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retired_success

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.retired_fifo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.retired_fifo

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.produce_installed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.produce_installed

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.withResource' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.withResource

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.withResource_fields' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.withResource_fields

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.install_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.install_resource

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.install_resource_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.install_resource_back

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.produce_resource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.produce_resource

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterStorage.produce_resource_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterStorage.produce_resource_back
