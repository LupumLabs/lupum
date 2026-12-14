import DependentPayload.Writer.Types
import DependentPayload.ContinuationFormation

/-!
A closed write-once and release phase model. Events retain the complete generated
packet. The phases describe logical obligations, not native access or scheduling.
-/

namespace Minerva.Verification.DependentPayload.WriterModel

open Aeneas Aeneas.Std
open dependent_payload.continuation dependent_payload.collection
open dependent_writer (Packet)

theorem coordinate_bound (completion : Completion) :
    (_root_.DependentPayload.Continuation.decode completion.advanced).2.val ≤ 3 := by
  have dimension := (_root_.DependentPayload.Continuation.decode completion.advanced).1.isLt
  have coordinate := (_root_.DependentPayload.Continuation.decode completion.advanced).2.isLt
  omega

/-- The stored numeral is the actual child coordinate, independent of the old store. -/
def numeral (completion : Completion) : U32 :=
  U32.ofNatCore (_root_.DependentPayload.Continuation.decode completion.advanced).2.val (by
    have bound := coordinate_bound completion
    change _ < 4294967296
    omega)

theorem numeral_val (completion : Completion) :
    (numeral completion).val =
      (_root_.DependentPayload.Continuation.decode completion.advanced).2.val :=
  U32.ofNatCore_val_eq _

inductive State where
  | pending (packet : Packet) (oldStore : U32)
  | written (packet : Packet)
  | released (packet : Packet)

def State.packet : State → Packet
  | .pending packet _ | .written packet | .released packet => packet

def State.store : State → U32
  | .pending _ oldStore => oldStore
  | .written packet | .released packet => numeral packet.completion

inductive Event where
  | write (packet : Packet)
  | release (packet : Packet)

def Event.packet : Event → Packet
  | .write packet | .release packet => packet

inductive Step : State → Event → State → Prop where
  | write (packet : Packet) (oldStore : U32) :
      Step (.pending packet oldStore) (.write packet) (.written packet)
  | release (packet : Packet) : Step (.written packet) (.release packet) (.released packet)

/-- Histories keep event order and the full packet at every transition. -/
inductive Run : State → List Event → State → Prop where
  | nil (state : State) : Run state [] state
  | cons {first middle last : State} {event : Event} {word : List Event}
      (step : Step first event middle) (rest : Run middle word last) :
      Run first (event :: word) last

def Checked (input : Input) (packet : Packet) : Prop :=
  _root_.DependentPayload.Continuation.Checked input packet.index packet.completion

theorem checked_slot {input : Input} {packet : Packet} (checked : Checked input packet) :
    packet.completion.collected.values.val[packet.index.val]? = some packet.completion.selected :=
  checked.2.1

private theorem transported_val {first second : Fin 3} (same : first = second)
    (value : Fin (first.val + 2)) : (same ▸ value).val = value.val := by
  cases same
  rfl

theorem checked_numeral {input : Input} {packet : Packet} (checked : Checked input packet) :
    (numeral packet.completion).val = checked.value.val := by
  rw [numeral_val]
  unfold _root_.DependentPayload.Continuation.Checked.value
  exact (transported_val _ _).symm

theorem step_packet {first last : State} {event : Event} (step : Step first event last) :
    last.packet = first.packet ∧ event.packet = first.packet := by
  cases step <;> exact ⟨rfl, rfl⟩

theorem step_store {first last : State} {event : Event} (step : Step first event last) :
    last.store = numeral first.packet.completion := by
  cases step <;> rfl

theorem run_packet {first last : State} {word : List Event} (run : Run first word last) :
    last.packet = first.packet := by
  induction run with
  | nil _ => rfl
  | cons step _ ih => exact ih.trans (step_packet step).1

theorem run_events {first last : State} {word : List Event} (run : Run first word last) :
    ∀ event ∈ word, event.packet = first.packet := by
  induction run with
  | nil _ => simp
  | cons step _ ih =>
      intro event member
      rcases List.mem_cons.mp member with head | tail
      · subst event
        exact (step_packet step).2
      · exact (ih event tail).trans (step_packet step).1

theorem run_checked {input : Input} {first last : State} {word : List Event}
    (checked : Checked input first.packet) (run : Run first word last) :
    Checked input last.packet := by
  rw [run_packet run]
  exact checked

/-- Every prefix is classified, including the empty and unfinished histories. -/
theorem run_pending_iff (packet : Packet) (oldStore : U32) (word : List Event) (last : State) :
    Run (.pending packet oldStore) word last ↔
      (word = [] ∧ last = .pending packet oldStore) ∨
      (word = [.write packet] ∧ last = .written packet) ∨
      (word = [.write packet, .release packet] ∧ last = .released packet) := by
  constructor
  · intro run
    cases run with
    | nil _ => exact Or.inl ⟨rfl, rfl⟩
    | cons step rest =>
        cases step
        cases rest with
        | nil _ => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | cons step rest =>
            cases step
            cases rest with
            | nil _ => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            | cons step _ => cases step
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .nil _
    · exact .cons (.write packet oldStore) (.nil _)
    · exact .cons (.write packet oldStore) (.cons (.release packet) (.nil _))

theorem run_store {packet : Packet} {oldStore : U32} {word : List Event} {last : State}
    (run : Run (.pending packet oldStore) word last) :
    last.store = if word.isEmpty then oldStore else numeral packet.completion := by
  rcases (run_pending_iff packet oldStore word last).mp run with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

def writeCount (word : List Event) : Nat :=
  word.countP (fun event => match event with | .write _ => true | .release _ => false)

theorem write_once {packet : Packet} {oldStore : U32} {word : List Event} {last : State}
    (run : Run (.pending packet oldStore) word last) : writeCount word ≤ 1 := by
  rcases (run_pending_iff packet oldStore word last).mp run with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [writeCount]

/-- An unfinished obligation includes the packet that the next event must retain. -/
def State.obligation : State → Option Event
  | .pending packet _ => some (.write packet)
  | .written packet => some (.release packet)
  | .released _ => none

theorem step_obligation {first last : State} {event : Event} (step : Step first event last) :
    first.obligation = some event := by
  cases step <;> rfl

def Enabled (state : State) : Prop := ∃ event next, Step state event next

def Terminal (state : State) : Prop := ∀ event next, ¬ Step state event next

def Final (state : State) : Prop := ∃ packet, state = .released packet

theorem written_enabled (packet : Packet) : Enabled (.written packet) :=
  ⟨.release packet, .released packet, .release packet⟩

theorem enabled_iff (state : State) : Enabled state ↔ state.obligation ≠ none := by
  cases state with
  | pending packet oldStore =>
      constructor
      · intro _ impossible
        cases impossible
      · intro _
        exact ⟨.write packet, .written packet, .write packet oldStore⟩
  | written packet =>
      constructor
      · intro _ impossible
        cases impossible
      · intro _
        exact written_enabled packet
  | released packet =>
      constructor
      · rintro ⟨_, _, step⟩
        cases step
      · intro impossible
        exact False.elim (impossible rfl)

/-- Terminality means release in this closed fragment, not native completion. -/
theorem terminal_iff_final (state : State) : Terminal state ↔ Final state := by
  cases state with
  | pending packet oldStore =>
      constructor
      · intro terminal
        exact False.elim (terminal _ _ (.write packet oldStore))
      · rintro ⟨_, impossible⟩
        cases impossible
  | written packet =>
      constructor
      · intro terminal
        exact False.elim (terminal _ _ (.release packet))
      · rintro ⟨_, impossible⟩
        cases impossible
  | released packet =>
      constructor
      · intro _
        exact ⟨packet, rfl⟩
      · intro _ _ _ step
        cases step

theorem written_not_terminal (packet : Packet) : ¬ Terminal (.written packet) := by
  intro terminal
  exact terminal _ _ (.release packet)

theorem complete (packet : Packet) (oldStore : U32) :
    Run (.pending packet oldStore) [.write packet, .release packet] (.released packet) :=
  .cons (.write packet oldStore) (.cons (.release packet) (.nil _))

end Minerva.Verification.DependentPayload.WriterModel

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.coordinate_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.coordinate_bound

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.numeral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.numeral

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.numeral_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.numeral_val

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.State' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.State

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.State.packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.State.packet

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.State.store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.State.store

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Event' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Event

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Event.packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Event.packet

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Step

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Run

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Checked

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.checked_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.checked_slot

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.checked_numeral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.checked_numeral

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.step_packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.step_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.step_store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.step_store

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.run_packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.run_packet

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.run_events' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.run_events

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.run_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.run_checked

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.run_pending_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.run_pending_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.run_store' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.run_store

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.writeCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.writeCount

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.write_once' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.write_once

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.State.obligation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.State.obligation

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.step_obligation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.step_obligation

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Enabled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Enabled

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Terminal

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.Final' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.Final

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.written_enabled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.written_enabled

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.enabled_iff

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.terminal_iff_final' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.terminal_iff_final

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.written_not_terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.written_not_terminal

/-- info: 'Minerva.Verification.DependentPayload.WriterModel.complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterModel.complete
