import Desc.PreparedObserved

/-! Typed local semantics for the scalar increment fragment before erasure.
The untouched frame is opaque. Native local projection, alias exclusion, and
closure of the moved receiver's loan remain separate obligations. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Increment

inductive Slot (T : Type) where
  | dead
  | uninit
  | live (value : T)

inductive Local where
  | condition | returned | receiver | argument | offset | temporary
  deriving DecidableEq

inductive Fault where
  | deadLocal (place : Local)
  | liveLocal (place : Local)
  | emptyTemporary
  | arithmetic (error : Error)
  | missingContinuation

inductive Instruction where
  | retire (place : Local)
  | addOne
  | moveIndex
  | continueLoop
  deriving DecidableEq

/-- The cursor is initialized; each other local retains its storage state. -/
structure State (Reference Frame : Type) where
  index : Usize
  condition : Slot Bool
  returned : Slot Unit
  receiver : Slot Reference
  argument : Slot desc.Event
  offset : Slot Usize
  temporary : Slot Usize
  frame : Frame

/-- Dropless scalar storage can end before or after its value moves. -/
def Slot.retire {T : Type} (place : Local) : Slot T → Except Fault (Slot T)
  | .dead => .error (.deadLocal place)
  | .uninit | .live _ => .ok .dead

/-- This fragment does not interpret destruction of a retained operand. -/
def Slot.retireMoved {T : Type} (place : Local) : Slot T → Except Fault (Slot T)
  | .dead => .error (.deadLocal place)
  | .uninit => .ok .dead
  | .live _ => .error (.liveLocal place)

def State.retire {Reference Frame : Type} (s : State Reference Frame) (place : Local) :
    Except Fault (State Reference Frame) := do
  match place with
  | .condition => return { s with condition := ← s.condition.retire place }
  | .returned => return { s with returned := ← s.returned.retire place }
  | .receiver => return { s with receiver := ← s.receiver.retireMoved place }
  | .argument => return { s with argument := ← s.argument.retireMoved place }
  | .offset => return { s with offset := ← s.offset.retire place }
  | .temporary => return { s with temporary := ← s.temporary.retire place }

inductive Configuration (Reference Frame : Type) where
  | running (code : List Instruction) (state : State Reference Frame)
  | guard (state : State Reference Frame)
  | failed (fault : Fault) (state : State Reference Frame)
  | diverging (state : State Reference Frame)

def Configuration.state {Reference Frame : Type} : Configuration Reference Frame → State Reference Frame
  | .running _ s | .guard s | .failed _ s | .diverging s => s

/-- Scalar failure retains the world after preceding cleanup, before assignment. -/
def advance {Reference Frame : Type} : Configuration Reference Frame → Option (Configuration Reference Frame)
  | .guard _ | .failed _ _ => none
  | .diverging s => some (.diverging s)
  | .running [] s => some (.failed .missingContinuation s)
  | .running (instruction :: rest) s => some <| match instruction with
    | .retire place => match s.retire place with
      | .ok after => .running rest after
      | .error fault => .failed fault s
    | .addOne => match s.temporary with
      | .dead => .failed (.deadLocal .temporary) s
      | .uninit | .live _ => match s.index + 1#usize with
        | .ok next => .running rest { s with temporary := .live next }
        | .fail error => .failed (.arithmetic error) s
        | .div => .diverging s
    | .moveIndex => match s.temporary with
      | .dead => .failed (.deadLocal .temporary) s
      | .uninit => .failed .emptyTemporary s
      | .live next => .running rest { s with index := next, temporary := .uninit }
    | .continueLoop => .guard s

def Step {Reference Frame : Type} (before after : Configuration Reference Frame) : Prop :=
  advance before = some after

/-- `_4`, `_9`, and `_10` have moved; `_8` contains the push return. -/
def entry {Reference Frame : Type} (index : Usize) (frame : Frame) : State Reference Frame where
  index := index
  condition := .uninit
  returned := .live ()
  receiver := .uninit
  argument := .uninit
  offset := .live index
  temporary := .uninit
  frame := frame

def cleaned {Reference Frame : Type} (index : Usize) (frame : Frame) : State Reference Frame where
  index := index
  condition := .uninit
  returned := .dead
  receiver := .dead
  argument := .dead
  offset := .dead
  temporary := .uninit
  frame := frame

def finished {Reference Frame : Type} (index : Usize) (frame : Frame) : State Reference Frame :=
  { cleaned index frame with condition := .dead }

theorem step_deterministic {Reference Frame : Type} {before left right : Configuration Reference Frame}
    (first : Step before left) (second : Step before right) : left = right :=
  Option.some.inj (first.symm.trans second)

theorem guard_stops {Reference Frame : Type} (s : State Reference Frame)
    (next : Configuration Reference Frame) : ¬ Step (.guard s) next := by
  simp [Step, advance]

theorem failure_stops {Reference Frame : Type} (fault : Fault) (s : State Reference Frame)
    (next : Configuration Reference Frame) : ¬ Step (.failed fault s) next := by
  simp [Step, advance]

theorem State.retire_frame {Reference Frame : Type} {s after : State Reference Frame} {place : Local}
    (retired : s.retire place = .ok after) : after.frame = s.frame := by
  cases place with
  | condition =>
    cases stored : s.condition <;> simp [State.retire, Slot.retire, stored] at retired <;> cases retired <;> rfl
  | returned =>
    cases stored : s.returned <;> simp [State.retire, Slot.retire, stored] at retired <;> cases retired <;> rfl
  | receiver =>
    cases stored : s.receiver <;> simp [State.retire, Slot.retireMoved, stored] at retired
    cases retired
    rfl
  | argument =>
    cases stored : s.argument <;> simp [State.retire, Slot.retireMoved, stored] at retired
    cases retired
    rfl
  | offset =>
    cases stored : s.offset <;> simp [State.retire, Slot.retire, stored] at retired <;> cases retired <;> rfl
  | temporary =>
    cases stored : s.temporary <;> simp [State.retire, Slot.retire, stored] at retired <;> cases retired <;> rfl

theorem step_frame {Reference Frame : Type} {before after : Configuration Reference Frame}
    (step : Step before after) : after.state.frame = before.state.frame := by
  cases before with
  | guard s => simp [Step, advance] at step
  | failed fault s => simp [Step, advance] at step
  | diverging s =>
    simp only [Step, advance, Option.some.injEq] at step
    subst after
    rfl
  | running code s =>
    cases code with
    | nil =>
      simp only [Step, advance, Option.some.injEq] at step
      subst after
      rfl
    | cons instruction rest =>
      cases instruction with
      | retire place =>
        cases retired : s.retire place with
        | error fault =>
          simp only [Step, advance, retired, Option.some.injEq] at step
          subst after
          rfl
        | ok result =>
          simp only [Step, advance, retired, Option.some.injEq] at step
          subst after
          exact State.retire_frame retired
      | addOne =>
        cases stored : s.temporary with
        | dead =>
          simp only [Step, advance, stored, Option.some.injEq] at step
          subst after
          rfl
        | uninit =>
          cases scalar : s.index + 1#usize <;>
            simp only [Step, advance, stored, scalar, Option.some.injEq] at step <;> subst after <;> rfl
        | live _ =>
          cases scalar : s.index + 1#usize <;>
            simp only [Step, advance, stored, scalar, Option.some.injEq] at step <;> subst after <;> rfl
      | moveIndex =>
        cases stored : s.temporary <;> simp only [Step, advance, stored, Option.some.injEq] at step <;> subst after <;> rfl
      | continueLoop =>
        simp only [Step, advance, Option.some.injEq] at step
        subst after
        rfl

end Desc.Prepared.Increment

/-- info: 'Desc.Prepared.Increment.Slot' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Slot

/-- info: 'Desc.Prepared.Increment.Local' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Local

/-- info: 'Desc.Prepared.Increment.Fault' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Fault

/-- info: 'Desc.Prepared.Increment.Instruction' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Instruction

/-- info: 'Desc.Prepared.Increment.State' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.State

/-- info: 'Desc.Prepared.Increment.Slot.retire' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Slot.retire

/-- info: 'Desc.Prepared.Increment.Slot.retireMoved' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Slot.retireMoved

/-- info: 'Desc.Prepared.Increment.State.retire' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.State.retire

/-- info: 'Desc.Prepared.Increment.Configuration' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Configuration

/-- info: 'Desc.Prepared.Increment.Configuration.state' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Configuration.state

/-- info: 'Desc.Prepared.Increment.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.advance

/-- info: 'Desc.Prepared.Increment.Step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Step

/-- info: 'Desc.Prepared.Increment.entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.entry

/-- info: 'Desc.Prepared.Increment.cleaned' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.cleaned

/-- info: 'Desc.Prepared.Increment.finished' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.finished

/-- info: 'Desc.Prepared.Increment.step_deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.step_deterministic

/-- info: 'Desc.Prepared.Increment.guard_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.guard_stops

/-- info: 'Desc.Prepared.Increment.failure_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.failure_stops

/-- info: 'Desc.Prepared.Increment.State.retire_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.State.retire_frame

/-- info: 'Desc.Prepared.Increment.step_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.step_frame
