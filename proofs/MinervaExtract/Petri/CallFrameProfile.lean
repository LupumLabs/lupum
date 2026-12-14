import Mathlib.Data.List.Defs

/-! A closed symbolic profile for direct calls and normal-return place flow. -/

namespace Petri.CallFrame

inductive Field where
  | deref
  | tuple (index : Nat)
  | named (name : String)
  deriving BEq, DecidableEq, Repr

structure Place where
  slot : Nat
  fields : List Field := []
  deriving BEq, DecidableEq, Repr

inductive Value where
  | input (name : String)
  | result (call : Nat)
  | usize (value : Nat)
  | equal (left right : Value)
  | reference (value : Value)
  | tuple (values : List Value)
  | construct (name : String) (values : List Value)
  | project (value : Value) (field : Field)
  deriving Repr

inductive Operand where
  | constant (value : Nat)
  | copy (place : Place)
  | move (place : Place)
  deriving BEq, DecidableEq, Repr

inductive Rvalue where
  | use (operand : Operand)
  | equal (left right : Operand)
  | reference (place : Place)
  | tuple (operands : List Operand)
  | construct (name : String) (operands : List Operand)
  deriving BEq, DecidableEq, Repr

inductive Code where
  | ret
  | assign (slot : Nat) (value : Rvalue) (next : Code)
  | call (name : String) (arguments : List Operand) (destination : Nat) (next : Code)
  | storage (slot : Nat) (live : Bool) (next : Code)
  | observe (place : Place) (next : Code)
  | drop (slot : Nat) (next : Code)
  | branch (operand : Operand) (none some : Code)
  deriving Repr

structure Call where
  name : String
  arguments : List Value
  deriving Repr

structure Gate where
  value : Value
  some : Bool
  deriving Repr

structure Observation where
  gates : List Gate
  calls : List Call
  returned : Value
  deriving Repr

structure Frame where
  values : List (Nat × Value)
  live : List Nat := []
  moved : List Place := []
  calls : List Call := []
  gates : List Gate := []

def initial : Frame :=
  { values := [(1, .reference (.input "prepared")), (2, .input "owner"),
    (3, .input "commit"), (4, .input "next_commit")], live := [1, 2, 3, 4] }

def project : Value → Field → Option Value
  | .reference value, .deref => some value
  | _, .deref => none
  | .tuple values, .tuple index => values[index]?
  | value, field => some (.project value field)

def projectFields (value : Value) : List Field → Option Value
  | [] => some value
  | field :: rest => do projectFields (← project value field) rest

def overlaps (left right : Place) : Bool :=
  left.slot == right.slot &&
    (left.fields.isPrefixOf right.fields || right.fields.isPrefixOf left.fields)

def Frame.read (frame : Frame) (place : Place) : Option Value := do
  if frame.moved.any (overlaps place) then none else
    let (_, value) ← frame.values.find? (fun entry => entry.1 == place.slot)
    projectFields value place.fields

def Frame.write (frame : Frame) (slot : Nat) (value : Value) : Option Frame :=
  if frame.live.contains slot then
    some { frame with
      values := (slot, value) :: frame.values.filter (fun entry => entry.1 != slot)
      moved := frame.moved.filter (fun place => place.slot != slot) }
  else none

def Frame.storage (frame : Frame) (slot : Nat) (live : Bool) : Frame :=
  { frame with
    values := frame.values.filter (fun entry => entry.1 != slot)
    live := if live then slot :: frame.live.filter (· != slot) else frame.live.filter (· != slot)
    moved := if live then frame.moved.filter (fun place => place.slot != slot) else frame.moved }

def Frame.operand (frame : Frame) : Operand → Option (Value × Frame)
  | .constant value => some (.usize value, frame)
  | .copy place => do pure (← frame.read place, frame)
  | .move place =>
    if place.fields.contains Field.deref then none
    else do pure (← frame.read place, { frame with moved := place :: frame.moved })

theorem Frame.move_deref (frame : Frame) (place : Place) (through : place.fields.contains Field.deref = true) :
    frame.operand (.move place) = none := by
  simp [Frame.operand, through]

def Frame.operands (frame : Frame) : List Operand → Option (List Value × Frame)
  | [] => some ([], frame)
  | operand :: rest => do
    let (value, frame) ← frame.operand operand
    let (values, frame) ← frame.operands rest
    pure (value :: values, frame)

def Frame.rvalue (frame : Frame) : Rvalue → Option (Value × Frame)
  | .use operand => frame.operand operand
  | .equal left right => do
    let (left, frame) ← frame.operand left
    let (right, frame) ← frame.operand right
    pure (.equal left right, frame)
  | .reference place => do pure (.reference (← frame.read place), frame)
  | .tuple operands => do
    let (values, frame) ← frame.operands operands
    pure (.tuple values, frame)
  | .construct name operands => do
    let (values, frame) ← frame.operands operands
    pure (.construct name values, frame)

def Frame.assign (frame : Frame) (slot : Nat) (value : Rvalue) : Option Frame := do
  let (value, frame) ← frame.rvalue value
  frame.write slot value

def Frame.call (frame : Frame) (name : String) (arguments : List Operand)
    (destination : Nat) : Option Frame := do
  let (values, frame) ← frame.operands arguments
  let result := Value.result frame.calls.length
  let frame : Frame := { frame with calls := frame.calls ++ [⟨name, values⟩] }
  frame.write destination result

def Frame.dropped (frame : Frame) (slot : Nat) : Bool :=
  frame.live.contains slot && (frame.moved.contains ⟨slot, []⟩ ||
    (frame.moved.contains ⟨slot, [.tuple 0]⟩ && frame.moved.contains ⟨slot, [.tuple 1]⟩))

def Frame.finish (frame : Frame) : Option Observation := do
  let returned ← frame.read ⟨0, []⟩
  pure ⟨frame.gates, frame.calls, returned⟩

def Frame.gated (frame : Frame) (value : Value) (some : Bool) : Frame :=
  { frame with gates := frame.gates ++ [⟨value, some⟩] }

/-- Each branch is inspected; a malformed path invalidates the whole profile. -/
def normalize : Code → Frame → Option (List Observation)
  | .ret, frame => frame.finish.bind (fun returned => some [returned])
  | .assign slot value next, frame => (frame.assign slot value).bind (normalize next)
  | .call name arguments destination next, frame =>
    (frame.call name arguments destination).bind (normalize next)
  | .storage slot live next, frame => normalize next (frame.storage slot live)
  | .observe place next, frame => (frame.read place).bind (fun _ => normalize next frame)
  | .drop slot next, frame => if frame.dropped slot then normalize next frame else none
  | .branch operand left right, frame =>
    (frame.operand operand).bind fun (value, frame) =>
      (normalize left (frame.gated value false)).bind fun left =>
        (normalize right (frame.gated value true)).bind fun right => some (left ++ right)

/-- Normal paths of the reflected profile, with calls recorded at their instructions. -/
inductive Executes : Code → Frame → Observation → Prop where
  | ret {frame : Frame} {observation : Observation}
      (returned : frame.finish = some observation) : Executes .ret frame observation
  | assign {frame nextFrame : Frame} {observation : Observation} {code : Code}
      {slot : Nat} {value : Rvalue} (assigned : frame.assign slot value = some nextFrame)
      (next : Executes code nextFrame observation) :
      Executes (.assign slot value code) frame observation
  | call {frame nextFrame : Frame} {observation : Observation} {code : Code}
      {name : String} {arguments : List Operand} {destination : Nat}
      (called : frame.call name arguments destination = some nextFrame)
      (next : Executes code nextFrame observation) :
      Executes (.call name arguments destination code) frame observation
  | storage {frame : Frame} {observation : Observation} {code : Code} {slot : Nat} {live : Bool}
      (next : Executes code (frame.storage slot live) observation) :
      Executes (.storage slot live code) frame observation
  | observe {frame : Frame} {observation : Observation} {code : Code} {place : Place} {value : Value}
      (read : frame.read place = some value) (next : Executes code frame observation) :
      Executes (.observe place code) frame observation
  | drop {frame : Frame} {observation : Observation} {code : Code} {slot : Nat}
      (dropped : frame.dropped slot = true) (next : Executes code frame observation) :
      Executes (.drop slot code) frame observation
  | none {frame nextFrame : Frame} {observation : Observation} {left right : Code} {operand : Operand} {value : Value}
      (read : frame.operand operand = some (value, nextFrame))
      (next : Executes left (nextFrame.gated value false) observation) :
      Executes (.branch operand left right) frame observation
  | some {frame nextFrame : Frame} {observation : Observation} {left right : Code} {operand : Operand} {value : Value}
      (read : frame.operand operand = some (value, nextFrame))
      (next : Executes right (nextFrame.gated value true) observation) :
      Executes (.branch operand left right) frame observation

theorem normalize_iff (code : Code) (frame : Frame) (observations : List Observation)
    (normalized : normalize code frame = some observations) (observation : Observation) :
    observation ∈ observations ↔ Executes code frame observation := by
  induction code generalizing frame observations with
  | ret =>
    simp only [normalize, Option.bind_eq_some_iff, Option.some.injEq] at normalized
    obtain ⟨returned, finished, rfl⟩ := normalized
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact .ret finished
    · intro run
      cases run with
      | ret actual => exact Option.some.inj (actual.symm.trans finished)
  | assign slot value code ih =>
    simp only [normalize, Option.bind_eq_some_iff] at normalized
    obtain ⟨nextFrame, assigned, normalized⟩ := normalized
    constructor
    · intro member; exact .assign assigned ((ih nextFrame observations normalized).mp member)
    · intro run
      cases run with
      | assign actual next =>
        cases Option.some.inj (assigned.symm.trans actual)
        exact (ih nextFrame observations normalized).mpr next
  | call name arguments destination code ih =>
    simp only [normalize, Option.bind_eq_some_iff] at normalized
    obtain ⟨nextFrame, called, normalized⟩ := normalized
    constructor
    · intro member; exact .call called ((ih nextFrame observations normalized).mp member)
    · intro run
      cases run with
      | call actual next =>
        cases Option.some.inj (called.symm.trans actual)
        exact (ih nextFrame observations normalized).mpr next
  | storage slot live code ih =>
    constructor
    · intro member; exact .storage ((ih _ observations normalized).mp member)
    · intro run
      cases run with
      | storage next => exact (ih _ observations normalized).mpr next
  | observe place code ih =>
    simp only [normalize, Option.bind_eq_some_iff] at normalized
    obtain ⟨value, read, normalized⟩ := normalized
    constructor
    · intro member; exact .observe read ((ih frame observations normalized).mp member)
    · intro run
      cases run with
      | observe _ next => exact (ih frame observations normalized).mpr next
  | drop slot code ih =>
    cases dropped : frame.dropped slot with
    | false => simp [normalize, dropped] at normalized
    | true =>
      simp only [normalize, dropped, ↓reduceIte] at normalized
      constructor
      · intro member; exact .drop dropped ((ih frame observations normalized).mp member)
      · intro run
        cases run with
        | drop _ next => exact (ih frame observations normalized).mpr next
  | branch operand left right leftIH rightIH =>
    simp only [normalize, Option.bind_eq_some_iff, Option.some.injEq] at normalized
    obtain ⟨⟨value, nextFrame⟩, read, leftPaths, leftNormalized, rightPaths, rightNormalized, rfl⟩ := normalized
    rw [List.mem_append]
    constructor
    · rintro (member | member)
      · exact .none read ((leftIH _ _ leftNormalized).mp member)
      · exact .some read ((rightIH _ _ rightNormalized).mp member)
    · intro run
      cases run with
      | none actual next =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans actual))
        exact Or.inl ((leftIH _ _ leftNormalized).mpr next)
      | some actual next =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans actual))
        exact Or.inr ((rightIH _ _ rightNormalized).mpr next)

end Petri.CallFrame

/-- info: 'Petri.CallFrame.normalize_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Petri.CallFrame.normalize_iff

/-- info: 'Petri.CallFrame.Frame.move_deref' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Petri.CallFrame.Frame.move_deref
