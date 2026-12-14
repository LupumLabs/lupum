/-! Reference origins for the imported, read-only accessor fragment.

This is a normal-return projection, not a loan or permission semantics. Mutable
and reserved mutable references have the same origin. A call uses a separately
checked origin summary; exceptional paths yield no normal observation. Local
storage death clears that local, never the references held by other locals.
The LLBC-to-projection adapter and the connection to native execution remain
explicit trust boundaries.
-/

namespace Minerva.Verification.Issy.BorrowOrigins

inductive Location where
  | root (identity : Nat)
  | field (base : Location) (declaration index : Nat)
  deriving DecidableEq

inductive Place where
  | local (index : Nat)
  | deref (base : Place)
  | field (base : Place) (declaration index : Nat)

inductive BorrowKind where
  | mutable
  | reserved

inductive Instruction where
  | live (statement index : Nat)
  | dead (statement index : Nat)
  | borrow (statement destination : Nat) (kind : BorrowKind) (place : Place)
  | call (statement callee argument destination : Nat) (unwind : List Instruction)
  | ret (statement : Nat)
  | unwind (statement : Nat)

abbrev Body := List Instruction
abbrev References := Location → Option Location
abbrev Calls := Nat → Location → Option Location

inductive Local where
  | dead
  | uninitialized
  | reference (target : Location)

abbrev Locals := Nat → Local

def setLocal (locals : Locals) (index : Nat) (value : Local) : Locals :=
  fun other => if other = index then value else locals other

def readLocal (locals : Locals) (index : Nat) : Option Location :=
  match locals index with
  | .reference target => some target
  | _ => none

def assign (locals : Locals) (index : Nat) (target : Location) : Option Locals :=
  match locals index with
  | .dead => none
  | _ => some (setLocal locals index (.reference target))

inductive Resolved where
  | local (index : Nat)
  | memory (location : Location)

def resolve (references : References) (locals : Locals) : Place → Option Resolved
  | .local index => some (.local index)
  | .deref base => do
      let place ← resolve references locals base
      let target ← match place with
        | .local index => readLocal locals index
        | .memory location => references location
      pure (.memory target)
  | .field base declaration index => do
      match ← resolve references locals base with
      | .memory location => pure (.memory (.field location declaration index))
      | .local _ => none

def execute (calls : Calls) (references : References) : Body → Locals → Option Location
  | [], _ => none
  | .live _ index :: rest, locals =>
      match locals index with
      | .dead => execute calls references rest (setLocal locals index .uninitialized)
      | _ => none
  | .dead _ index :: rest, locals =>
      match locals index with
      | .dead => none
      | _ => execute calls references rest (setLocal locals index .dead)
  | .borrow _ destination _ place :: rest, locals => do
      let .memory target ← resolve references locals place | none
      let next ← assign locals destination target
      execute calls references rest next
  | .call _ callee argument destination _ :: rest, locals => do
      let receiver ← readLocal locals argument
      let returned ← calls callee receiver
      let next ← assign (setLocal locals argument .uninitialized) destination returned
      execute calls references rest next
  | [.ret _], locals => readLocal locals 0
  | .ret _ :: _ :: _, _ => none
  | .unwind _ :: _, _ => none

def initial (receiver : Location) : Locals :=
  fun index => if index = 1 then .reference receiver else .dead

def evaluate (body : Body) (calls : Calls) (references : References)
    (receiver : Location) : Option Location :=
  execute calls references body (initial receiver)

def noCalls : Calls := fun _ _ => none

abbrev Store (Value : Type) := Location → Value

def write {Value : Type} (store : Store Value) (target : Location)
    (value : Value) : Store Value :=
  fun location => if location = target then value else store location

theorem write_target {Value : Type} (store : Store Value) (target : Location) (value : Value) :
    write store target value target = value := if_pos rfl

theorem write_frame {Value : Type} (store : Store Value) (target other : Location)
    (value : Value) (different : other ≠ target) :
    write store target value other = store other := if_neg different

theorem cleared_parent_keeps_child (locals : Locals) (parent child : Nat)
    (different : child ≠ parent) :
    readLocal (setLocal locals parent .dead) child = readLocal locals child := by
  simp only [readLocal, setLocal, if_neg different]

end Minerva.Verification.Issy.BorrowOrigins

/-- info: 'Minerva.Verification.Issy.BorrowOrigins.write_target' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowOrigins.write_target

/-- info: 'Minerva.Verification.Issy.BorrowOrigins.write_frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowOrigins.write_frame

/-- info: 'Minerva.Verification.Issy.BorrowOrigins.cleared_parent_keeps_child' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowOrigins.cleared_parent_keeps_child
