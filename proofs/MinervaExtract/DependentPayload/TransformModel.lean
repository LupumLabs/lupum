import DependentPayload.Types

namespace DependentPayload.Transform

open Aeneas Aeneas.Std dependent_payload

structure State where
  ends : List ℕ
  atoms : List Std.Usize
  bits : List Bool
  clauses : ℕ
  usedAtoms : ℕ
  usedBits : ℕ
  remaining : ℕ

abbrev Outcome := core.result.Result Unit transform.Error × State

def state (ends atoms : Slice Std.Usize) (bits : Slice Bool)
    (written : transform.Written) (remaining : Std.Usize) : State :=
  ⟨ends.val.map (fun n => n.val), atoms.val, bits.val,
    written.clauses.val, written.atoms.val, written.bits.val, remaining.val⟩

def next (out : Outcome) (continuation : State → Outcome) : Outcome :=
  match out.1 with
  | .Err error => (.Err error, out.2)
  | .Ok _ => continuation out.2

def chargeModel (s : State) : Outcome :=
  if s.remaining = 0 then (.Err .WorkBudget, s)
  else (.Ok (), { s with remaining := s.remaining - 1 })

def copyModel : List Std.Usize → State → Outcome
  | [], s => (.Ok (), s)
  | atom :: rest, s => next (chargeModel s) fun s =>
    if s.usedAtoms < s.atoms.length then
      copyModel rest { s with atoms := s.atoms.set s.usedAtoms atom, usedAtoms := s.usedAtoms + 1 }
    else (.Err .AtomCapacity, s)

def emitModel (left right : List Std.Usize) (s : State) : Outcome :=
  next (chargeModel s) fun s =>
    if s.clauses < s.ends.length then
      next (copyModel left s) fun s => next (copyModel right s) fun s =>
        (.Ok (), { s with ends := s.ends.set s.clauses s.usedAtoms, clauses := s.clauses + 1 })
    else (.Err .ClauseCapacity, s)

def rowLoopModel (left : List Std.Usize) : List Clause → State → Outcome
  | [], s => (.Ok (), s)
  | clause :: rest, s => next (emitModel left clause.atoms.val s) (rowLoopModel left rest)

def rowModel (left : List Std.Usize) (right : List Clause) (s : State) : Outcome :=
  next (chargeModel s) (rowLoopModel left right)

def lowerModel : List Clause → State → Outcome
  | [], s => (.Ok (), s)
  | clause :: rest, s => next (emitModel clause.atoms.val [] s) (lowerModel rest)

def productModel (right : List Clause) : List Clause → State → Outcome
  | [], s => (.Ok (), s)
  | clause :: rest, s => next (rowModel clause.atoms.val right s) (productModel right rest)

def flipModel : List Bool → State → Outcome
  | [], s => (.Ok (), s)
  | bit :: rest, s => next (chargeModel s) fun s =>
    if s.usedBits < s.bits.length then
      flipModel rest { s with bits := s.bits.set s.usedBits (!bit), usedBits := s.usedBits + 1 }
    else (.Err .BitCapacity, s)

def fillModel (source : Record) (s : State) : Outcome :=
  next (chargeModel s) fun s =>
    next (lowerModel source.index.lower.clauses.val s) fun s =>
      next (productModel source.payload.input.clauses.val source.index.extension.clauses.val s) fun s =>
        next (flipModel source.payload.bits.val s) chargeModel

def copyState (base : State) (atoms : Slice Std.Usize) (used remaining : Std.Usize) : State :=
  { base with atoms := atoms.val, usedAtoms := used.val, remaining := remaining.val }

def observeCopy (base : State)
    (out : core.result.Result Unit transform.Error × Slice Std.Usize × Std.Usize × Std.Usize) : Outcome :=
  (out.1, copyState base out.2.1 out.2.2.1 out.2.2.2)

def observeEmit (bits : Slice Bool)
    (out : core.result.Result Unit transform.Error × Slice Std.Usize × Slice Std.Usize ×
      transform.Written × Std.Usize) : Outcome :=
  (out.1, state out.2.1 out.2.2.1 bits out.2.2.2.1 out.2.2.2.2)

def observeFlip (ends atoms : Slice Std.Usize)
    (out : core.result.Result Unit transform.Error × Slice Bool × transform.Written × Std.Usize) : Outcome :=
  (out.1, state ends atoms out.2.1 out.2.2.1 out.2.2.2)

def observeFill
    (out : core.result.Result Unit transform.Error × Slice Std.Usize × Slice Std.Usize ×
      Slice Bool × transform.Written × Std.Usize) : Outcome :=
  (out.1, state out.2.1 out.2.2.1 out.2.2.2.1 out.2.2.2.2.1 out.2.2.2.2.2)

abbrev RawOutput := core.result.Result transform.Transformed transform.Refusal ×
  (Slice Std.Usize × Slice Std.Usize × Slice Bool) × Std.Usize

def observe (out : RawOutput) : Outcome :=
  match out.1 with
  | .Ok value => (.Ok (), state out.2.1.1 out.2.1.2.1 out.2.1.2.2 value.written out.2.2)
  | .Err error => (.Err error.kind, state out.2.1.1 out.2.1.2.1 out.2.1.2.2 error.written out.2.2)

def Bound (source : Record) (out : RawOutput) : Prop :=
  match out.1 with
  | .Ok value => value.world = source.world ∧ value.index = source.index ∧ value.tag = source.tag ∧
    value.ends = out.2.1.1 ∧ value.atoms = out.2.1.2.1 ∧ value.bits = out.2.1.2.2
  | .Err _ => True

end DependentPayload.Transform
