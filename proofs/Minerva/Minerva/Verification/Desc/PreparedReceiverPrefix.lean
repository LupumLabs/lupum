import Minerva.Verification.Issy.BorrowLoans
import Desc.PreparedPushProgram

/-! A stopped, source-selected observation of the production append receiver.

The resource operations use the existing restricted loan interpreter. Source and
element atoms carry existing immutable-view/read observations, not native shared
loan identities. Index and push are opaque calls. Their exceptional routes are
retained data, not executions of unwind cleanup. A normal Index reply supplies
the scalar read equation; native adequacy and preservation across that primitive
remain external. In particular, dispatch neither activates nor ends a reservation.
Instruction statement tags are selected loop offsets, not compiler loan IDs.
-/

namespace Minerva.Verification.Desc.PreparedReceiver

open Aeneas Aeneas.Std
open affectio
open Minerva.Verification.Issy

abbrev Place := BorrowOrigins.Place
abbrev LoanId := BorrowLoans.LoanId

inductive Atom where
  | header (descriptor : _root_.Desc.Prepared.Observed.Descriptor)
  | source (loan : _root_.Desc.Prepared.Places.Loan)
  | cursor (index : Usize)
  | element (value : desc.Event)
  | event (value : desc.Event)

abbrev Context := BorrowLoans.Context Atom
abbrev Value := BorrowLoans.Value Atom

inductive Abort where
  | undefinedBehavior | unwindTerminate

/-- Exact exceptional syntax is retained; no native drop effect is interpreted. -/
inductive Unwind where
  | abort (reason : Abort)
  | storageDead (slot : Nat) (next : Unwind)
  | conditionalDrop (callee : Nat) (place : Place) (normal exceptional : Unwind)
  | resume

inductive Operation where
  | resource (instruction : BorrowOrigins.Instruction)
  | copyCursor (statement destination source : Nat)
  | sourceView (statement destination : Nat) (place : Place) (metadataLocal : Nat)
  | index (statement source offset destination : Nat) (unwind : Unwind)
  | copyElement (statement destination : Nat) (place : Place)
  | push (statement callee receiver argument destination : Nat) (unwind : Unwind)

abbrev Code := List Operation

def readHeader (context : Context) : Option _root_.Desc.Prepared.Observed.Descriptor :=
  match BorrowLoans.getLocal 1 context.locals with
  | some (.atom (.header value)) | some (.shared _ (.atom (.header value))) => some value
  | _ => none

def moveLocal (slot : Nat) (context : Context) : Option Context := do
  let locals ← BorrowLoans.putLocal slot .bottom context.locals
  pure { context with locals }

/-- Shared source staging retains the same observation and copied metadata.
The identity check is an admission check, not a proof of native alias exclusion. -/
def stageSource (destination : Nat) (place : Place) (metadataLocal : Nat)
    (context : Context) : Option Context := do
  let .deref (.local source) := place | none
  if source ≠ metadataLocal then none else do
    let some (.atom (.source loan)) := BorrowLoans.getLocal source context.locals | none
    let header ← readHeader context
    if header.identity = loan.identity then none else
      BorrowLoans.assign destination (.atom (.source loan)) context

def ordinary (operation : Operation) (context : Context) : Option Context :=
  match operation with
  | .resource instruction => BorrowLoans.step (fun _ _ => none) instruction context
  | .copyCursor _ destination source => do
      let some (.atom (.cursor index)) := BorrowLoans.getLocal source context.locals | none
      BorrowLoans.assign destination (.atom (.cursor index)) context
  | .sourceView _ destination place metadata => stageSource destination place metadata context
  | .copyElement _ destination (.deref (.local source)) => do
      let some (.atom (.element value)) := BorrowLoans.getLocal source context.locals | none
      BorrowLoans.assign destination (.atom (.event value)) context
  | _ => none

structure IndexRequest where
  source : _root_.Desc.Prepared.Places.Loan
  index : Usize
  destination : Nat
  unwind : Unwind
  /-- Continuation resources at the call boundary, after moving the source operand. -/
  suspended : Context
  continuation : Code

/-- Unavailable local transitions are distinct from an exceptional native exit. -/
def runToIndex : Code → Context → Option IndexRequest
  | [], _ => none
  | .index _ source offset destination unwind :: rest, context => do
      let some (.atom (.source loan)) := BorrowLoans.getLocal source context.locals | none
      let some (.atom (.cursor index)) := BorrowLoans.getLocal offset context.locals | none
      let some .bottom := BorrowLoans.getLocal destination context.locals | none
      let suspended ← moveLocal source context
      pure ⟨loan, index, destination, unwind, suspended, rest⟩
  | operation :: rest, context => do
      runToIndex rest (← ordinary operation context)

/-- The reply names the same full Event as the existing generated slice read.
It is a normal-result observation, not a native reference/custody certificate.
This scalar equation supplies no native primitive-frame preservation theorem. -/
structure IndexReply (request : IndexRequest) where
  value : desc.Event
  read : Slice.index_usize request.source.values request.index = .ok value

structure PushRequest where
  call : _root_.Desc.Prepared.PushLocals.Pending LoanId Context
  callee : Nat
  unwind : Unwind

/-- Both selected operands move. For a source-produced entry, the bridge proves
the frame retains the matching shared header. This generic operand projection
alone does not validate a forged context or establish uniqueness. -/
def dispatch (receiver argument destination : Nat) (context : Context) :
    Option (_root_.Desc.Prepared.PushLocals.Pending LoanId Context) := do
  let some (.reserved id) := BorrowLoans.getLocal receiver context.locals | none
  let some (.atom (.event value)) := BorrowLoans.getLocal argument context.locals | none
  let some .bottom := BorrowLoans.getLocal destination context.locals | none
  let some (.atom (.cursor index)) := BorrowLoans.getLocal 3 context.locals | none
  let some (.atom (.cursor offset)) := BorrowLoans.getLocal 11 context.locals | none
  let some .bottom := BorrowLoans.getLocal 4 context.locals | none
  let some .bottom := BorrowLoans.getLocal 12 context.locals | none
  let moved ← moveLocal argument (← moveLocal receiver context)
  _root_.Desc.Prepared.PushLocals.dispatch
    { index, condition := .uninit, returned := .uninit, receiver := .live id,
      argument := .live value, offset := .live offset, temporary := .uninit, frame := moved }

def runToPush : Code → Context → Option PushRequest
  | [], _ => none
  | .push _ callee receiver argument destination unwind :: _, context => do
      pure ⟨← dispatch receiver argument destination context, callee, unwind⟩
  | operation :: rest, context => do
      runToPush rest (← ordinary operation context)

def resumeIndex (request : IndexRequest) (reply : IndexReply request) : Option PushRequest := do
  let current ← BorrowLoans.assign request.destination (.atom (.element reply.value)) request.suspended
  runToPush request.continuation current

/-- Exceptional observation exposes the captured entry and exact opaque route.
It supplies no post-unwind context or restoration result. -/
def IndexRequest.exceptional (request : IndexRequest) : Context × Unwind :=
  (request.suspended, request.unwind)

/-- The retained call-boundary snapshot and route, not an actual unwind successor. -/
def PushRequest.exceptional (request : PushRequest) : Context × Unwind :=
  (request.call.caller.frame, request.unwind)

end Minerva.Verification.Desc.PreparedReceiver

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.ordinary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.ordinary

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.runToIndex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.runToIndex

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.IndexReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.IndexReply

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.dispatch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.dispatch

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.runToPush' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.runToPush

/-- info: 'Minerva.Verification.Desc.PreparedReceiver.resumeIndex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedReceiver.resumeIndex
