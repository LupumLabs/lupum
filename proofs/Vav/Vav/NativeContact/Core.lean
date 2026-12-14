import Init

namespace Vav.NativeContact

inductive Projection where
  | deref
  | field (adt variant : Option Nat) (index : Nat)
  | tuple (arity index : Nat)
  deriving DecidableEq, Repr

structure Place where
  slot : Nat
  steps : List (Projection × String)
  typeKey : String
  deriving DecidableEq, Repr

inductive Mode where
  | copy | move
  deriving DecidableEq, Repr

structure Operand where
  mode : Mode
  place : Place
  deriving DecidableEq, Repr

inductive Rvalue where
  | use (operand : Operand) (copyFlag : Bool)
  | borrow (kind : String) (place : Place) (metadata : String)
  | aggregate (adt variant : Option Nat) (generics : String) (operands : List Operand)
  | subPanic (left right : Operand)
  deriving DecidableEq, Repr

inductive Callee where
  | regular (id : Nat)
  | arrayIndex
  deriving DecidableEq, Repr

inductive Stmt where
  | storage (id slot : Nat) (live : Bool)
  | fakeRead (id : Nat) (place : Place)
  | assign (id : Nat) (destination : Place) (value : Rvalue)
  | call (id : Nat) (destination : Place) (callee : Callee)
      (generics : String) (operands : List Operand) (unwind : List Stmt)
  | switch (id : Nat) (place : Place) (adt : Nat) (arms : List (Nat × List Stmt))
  | drop (id : Nat) (kind : String) (place : Place) (function : String)
      (raw : String) (unwind : List Stmt)
  | breakLoop (id level : Nat)
  | continueLoop (id level : Nat)
  | returnValue (id : Nat)
  | abort (id : Nat) (raw : String)
  | unwindResume (id : Nat)
  | outside (id : Nat) (raw : String)
  deriving Repr

structure Slice where
  parentLoop : Nat
  parentPath : String
  sourceKeys : List String
  loop : List Stmt
  suffix : List Stmt
  advance : List Stmt
  ownedComposition : List Stmt
  deriving Repr

mutual
inductive Origin where
  | input (function slot : Nat)
  | deref (value : Origin)
  | field (value : Origin) (adt variant : Option Nat) (index : Nat)
  | tupleField (value : Origin) (arity index : Nat)
  | borrow (kind : String) (value : Origin)
  | aggregate (adt variant : Option Nat) (operands : Arguments)
  | call (function statement : Nat) (callee : Callee) (arguments : Arguments)
  | subPanic (left right : Origin)
inductive Arguments where
  | nil
  | cons (head : Origin) (tail : Arguments)
end

deriving instance DecidableEq for Origin, Arguments
deriving instance Repr for Origin, Arguments

def argumentList : Arguments → List Origin
  | .nil => []
  | .cons head tail => head :: argumentList tail

def arguments : List Origin → Arguments
  | [] => .nil
  | head :: tail => .cons head (arguments tail)

def aggregateOrigin (adt variant : Option Nat) (operands : List Origin) : Origin :=
  .aggregate adt variant (arguments operands)

def callOrigin (function statement : Nat) (callee : Callee) (operands : List Origin) : Origin :=
  .call function statement callee (arguments operands)

-- These rewrites track source-place aliases, not native reference values.
def derefOrigin : Origin → Origin
  | .borrow _ value => value
  | value => .deref value

def borrowOrigin (kind : String) : Origin → Origin
  | .deref value => value
  | value => .borrow kind value

def fieldOrigin (value : Origin) (adt variant : Option Nat) (index : Nat) : Origin :=
  match value with
  | .aggregate a v operands =>
    if a = adt ∧ v = variant then
      (argumentList operands)[index]?.getD (.field value adt variant index)
    else .field value adt variant index
  | _ => .field value adt variant index

def tupleOrigin (value : Origin) (arity index : Nat) : Origin :=
  match value with
  | .aggregate none none operands =>
    if (argumentList operands).length = arity then
      (argumentList operands)[index]?.getD (.tupleField value arity index)
    else .tupleField value arity index
  | _ => .tupleField value arity index

abbrev Bindings := List (Nat × Origin)

def lookup (function : Nat) (bindings : Bindings) (slot : Nat) : Origin :=
  ((bindings.find? fun pair => pair.1 == slot).map Prod.snd).getD (.input function slot)

def placeOrigin (function : Nat) (bindings : Bindings) (place : Place) : Origin :=
  place.steps.foldl (fun value step =>
    match step.1 with
    | .deref => derefOrigin value
    | .field adt variant index => fieldOrigin value adt variant index
    | .tuple arity index => tupleOrigin value arity index)
    (lookup function bindings place.slot)

def operandOrigin (function : Nat) (bindings : Bindings) (operand : Operand) : Origin :=
  placeOrigin function bindings operand.place

def rvalueOrigin (function : Nat) (bindings : Bindings) : Rvalue → Origin
  | .use operand _ => operandOrigin function bindings operand
  | .borrow kind place _ => borrowOrigin kind (placeOrigin function bindings place)
  | .aggregate adt variant _ operands =>
      aggregateOrigin adt variant (operands.map (operandOrigin function bindings))
  | .subPanic left right =>
      .subPanic (operandOrigin function bindings left) (operandOrigin function bindings right)

inductive Boundary where
  | continued (statement level : Nat)
  | exited (statement level : Nat)
  | returned (statement : Nat)
  | open
  | exhausted
  | outside
  deriving DecidableEq, Repr

inductive Event where
  | assign (id slot : Nat) (value : Origin)
  | call (id : Nat) (callee : Callee) (arguments : List Origin) (modes : List Mode) (value : Origin)
  | branch (id adt variant : Nat) (selector : Origin)
  | drop (id : Nat)
  deriving DecidableEq, Repr

structure Path where
  bindings : Bindings
  events : List Event
  boundary : Boundary
  deriving DecidableEq, Repr

-- Each result is a syntactic control path; calls introduce fresh origins only.
def paths (function : Nat) (selection : List (Nat × Nat)) : Nat → List Stmt → Bindings → List Event → List Path
  | 0, _, bindings, events => [⟨bindings, events, .exhausted⟩]
  | _ + 1, [], bindings, events => [⟨bindings, events, .open⟩]
  | fuel + 1, statement :: rest, bindings, events =>
    match statement with
    | .storage .. | .fakeRead .. => paths function selection fuel rest bindings events
    | .assign id destination value =>
      let origin := rvalueOrigin function bindings value
      paths function selection fuel rest ((destination.slot, origin) :: bindings)
        (events ++ [.assign id destination.slot origin])
    | .call id destination callee _ operands _ =>
      let arguments := operands.map (operandOrigin function bindings)
      let origin := callOrigin function id callee arguments
      paths function selection fuel rest ((destination.slot, origin) :: bindings)
        (events ++ [.call id callee arguments (operands.map Operand.mode) origin])
    | .switch id place adt arms =>
      let selected := match selection.find? (fun choice => choice.1 == id) with
        | none => arms
        | some choice => arms.filter (fun arm => arm.1 == choice.2)
      selected.flatMap fun arm => paths function selection fuel (arm.2 ++ rest) bindings
        (events ++ [.branch id adt arm.1 (placeOrigin function bindings place)])
    | .drop id .. => paths function selection fuel rest bindings (events ++ [.drop id])
    | .breakLoop id level => [⟨bindings, events, .exited id level⟩]
    | .continueLoop id level => [⟨bindings, events, .continued id level⟩]
    | .returnValue id => [⟨bindings, events, .returned id⟩]
    | .unwindResume _ | .abort .. | .outside .. => [⟨bindings, events, .outside⟩]

abbrev CallInfo := Callee × List Origin × List Mode × Origin

def callAt (path : Path) (id : Nat) : Option CallInfo :=
  path.events.findSome? fun event =>
    match event with
    | .call n callee args modes value => if n = id then some (callee, args, modes, value) else none
    | _ => none

def assignmentAt (path : Path) (id slot : Nat) : Option Origin :=
  path.events.findSome? fun event =>
    match event with
    | .assign n s value => if n = id ∧ s = slot then some value else none
    | _ => none

def branchAt (path : Path) (id : Nat) : Option Nat :=
  path.events.findSome? fun event =>
    match event with
    | .branch n _ variant _ => if n = id then some variant else none
    | _ => none

def selectorAt (path : Path) (id : Nat) : Option (Nat × Origin) :=
  path.events.findSome? fun event =>
    match event with
    | .branch n adt _ value => if n = id then some (adt, value) else none
    | _ => none

def eventId : Event → Nat
  | .assign id .. | .call id .. | .branch id .. | .drop id => id

-- The first occurrence position is sufficient for the unique source IDs.
def eventPosition (path : Path) (id : Nat) : Option Nat :=
  (path.events.zipIdx.find? (fun event => eventId event.1 == id)).map Prod.snd

def precedes (path : Path) (first second : Nat) : Prop :=
  match eventPosition path first, eventPosition path second with
  | some earlier, some later => earlier < later
  | _, _ => False

instance (path : Path) (first second : Nat) : Decidable (precedes path first second) := by
  unfold precedes
  split <;> infer_instance

-- This fuel bounds a source pass, not a native execution.
def callerPaths (slice : Slice) : List Path := paths 0 [(250, 1)] 256 slice.loop [] []
def advancePaths (slice : Slice) : List Path := paths 11 [] 256 slice.advance [] []
def ownedCompositionPaths (slice : Slice) : List Path := paths 125 [] 256 slice.ownedComposition [] []

def callIds (path : Path) : List Nat :=
  path.events.filterMap fun event =>
    match event with
    | .call id .. => some id
    | _ => none

def Present {α : Type} (value : Option α) (condition : α → Prop) : Prop :=
  match value with
  | none => False
  | some a => condition a

instance {α : Type} (value : Option α) (condition : α → Prop) [DecidablePred condition] :
    Decidable (Present value condition) :=
  match value with
  | none => isFalse (fun h => h)
  | some a => inferInstanceAs (Decidable (condition a))

def defaultCall : CallInfo := (.regular 0, [], [], .input 0 0)

def CallerPathShape (path : Path) : Prop :=
  let next := (callAt path 243).getD defaultCall
  let index := (callAt path 297).getD defaultCall
  let array := (callAt path 3226).getD defaultCall
  let advance := (callAt path 365).getD defaultCall
  let branch := (callAt path 595).getD defaultCall
  let map := tupleOrigin advance.2.2.2 2 0
  let checked := tupleOrigin advance.2.2.2 2 1
  (callAt path 243).isSome = true ∧ (callAt path 297).isSome = true ∧
  (callAt path 3226).isSome = true ∧ (callAt path 365).isSome = true ∧
  (callAt path 595).isSome = true ∧
  next.1 = .regular 9 ∧ next.2.1 = [borrowOrigin "TwoPhaseMut" (.input 0 20)] ∧
  index.1 = .regular 10 ∧
  index.2.1 = [tupleOrigin (fieldOrigin next.2.2.2 (some 14) (some 1) 0) 2 1] ∧
  array.1 = .arrayIndex ∧
  array.2.1 = [borrowOrigin "Shared" (fieldOrigin (derefOrigin (.input 0 1)) (some 0) none 1), index.2.2.2] ∧
  advance.1 = .regular 11 ∧
  advance.2.1 = [derefOrigin array.2.2.2, .input 0 10, .input 0 15,
    tupleOrigin (fieldOrigin next.2.2.2 (some 14) (some 1) 0) 2 0, index.2.2.2] ∧
  advance.2.2.1 = [.move, .move, .move, .move, .move] ∧
  selectorAt path 250 = some (14, next.2.2.2) ∧ branchAt path 250 = some 1 ∧
  assignmentAt path 372 28 = some map ∧ assignmentAt path 374 29 = some checked ∧
  assignmentAt path 490 10 = some map ∧ lookup 0 path.bindings 10 = map ∧
  precedes path 490 595 ∧
  branch.1 = .regular 12 ∧ branch.2.1 = [checked] ∧ branch.2.2.1 = [.move] ∧
  selectorAt path 781 = some (15, branch.2.2.2) ∧
  ((branchAt path 781 = some 0 ∧ path.boundary = .continued 839 0 ∧
      callIds path = [243, 297, 3226, 365, 595] ∧
      assignmentAt path 786 15 = some (fieldOrigin branch.2.2.2 (some 15) (some 0) 0) ∧
      lookup 0 path.bindings 15 = fieldOrigin branch.2.2.2 (some 15) (some 0) 0) ∨
   (branchAt path 781 = some 1 ∧ path.boundary = .returned 778 ∧
      callIds path = [243, 297, 3226, 365, 595, 652] ∧
      lookup 0 path.bindings 15 = .input 0 15 ∧
      Present (callAt path 652) fun residual =>
        residual.1 = .regular 13 ∧
        residual.2.1 = [fieldOrigin branch.2.2.2 (some 15) (some 1) 0] ∧
        residual.2.2.1 = [.move] ∧ lookup 0 path.bindings 0 = residual.2.2.2))

instance (path : Path) : Decidable (CallerPathShape path) := by
  unfold CallerPathShape
  dsimp only
  repeat first
    | refine @instDecidableAnd _ _ ?_ ?_
    | refine @instDecidableOr _ _ ?_ ?_
    | exact inferInstance

def occurrenceError (position arrow source : Origin) : Origin :=
  aggregateOrigin (some 7) (some 1) [position, arrow, source]

def AdvancePathShape (path : Path) : Prop :=
  let composed := (callAt path 1066).getD defaultCall
  let terms := (callAt path 1292).getD defaultCall
  let charge := (callAt path 1323).getD defaultCall
  let next := fieldOrigin composed.2.2.2 (some 5) (some 0) 0
  let refused := fieldOrigin composed.2.2.2 (some 5) (some 1) 0
  (callAt path 1066).isSome = true ∧ composed.1 = .regular 125 ∧
  composed.2.1 = [.input 11 1, .input 11 2, .input 11 3] ∧
  composed.2.2.1 = [.move, .move, .move] ∧
  selectorAt path 1199 = some (5, composed.2.2.2) ∧
  ((branchAt path 1199 = some 1 ∧ path.boundary = .returned 1196 ∧
      callIds path = [1066] ∧
      lookup 11 path.bindings 0 = aggregateOrigin none none
        [tupleOrigin refused 2 0, aggregateOrigin (some 5) (some 1)
          [occurrenceError (.input 11 4) (.input 11 5) (tupleOrigin refused 2 1)]]) ∨
   (branchAt path 1199 = some 0 ∧ path.boundary = .returned 1428 ∧
      callIds path = [1066, 1292, 1323] ∧
      (callAt path 1292).isSome = true ∧ terms.1 = .regular 126 ∧
      terms.2.1 = [borrowOrigin "Shared" next] ∧ terms.2.2.1 = [.move] ∧
      (callAt path 1323).isSome = true ∧ charge.1 = .regular 127 ∧
      charge.2.1 = [terms.2.2.2, .input 11 3] ∧ charge.2.2.1 = [.move, .move] ∧
      precedes path 1066 1292 ∧ precedes path 1292 1323 ∧
      selectorAt path 1354 = some (5, charge.2.2.2) ∧
      ((branchAt path 1354 = some 0 ∧
          lookup 11 path.bindings 0 = aggregateOrigin none none
            [next, aggregateOrigin (some 5) (some 0)
              [fieldOrigin charge.2.2.2 (some 5) (some 0) 0]]) ∨
       (branchAt path 1354 = some 1 ∧
          lookup 11 path.bindings 0 = aggregateOrigin none none
            [next, aggregateOrigin (some 5) (some 1)
              [occurrenceError (.input 11 4) (.input 11 5)
                (fieldOrigin charge.2.2.2 (some 5) (some 1) 0)]]))))

instance (path : Path) : Decidable (AdvancePathShape path) := by
  unfold AdvancePathShape
  dsimp only
  repeat first
    | refine @instDecidableAnd _ _ ?_ ?_
    | refine @instDecidableOr _ _ ?_ ?_
    | exact inferInstance

def OwnedCompositionPathShape (path : Path) : Prop :=
  Present (callAt path 1534) fun composed =>
    composed.1 = .regular 159 ∧
    composed.2.1 = [.input 125 1, borrowOrigin "Shared" (.input 125 2), .input 125 3] ∧
    composed.2.2.1 = [.move, .move, .move] ∧
    callIds path = [1534] ∧ path.boundary = .returned 1672 ∧
    selectorAt path 1647 = some (5, composed.2.2.2) ∧
    ((branchAt path 1647 = some 0 ∧
        lookup 125 path.bindings 0 = aggregateOrigin (some 5) (some 0)
          [fieldOrigin composed.2.2.2 (some 5) (some 0) 0]) ∨
     (branchAt path 1647 = some 1 ∧
        lookup 125 path.bindings 0 = aggregateOrigin (some 5) (some 1)
          [aggregateOrigin none none [.input 125 2,
            fieldOrigin composed.2.2.2 (some 5) (some 1) 0]]))

instance (path : Path) : Decidable (OwnedCompositionPathShape path) := by
  unfold OwnedCompositionPathShape
  repeat first
    | refine @instDecidableAnd _ _ ?_ ?_
    | refine @instDecidableOr _ _ ?_ ?_
    | exact inferInstance

def findStatement : Nat → List Stmt → Nat → Option Stmt
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, statement :: rest, target =>
    let id := match statement with
      | .storage id .. | .fakeRead id .. | .assign id .. | .call id .. | .switch id .. |
        .drop id .. | .breakLoop id .. | .continueLoop id .. | .returnValue id |
        .unwindResume id | .abort id .. | .outside id .. => id
    if id = target then some statement else
      let children := match statement with
        | .call _ _ _ _ _ unwind | .drop _ _ _ _ _ unwind => unwind
        | .switch _ _ _ arms => arms.flatMap Prod.snd
        | _ => []
      (findStatement fuel children target).orElse fun _ => findStatement fuel rest target

-- Raw Drop and unwind subtrees remain syntax, not executed semantics.
def cleanupCheck (slice : Slice) : Bool :=
  let restoration := match findStatement 512 slice.loop 489 with
    | some (.drop _ kind place _ _ unwind) =>
        kind == "Conditional" && place.slot == 10 && place.steps.isEmpty &&
        (match unwind.head? with
        | some (.assign 429 destination (.use operand true)) =>
            destination.slot == 10 && destination.steps.isEmpty && operand.mode == .move &&
              operand.place.slot == 37 && operand.place.steps.isEmpty
        | _ => false)
    | _ => false
  let dropped (body : List Stmt) (id slot : Nat) := match findStatement 512 body id with
    | some (.drop _ kind place _ _ _) => kind == "Conditional" && place.slot == slot && place.steps.isEmpty
    | _ => false
  restoration && dropped slice.loop 768 10 &&
    dropped slice.ownedComposition 1667 2 && dropped slice.advance 1188 2 &&
    dropped slice.advance 1420 2 && dropped slice.suffix 982 10 &&
    (match findStatement 512 slice.suffix 992 with
    | some (.returnValue _) => true
    | _ => false)

-- Exact arms and terminal paths prevent acceptance after truncation.
def coverageCheck (slice : Slice) : Bool :=
  let armCheck (body : List Stmt) (id adt : Nat) := match findStatement 512 body id with
    | some (.switch _ _ actual arms) => actual == adt && arms.map Prod.fst == [0, 1]
    | _ => false
  armCheck slice.loop 250 14 && armCheck slice.loop 781 15 &&
    armCheck slice.advance 1199 5 && armCheck slice.advance 1354 5 &&
    armCheck slice.ownedComposition 1647 5

def HandoffShape (slice : Slice) : Prop :=
  slice.parentLoop = 840 ∧ slice.parentPath = "body.statements[49].kind.Loop" ∧
  (callerPaths slice).length = 2 ∧ (advancePaths slice).length = 3 ∧
  (ownedCompositionPaths slice).length = 2 ∧
  (∀ path ∈ callerPaths slice, CallerPathShape path) ∧
  (∀ path ∈ advancePaths slice, AdvancePathShape path) ∧
  (∀ path ∈ ownedCompositionPaths slice, OwnedCompositionPathShape path) ∧
  cleanupCheck slice = true ∧ coverageCheck slice = true

instance (slice : Slice) : Decidable (HandoffShape slice) := by
  unfold HandoffShape
  infer_instance

def check (slice : Slice) : Bool := decide (HandoffShape slice)

theorem check_sound (slice : Slice) (accepted : check slice = true) : HandoffShape slice :=
  of_decide_eq_true accepted

/-- info: 'Vav.NativeContact.Projection' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Projection

/-- info: 'Vav.NativeContact.Place' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Place

/-- info: 'Vav.NativeContact.Mode' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Mode

/-- info: 'Vav.NativeContact.Operand' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Operand

/-- info: 'Vav.NativeContact.Rvalue' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Rvalue

/-- info: 'Vav.NativeContact.Callee' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Callee

/-- info: 'Vav.NativeContact.Stmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Stmt

/-- info: 'Vav.NativeContact.Slice' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Slice

/-- info: 'Vav.NativeContact.Origin' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Origin

/-- info: 'Vav.NativeContact.Arguments' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Arguments

/-- info: 'Vav.NativeContact.Boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Boundary

/-- info: 'Vav.NativeContact.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Event

/-- info: 'Vav.NativeContact.Path' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Path

/-- info: 'Vav.NativeContact.argumentList' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.argumentList

/-- info: 'Vav.NativeContact.arguments' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.arguments

/-- info: 'Vav.NativeContact.aggregateOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.aggregateOrigin

/-- info: 'Vav.NativeContact.callOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.callOrigin

/-- info: 'Vav.NativeContact.derefOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.derefOrigin

/-- info: 'Vav.NativeContact.borrowOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.borrowOrigin

/-- info: 'Vav.NativeContact.fieldOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.fieldOrigin

/-- info: 'Vav.NativeContact.tupleOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.tupleOrigin

/-- info: 'Vav.NativeContact.Bindings' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Bindings

/-- info: 'Vav.NativeContact.lookup' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.lookup

/-- info: 'Vav.NativeContact.placeOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.placeOrigin

/-- info: 'Vav.NativeContact.operandOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.operandOrigin

/-- info: 'Vav.NativeContact.rvalueOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.rvalueOrigin

/-- info: 'Vav.NativeContact.paths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.paths

/-- info: 'Vav.NativeContact.CallInfo' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.CallInfo

/-- info: 'Vav.NativeContact.callAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.callAt

/-- info: 'Vav.NativeContact.assignmentAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.assignmentAt

/-- info: 'Vav.NativeContact.branchAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.branchAt

/-- info: 'Vav.NativeContact.selectorAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.selectorAt

/-- info: 'Vav.NativeContact.eventId' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.eventId

/-- info: 'Vav.NativeContact.eventPosition' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.eventPosition

/-- info: 'Vav.NativeContact.precedes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.precedes

/-- info: 'Vav.NativeContact.callerPaths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.callerPaths

/-- info: 'Vav.NativeContact.advancePaths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.advancePaths

/-- info: 'Vav.NativeContact.ownedCompositionPaths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.ownedCompositionPaths

/-- info: 'Vav.NativeContact.callIds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.callIds

/-- info: 'Vav.NativeContact.Present' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.Present

/-- info: 'Vav.NativeContact.defaultCall' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.defaultCall

/-- info: 'Vav.NativeContact.CallerPathShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.CallerPathShape

/-- info: 'Vav.NativeContact.occurrenceError' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.NativeContact.occurrenceError

/-- info: 'Vav.NativeContact.AdvancePathShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.AdvancePathShape

/-- info: 'Vav.NativeContact.OwnedCompositionPathShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.OwnedCompositionPathShape

/-- info: 'Vav.NativeContact.findStatement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.findStatement

/-- info: 'Vav.NativeContact.cleanupCheck' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.cleanupCheck

/-- info: 'Vav.NativeContact.coverageCheck' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.coverageCheck

/-- info: 'Vav.NativeContact.HandoffShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.HandoffShape

/-- info: 'Vav.NativeContact.check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.check

/-- info: 'Vav.NativeContact.check_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.NativeContact.check_sound

end Vav.NativeContact
