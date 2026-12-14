import Potentia.Types

/-! A value observation of the selected LLBC instructions. Storage and borrow
annotations are retained; their native adequacy and opaque-call framing are external. -/
namespace Potentia.OwnerContact
open Aeneas

variable {Ref : Type}

abbrev Vertices := Sigma fun n : Std.Usize => Std.Array Std.Usize n
abbrev Substitution := Sigma fun a : Std.Usize => Sigma fun cap : Std.Usize =>
  potentia.word_substitution.WordSubstitution a cap

structure MapRecord (Ref : Type) where
  source : Ref
  target : Ref
  vertices : Vertices
  substitution : Substitution

inductive Ty where
  | unit | bool | quiver | raw | map | vertices | substitution
  | usize | pathError | imageError | mapKind | mapError | infallible | flow
  | ref (pointee : Ty)
  | result (value error : Ty)
  deriving DecidableEq

abbrev RResult := Aeneas.Std.core.result.Result

def Denote (Ref : Type) : Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .quiver | .raw => Ref
  | .map => MapRecord Ref
  | .vertices => Vertices
  | .substitution => Substitution
  | .usize => Std.Usize
  | .pathError => potentia.error.PotentiaPathError
  | .imageError => potentia.word_substitution.ImageError
  | .mapKind => potentia.error.MapError
  | .mapError => potentia.path_mapping.PathMapError
  | .infallible => Empty
  | .flow => Sum Unit (RResult Empty potentia.path_mapping.PathMapError)
  -- References retain a loaded value snapshot, not a Rust loan interpretation.
  | .ref t => Denote Ref t
  | .result a e => RResult (Denote Ref a) (Denote Ref e)

abbrev Dynamic (Ref : Type) := Sigma (Denote Ref)
abbrev Store (Ref : Type) := Nat → Option (Dynamic Ref)

def put (store : Store Ref) (slot : Nat) (t : Ty) (value : Denote Ref t) : Store Ref :=
  fun n => if n = slot then some ⟨t, value⟩ else store n

def get (store : Store Ref) (t : Ty) (slot : Nat) : Option (Denote Ref t) := do
  let value ← store slot
  if h : value.1 = t then some (h ▸ value.2) else none

inductive Expr : Ty → Type where
  | local (t : Ty) (slot : Nat) : Expr t
  | borrow {t} (value : Expr t) : Expr (.ref t)
  | deref {t} (value : Expr (.ref t)) : Expr t
  | raw (value : Expr .quiver) : Expr .raw
  | source (value : Expr .map) : Expr (.ref .quiver)
  | target (value : Expr .map) : Expr (.ref .quiver)
  | vertices (value : Expr .map) : Expr .vertices
  | substitution (value : Expr .map) : Expr .substitution
  | imageArrow (value : Expr .imageError) : Expr .usize
  | imageSource (value : Expr .imageError) : Expr .pathError
  | okField {a e} (value : Expr (.result a e)) : Expr a
  | errField {a e} (value : Expr (.result a e)) : Expr e
  | continueField (value : Expr .flow) : Expr .unit
  | breakField (value : Expr .flow) : Expr (.result .infallible .mapError)
  | bool (value : Bool) : Expr .bool
  | wrongQuiv : Expr .mapKind
  | mapError (value : Expr .mapKind) : Expr .mapError
  | imagePath (arrow : Expr .usize) (error : Expr .pathError) : Expr .mapError
  | makeMap (source target : Expr (.ref .quiver)) (vertices : Expr .vertices)
      (substitution : Expr .substitution) : Expr .map
  | ok {a e} (value : Expr a) : Expr (.result a e)
  | err {a e} (error : Expr e) : Expr (.result a e)

def evalExpr (store : Store Ref) : Expr t → Option (Denote Ref t)
  | .local t n => get store t n
  | @Expr.borrow t value => evalExpr (t := t) store value
  | @Expr.deref t value => evalExpr (t := .ref t) store value
  | .raw value => evalExpr (t := .quiver) store value
  | .source value => (evalExpr store value).map MapRecord.source
  | .target value => (evalExpr store value).map MapRecord.target
  | .vertices value => (evalExpr store value).map MapRecord.vertices
  | .substitution value => (evalExpr store value).map MapRecord.substitution
  | .imageArrow value => (evalExpr store value).map potentia.word_substitution.ImageError.arrow
  | .imageSource value => (evalExpr store value).map potentia.word_substitution.ImageError.source
  | .okField value => do
    match ← evalExpr store value with
    | .Ok result => some result
    | .Err _ => none
  | .errField value => do
    match ← evalExpr store value with
    | .Ok _ => none
    | .Err error => some error
  | .continueField value => do
    match ← evalExpr store value with
    | .inl result => some result
    | .inr _ => none
  | .breakField value => do
    match ← evalExpr store value with
    | .inl _ => none
    | .inr error => some error
  | .bool value => some value
  | .wrongQuiv => some .WrongQuiv
  | .mapError value => (evalExpr store value).map potentia.path_mapping.PathMapError.Map
  | .imagePath arrow error => do
    let a ← evalExpr store arrow
    let e ← evalExpr store error
    some (.ImagePath a e)
  | .makeMap source target vertices substitution => do
    let s ← evalExpr store source
    let t ← evalExpr store target
    let v ← evalExpr store vertices
    let w ← evalExpr store substitution
    some ⟨s, t, v, w⟩
  | .ok value => (evalExpr store value).map Aeneas.Std.core.result.Result.Ok
  | .err value => (evalExpr store value).map Aeneas.Std.core.result.Result.Err

inductive Call : Ty → Type where
  | ptrEq (first next : Expr .raw) : Call .bool
  | subThen (first next : Expr (.ref .substitution)) : Call (.result .substitution .imageError)
  | composeVertices (first next : Expr (.ref .vertices)) : Call .vertices
  | validateVertices (vertices : Expr (.ref .vertices)) : Call (.result .unit .mapError)
  | validateImages (source target : Expr (.ref .quiver))
      (vertices : Expr (.ref .vertices)) (substitution : Expr (.ref .substitution)) :
      Call (.result .unit .mapError)
  | branch (value : Expr (.result .unit .mapError)) : Call .flow
  | residual (value : Expr (.result .infallible .mapError)) : Call (.result .map .mapError)
  | new (source target : Expr (.ref .quiver)) (vertices : Expr .vertices)
      (substitution : Expr .substitution) : Call (.result .map .mapError)
  | checked (first next : Expr (.ref .map)) (same : Expr .bool) : Call (.result .map .mapError)

inductive Annotation where
  | live (slot : Nat)
  | dead (slot : Nat)
  | fakeRead (t : Ty) (value : Expr t)
  | unwindResume

inductive Stmt where
  | annotation (id : Nat) (value : Annotation)
  | assign (id slot : Nat) (t : Ty) (value : Expr t)
  | call (id slot : Nat) (t : Ty) (value : Call t) (unwind : List (Nat × Annotation))
  | ifBool (id : Nat) (value : Expr .bool) (yes no : List Stmt)
  | matchResult (id : Nat) (a e : Ty) (value : Expr (.result a e)) (ok err : List Stmt)
  | matchFlow (id : Nat) (value : Expr .flow) (cont stop : List Stmt)
  | ret (id : Nat)

structure Program where
  constructor : List Stmt
  wrapper : List Stmt
  helper : List Stmt

structure Event (Ref : Type) where
  statement : Nat
  function : Nat
  arguments : List (Dynamic Ref)

inductive Outcome (Ref : Type) (α : Type) where
  | returned (value : α) (events : List (Event Ref))
  | failed (error : Aeneas.Std.Error)
  | diverged
  | rejected

def Outcome.bind (value : Outcome Ref α) (next : α → Outcome Ref β) : Outcome Ref β :=
  match value with
  | .returned a earlier =>
    match next a with
    | .returned b suffix => .returned b (earlier ++ suffix)
    | .failed e => .failed e
    | .diverged => .diverged
    | .rejected => .rejected
  | .failed e => .failed e
  | .diverged => .diverged
  | .rejected => .rejected

-- Calls observe a framed input snapshot. This is not a native frame theorem.
structure Oracle (Ref : Type) where
  ptrEq : Ref → Ref → Aeneas.Std.Result Bool
  subThen : Substitution → Substitution →
    Aeneas.Std.Result (RResult Substitution potentia.word_substitution.ImageError)
  composeVertices : Vertices → Vertices → Aeneas.Std.Result Vertices
  validateVertices : Vertices → Aeneas.Std.Result (RResult Unit potentia.path_mapping.PathMapError)
  validateImages : Ref → Ref → Vertices → Substitution →
    Aeneas.Std.Result (RResult Unit potentia.path_mapping.PathMapError)

def lifted (value : Aeneas.Std.Result α) : Outcome Ref α :=
  match value with
  | .ok a => .returned a []
  | .fail e => .failed e
  | .div => .diverged

def args (store : Store Ref) : Call t → Option (List (Dynamic Ref))
  | .ptrEq first next => do
    let f ← evalExpr store first
    let n ← evalExpr store next
    some [⟨.raw, f⟩, ⟨.raw, n⟩]
  | .subThen first next => do
    let f ← evalExpr store first
    let n ← evalExpr store next
    some [⟨.ref .substitution, f⟩, ⟨.ref .substitution, n⟩]
  | .composeVertices first next => do
    let f ← evalExpr store first
    let n ← evalExpr store next
    some [⟨.ref .vertices, f⟩, ⟨.ref .vertices, n⟩]
  | .validateVertices vertices => do
    let v ← evalExpr store vertices
    some [⟨.ref .vertices, v⟩]
  | .validateImages source target vertices substitution => do
    let s ← evalExpr store source
    let t ← evalExpr store target
    let v ← evalExpr store vertices
    let w ← evalExpr store substitution
    some [⟨.ref .quiver, s⟩, ⟨.ref .quiver, t⟩,
      ⟨.ref .vertices, v⟩, ⟨.ref .substitution, w⟩]
  | .branch value => do
    let v ← evalExpr store value
    some [⟨.result .unit .mapError, v⟩]
  | .residual value => do
    let v ← evalExpr store value
    some [⟨.result .infallible .mapError, v⟩]
  | .new source target vertices substitution => do
    let s ← evalExpr store source
    let t ← evalExpr store target
    let v ← evalExpr store vertices
    let w ← evalExpr store substitution
    some [⟨.ref .quiver, s⟩, ⟨.ref .quiver, t⟩, ⟨.vertices, v⟩, ⟨.substitution, w⟩]
  | .checked first next same => do
    let f ← evalExpr store first
    let n ← evalExpr store next
    let b ← evalExpr store same
    some [⟨.ref .map, f⟩, ⟨.ref .map, n⟩, ⟨.bool, b⟩]

def functionId : Call t → Nat
  | .ptrEq .. => 29
  | .subThen .. => 5
  | .composeVertices .. => 153
  | .validateVertices .. => 25
  | .validateImages .. => 26
  | .branch .. => 18
  | .residual .. => 19
  | .new .. => 7
  | .checked .. => 30

def entry (arguments : List (Dynamic Ref)) : Store Ref :=
  fun slot => if slot = 0 then none else arguments[slot - 1]?

inductive Control (Ref : Type) where
  | next (store : Store Ref)
  | done (value : RResult (MapRecord Ref) potentia.path_mapping.PathMapError)

mutual
def runBlock (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (body : List Stmt) (store : Store Ref) : Outcome Ref (Control Ref) :=
  match fuel with
  | 0 => .rejected
  | fuel + 1 =>
    match body with
    | [] => .returned (.next store) []
    | .annotation _ _ :: rest => runBlock fuel program oracle rest store
    | .assign _ slot t value :: rest =>
      match evalExpr store value with
      | none => .rejected
      | some value => runBlock fuel program oracle rest (put store slot t value)
    | .call id slot t value _ :: rest =>
      match args store value with
      | none => .rejected
      | some arguments =>
        (Outcome.returned () [⟨id, functionId value, arguments⟩]).bind fun _ =>
          (runCall fuel program oracle store value).bind fun result =>
            runBlock fuel program oracle rest (put store slot t result.2)
    | .ifBool _ value yes no :: rest =>
      match evalExpr store value with
      | none => .rejected
      | some b =>
        (runBlock fuel program oracle (match (show Bool from b) with | true => yes | false => no) store).bind fun control =>
          match control with
          | .done value => .returned (.done value) []
          | .next store => runBlock fuel program oracle rest store
    | .matchResult _ _ _ value yes no :: rest =>
      match evalExpr store value with
      | none => .rejected
      | some r =>
        (runBlock fuel program oracle (match r with | .Ok _ => yes | .Err _ => no) store).bind fun control =>
          match control with
          | .done value => .returned (.done value) []
          | .next store => runBlock fuel program oracle rest store
    | .matchFlow _ value yes no :: rest =>
      match evalExpr store value with
      | none => .rejected
      | some r =>
        (runBlock fuel program oracle (match r with | .inl _ => yes | .inr _ => no) store).bind fun control =>
          match control with
          | .done value => .returned (.done value) []
          | .next store => runBlock fuel program oracle rest store
    | .ret _ :: _ =>
      match get store (.result .map .mapError) 0 with
      | none => .rejected
      | some value => .returned (.done value) []
def runCall (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (store : Store Ref) (call : Call t) : Outcome Ref (Call t × Denote Ref t) :=
  match fuel with
  | 0 => .rejected
  | fuel + 1 =>
    let wrap (value : Outcome Ref (Denote Ref t)) := value.bind fun value => .returned (call, value) []
    wrap <| match call with
    | .ptrEq first next =>
      match evalExpr store first, evalExpr store next with
      | some f, some n => lifted (oracle.ptrEq f n)
      | _, _ => .rejected
    | .subThen first next =>
      match evalExpr store first, evalExpr store next with
      | some f, some n => lifted (oracle.subThen f n)
      | _, _ => .rejected
    | .composeVertices first next =>
      match evalExpr store first, evalExpr store next with
      | some f, some n => lifted (oracle.composeVertices f n)
      | _, _ => .rejected
    | .validateVertices value =>
      match evalExpr store value with
      | some v => lifted (oracle.validateVertices v)
      | _ => .rejected
    | .validateImages source target vertices substitution =>
      match evalExpr store source, evalExpr store target, evalExpr store vertices, evalExpr store substitution with
      | some s, some t, some v, some w => lifted (oracle.validateImages s t v w)
      | _, _, _, _ => .rejected
    | .branch value =>
      match evalExpr store value with
      | some (.Ok _) => .returned (.inl ()) []
      | some (.Err e) => .returned (.inr (.Err e)) []
      | none => .rejected
    | .residual value =>
      match evalExpr store value with
      | some (.Ok empty) => Empty.elim empty
      | some (.Err e) => .returned (.Err e) []
      | none => .rejected
    | .new .. | .checked .. =>
      match args store call with
      | none => .rejected
      | some arguments =>
        let body := match call with | .new .. => program.constructor | _ => program.helper
        (runBlock fuel program oracle body (entry arguments)).bind fun control =>
          match control with
          | .done value => .returned value []
          | .next _ => .rejected
end

def execute (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (function : Nat) (arguments : List (Dynamic Ref)) :
    Outcome Ref (RResult (MapRecord Ref) potentia.path_mapping.PathMapError) :=
  let body := if function = 7 then some program.constructor
    else if function = 9 then some program.wrapper
    else if function = 30 then some program.helper else none
  match body with
  | none => .rejected
  | some body =>
    (runBlock fuel program oracle body (entry arguments)).bind fun control =>
      match control with
      | .done value => .returned value []
      | .next _ => .rejected

def Exec (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (function : Nat) (arguments : List (Dynamic Ref))
    (outcome : Outcome Ref (RResult (MapRecord Ref) potentia.path_mapping.PathMapError)) : Prop :=
  execute fuel program oracle function arguments = outcome

def Outcome.eraseEvents (value : Outcome Ref α) : Outcome Ref α :=
  match value with
  | .returned value _ => .returned value []
  | .failed e => .failed e
  | .diverged => .diverged
  | .rejected => .rejected

structure Pending (Ref : Type) where
  sort : Ty
  statement : Nat
  destination : Nat
  operation : Call sort
  arguments : List (Dynamic Ref)
  store : Store Ref
  rest : List Stmt
  unwind : List (Nat × Annotation)

-- This prefix interpreter stops at the first call and rejects control flow.
def nextCall (body : List Stmt) (store : Store Ref) : Option (Pending Ref) :=
  match body with
  | [] => none
  | .annotation _ _ :: rest => nextCall rest store
  | .assign _ slot t value :: rest => do
    let value ← evalExpr store value
    nextCall rest (put store slot t value)
  | .call id slot t operation unwind :: rest => do
    let values ← args store operation
    some ⟨t, id, slot, operation, values, store, rest, unwind⟩
  | _ => none

def Pending.event (pending : Pending Ref) : Event Ref :=
  ⟨pending.statement, functionId pending.operation, pending.arguments⟩

def resumeBool (pending : Pending Ref) (value : Bool) : Option (Pending Ref) :=
  if pending.sort = .bool then
    nextCall pending.rest (put pending.store pending.destination .bool value)
  else none

def resumeMap (program : Program) (oracle : Oracle Ref) (pending : Pending Ref)
    (value : RResult (MapRecord Ref) potentia.path_mapping.PathMapError) : Outcome Ref (Control Ref) :=
  if pending.sort = .result .map .mapError then
    runBlock 32 program oracle pending.rest
      (put pending.store pending.destination (.result .map .mapError) value)
  else .rejected

end Potentia.OwnerContact

/-- info: 'Potentia.OwnerContact.Vertices' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Vertices

/-- info: 'Potentia.OwnerContact.Substitution' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Substitution

/-- info: 'Potentia.OwnerContact.MapRecord' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.MapRecord

/-- info: 'Potentia.OwnerContact.Ty' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Ty

/-- info: 'Potentia.OwnerContact.RResult' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.RResult

/-- info: 'Potentia.OwnerContact.Denote' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Denote

/-- info: 'Potentia.OwnerContact.Dynamic' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Dynamic

/-- info: 'Potentia.OwnerContact.Store' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Store

/-- info: 'Potentia.OwnerContact.put' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.put

/-- info: 'Potentia.OwnerContact.get' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.get

/-- info: 'Potentia.OwnerContact.Expr' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Expr

/-- info: 'Potentia.OwnerContact.evalExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.evalExpr

/-- info: 'Potentia.OwnerContact.Call' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Call

/-- info: 'Potentia.OwnerContact.Annotation' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Annotation

/-- info: 'Potentia.OwnerContact.Stmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Stmt

/-- info: 'Potentia.OwnerContact.Program' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Program

/-- info: 'Potentia.OwnerContact.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Event

/-- info: 'Potentia.OwnerContact.Outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Outcome

/-- info: 'Potentia.OwnerContact.Outcome.bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Outcome.bind

/-- info: 'Potentia.OwnerContact.Oracle' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Oracle

/-- info: 'Potentia.OwnerContact.lifted' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.lifted

/-- info: 'Potentia.OwnerContact.args' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.args

/-- info: 'Potentia.OwnerContact.functionId' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.functionId

/-- info: 'Potentia.OwnerContact.entry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.entry

/-- info: 'Potentia.OwnerContact.Control' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Control

/-- info: 'Potentia.OwnerContact.runBlock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.runBlock

/-- info: 'Potentia.OwnerContact.runCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.runCall

/-- info: 'Potentia.OwnerContact.execute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.execute

/-- info: 'Potentia.OwnerContact.Exec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Exec

/-- info: 'Potentia.OwnerContact.Outcome.eraseEvents' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Outcome.eraseEvents

/-- info: 'Potentia.OwnerContact.Pending' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Pending

/-- info: 'Potentia.OwnerContact.nextCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.nextCall

/-- info: 'Potentia.OwnerContact.Pending.event' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.Pending.event

/-- info: 'Potentia.OwnerContact.resumeBool' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.resumeBool

/-- info: 'Potentia.OwnerContact.resumeMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.resumeMap

/-- info: 'Potentia.OwnerContact.instDecidableEqTy' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.instDecidableEqTy
