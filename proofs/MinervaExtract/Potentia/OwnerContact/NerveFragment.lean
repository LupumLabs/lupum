import Std

/-! Finite normal-edge origins for the selected nerve wrapper and its two
accessors. This checks forwarding, not native values, loans or cleanup execution. -/
namespace Potentia.OwnerContact.NerveFragment

inductive Ty where
  | map | nerve | path | quiver | raw | bool | result
  | ref (pointee : Ty)
  deriving DecidableEq

inductive Field where
  | mapSource | mapTarget | nervePath | pathQuiv
  deriving DecidableEq

inductive Origin where
  | argument (slot : Nat)
  | field (field : Field) (base : Origin)
  | literal (value : Bool)
  | comparison (statement : Nat) (left right : Origin)
  | helperResult (statement : Nat) (receiver nerve guard : Origin)
  deriving DecidableEq

abbrev Dynamic := Ty × Origin
abbrev Store := Nat → Option Dynamic

def put (store : Store) (slot : Nat) (t : Ty) (origin : Origin) : Store :=
  fun n => if n = slot then some (t, origin) else store n

def clear (store : Store) (slot : Nat) : Store :=
  fun n => if n = slot then none else store n

def get (store : Store) (t : Ty) (slot : Nat) : Option Origin := do
  let value ← store slot
  if value.1 = t then some value.2 else none

inductive Expr : Ty → Type where
  | local (t : Ty) (slot : Nat) : Expr t
  | borrow {t} (value : Expr t) : Expr (.ref t)
  | deref {t} (value : Expr (.ref t)) : Expr t
  | raw (value : Expr .quiver) : Expr .raw
  | mapSource (value : Expr .map) : Expr (.ref .quiver)
  | mapTarget (value : Expr .map) : Expr (.ref .quiver)
  | nervePath (value : Expr .nerve) : Expr .path
  | pathQuiv (value : Expr .path) : Expr (.ref .quiver)
  | bool (value : Bool) : Expr .bool

def evalExpr (store : Store) : Expr t → Option Origin
  | .local t slot => get store t slot
  | .borrow value => evalExpr store value
  | .deref value => evalExpr store value
  | .raw value => evalExpr store value
  | .mapSource value => (evalExpr store value).map (.field .mapSource)
  | .mapTarget value => (evalExpr store value).map (.field .mapTarget)
  | .nervePath value => (evalExpr store value).map (.field .nervePath)
  | .pathQuiv value => (evalExpr store value).map (.field .pathQuiv)
  | .bool value => some (.literal value)

inductive Arg (t : Ty) where
  | copy (value : Expr t)
  | move (slot : Nat)

/-- Moves consume only local slots in this admitted fragment. -/
def evalArg (store : Store) : Arg t → Option (Origin × Store)
  | .copy value => do
    let origin ← evalExpr store value
    some (origin, store)
  | .move slot => do
    let origin ← get store t slot
    some (origin, clear store slot)

inductive BasicStmt where
  | live (id slot : Nat)
  | dead (id slot : Nat)
  | assign (id slot : Nat) (t : Ty) (value : Expr t)
  | ret (id : Nat)

def stepBasic (store : Store) : BasicStmt → Option Store
  | .live _ slot | .dead _ slot => some (clear store slot)
  | .assign _ slot t value => do
    let origin ← evalExpr store value
    some (put store slot t origin)
  | .ret _ => none

/-- An accessor must end in its sole Return and produce the declared result. -/
def runBasic (output : Ty) : List BasicStmt → Store → Option Origin
  | [.ret _], store => get store output 0
  | .ret _ :: _, _ => none
  | statement :: rest, store => do
    let next ← stepBasic store statement
    runBasic output rest next
  | [], _ => none

inductive Callee where
  | nervePath | pathQuiv | ptrEq | checked
  deriving DecidableEq

inductive Call : Ty → Type where
  | nervePath (nerve : Arg (.ref .nerve)) : Call (.ref .path)
  | pathQuiv (path : Arg (.ref .path)) : Call (.ref .quiver)
  | ptrEq (left right : Arg .raw) : Call .bool
  | checked (receiver : Arg (.ref .map)) (nerve : Arg (.ref .nerve))
      (guard : Arg .bool) : Call .result

inductive UnwindStmt where
  | dead (id slot : Nat)
  | resume (id : Nat)

inductive Stmt where
  | basic (value : BasicStmt)
  | call (id slot : Nat) (t : Ty) (value : Call t) (unwind : List UnwindStmt)

structure Program where
  wrapper : List Stmt
  nervePath : List BasicStmt
  pathQuiv : List BasicStmt

structure Event where
  statement : Nat
  callee : Callee
  arguments : List Origin
  deriving DecidableEq

structure Observation where
  returned : Origin
  events : List Event
  deriving DecidableEq

def accessorEntry (t : Ty) (origin : Origin) : Store :=
  put (fun _ => none) 1 t origin

/-- Accessor origins come from their selected bodies, not supplied return rows. -/
def runCall (program : Program) (store : Store) (id : Nat) :
    Call t → Option (Origin × Store × Event)
  | .nervePath nerve => do
    let (n, next) ← evalArg store nerve
    let output ← runBasic (.ref .path) program.nervePath (accessorEntry (.ref .nerve) n)
    some (output, next, ⟨id, .nervePath, [n]⟩)
  | .pathQuiv path => do
    let (p, next) ← evalArg store path
    let output ← runBasic (.ref .quiver) program.pathQuiv (accessorEntry (.ref .path) p)
    some (output, next, ⟨id, .pathQuiv, [p]⟩)
  | .ptrEq left right => do
    let (l, next) ← evalArg store left
    let (r, final) ← evalArg next right
    some (.comparison id l r, final, ⟨id, .ptrEq, [l, r]⟩)
  | .checked receiver nerve guard => do
    let (m, next) ← evalArg store receiver
    let (n, next) ← evalArg next nerve
    let (g, final) ← evalArg next guard
    some (.helperResult id m n g, final, ⟨id, .checked, [m, n, g]⟩)

/-- Opaque comparison and helper calls retain symbolic whole-result origins. -/
def runWrapper (program : Program) : List Stmt → Store → Option Observation
  | [.basic (.ret _)], store => do
    let output ← get store .result 0
    some ⟨output, []⟩
  | .basic (.ret _) :: _, _ => none
  | .basic statement :: rest, store => do
    let next ← stepBasic store statement
    runWrapper program rest next
  | .call id slot t value _ :: rest, store => do
    let (origin, next, event) ← runCall program store id value
    let suffix ← runWrapper program rest (put next slot t origin)
    some ⟨suffix.returned, event :: suffix.events⟩
  | [], _ => none

def wrapperEntry : Store :=
  put (put (fun _ => none) 1 (.ref .map) (.argument 1))
    2 (.ref .nerve) (.argument 2)

def observe (program : Program) : Option Observation :=
  runWrapper program program.wrapper wrapperEntry

structure Frontier where
  pathCall : Nat
  quivCall : Nat
  comparisonCall : Nat
  helperCall : Nat

def sourceOrigin : Origin := .field .mapSource (.argument 1)
def pathOrigin : Origin := .field .nervePath (.argument 2)
def carrierOrigin : Origin := .field .pathQuiv pathOrigin
def guardOrigin (frontier : Frontier) : Origin :=
  .comparison frontier.comparisonCall sourceOrigin carrierOrigin

def expected (frontier : Frontier) : Observation :=
  ⟨.helperResult frontier.helperCall (.argument 1) (.argument 2) (guardOrigin frontier),
    [⟨frontier.pathCall, .nervePath, [.argument 2]⟩,
     ⟨frontier.quivCall, .pathQuiv, [pathOrigin]⟩,
     ⟨frontier.comparisonCall, .ptrEq, [sourceOrigin, carrierOrigin]⟩,
     ⟨frontier.helperCall, .checked, [.argument 1, .argument 2, guardOrigin frontier]⟩]⟩

def Contact (program : Program) (frontier : Frontier) : Prop :=
  observe program = some (expected frontier)

instance instDecidableContact (program : Program) (frontier : Frontier) :
    Decidable (Contact program frontier) :=
  inferInstanceAs (Decidable (observe program = some (expected frontier)))

def check (program : Program) (frontier : Frontier) : Bool :=
  decide (Contact program frontier)

theorem check_iff (program : Program) (frontier : Frontier) :
    check program frontier = true ↔ Contact program frontier := by
  simp [check]

theorem contact_events (program : Program) (frontier : Frontier)
    (contact : Contact program frontier) :
    (observe program).map Observation.events = some (expected frontier).events := by
  rw [contact]
  rfl

theorem contact_return (program : Program) (frontier : Frontier)
    (contact : Contact program frontier) :
    (observe program).map Observation.returned =
      some (.helperResult frontier.helperCall (.argument 1) (.argument 2) (guardOrigin frontier)) := by
  rw [contact]
  rfl

theorem moved_unavailable (store : Store) (t : Ty) (slot : Nat) (origin : Origin)
    (present : get store t slot = some origin) :
    (evalArg store (Arg.move (t := t) slot)).map (fun result => get result.2 t slot) =
      some none := by
  simp only [evalArg, present]
  simp [get, clear]

theorem no_return_refused (output : Ty) (store : Store) :
    runBasic output [] store = none := by
  rfl

theorem trailing_statement_refused (output : Ty) (store : Store) (id : Nat)
    (statement : BasicStmt) (rest : List BasicStmt) :
    runBasic output (.ret id :: statement :: rest) store = none := by
  rfl

end Potentia.OwnerContact.NerveFragment

/-- info: 'Potentia.OwnerContact.NerveFragment.Ty' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Ty

/-- info: 'Potentia.OwnerContact.NerveFragment.Field' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Field

/-- info: 'Potentia.OwnerContact.NerveFragment.Origin' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Origin

/-- info: 'Potentia.OwnerContact.NerveFragment.Dynamic' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Dynamic

/-- info: 'Potentia.OwnerContact.NerveFragment.Store' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Store

/-- info: 'Potentia.OwnerContact.NerveFragment.put' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.put

/-- info: 'Potentia.OwnerContact.NerveFragment.clear' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.clear

/-- info: 'Potentia.OwnerContact.NerveFragment.get' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.get

/-- info: 'Potentia.OwnerContact.NerveFragment.Expr' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Expr

/-- info: 'Potentia.OwnerContact.NerveFragment.evalExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.evalExpr

/-- info: 'Potentia.OwnerContact.NerveFragment.Arg' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Arg

/-- info: 'Potentia.OwnerContact.NerveFragment.evalArg' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.evalArg

/-- info: 'Potentia.OwnerContact.NerveFragment.BasicStmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.BasicStmt

/-- info: 'Potentia.OwnerContact.NerveFragment.stepBasic' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.stepBasic

/-- info: 'Potentia.OwnerContact.NerveFragment.runBasic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.runBasic

/-- info: 'Potentia.OwnerContact.NerveFragment.Callee' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Callee

/-- info: 'Potentia.OwnerContact.NerveFragment.Call' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Call

/-- info: 'Potentia.OwnerContact.NerveFragment.UnwindStmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.UnwindStmt

/-- info: 'Potentia.OwnerContact.NerveFragment.Stmt' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Stmt

/-- info: 'Potentia.OwnerContact.NerveFragment.Program' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Program

/-- info: 'Potentia.OwnerContact.NerveFragment.Event' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Event

/-- info: 'Potentia.OwnerContact.NerveFragment.Observation' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Observation

/-- info: 'Potentia.OwnerContact.NerveFragment.accessorEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.accessorEntry

/-- info: 'Potentia.OwnerContact.NerveFragment.runCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.runCall

/-- info: 'Potentia.OwnerContact.NerveFragment.runWrapper' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.runWrapper

/-- info: 'Potentia.OwnerContact.NerveFragment.wrapperEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.wrapperEntry

/-- info: 'Potentia.OwnerContact.NerveFragment.observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.observe

/-- info: 'Potentia.OwnerContact.NerveFragment.Frontier' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Frontier

/-- info: 'Potentia.OwnerContact.NerveFragment.sourceOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.sourceOrigin

/-- info: 'Potentia.OwnerContact.NerveFragment.pathOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.pathOrigin

/-- info: 'Potentia.OwnerContact.NerveFragment.carrierOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.carrierOrigin

/-- info: 'Potentia.OwnerContact.NerveFragment.guardOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.guardOrigin

/-- info: 'Potentia.OwnerContact.NerveFragment.expected' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.expected

/-- info: 'Potentia.OwnerContact.NerveFragment.Contact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.Contact

/-- info: 'Potentia.OwnerContact.NerveFragment.instDecidableContact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.instDecidableContact

/-- info: 'Potentia.OwnerContact.NerveFragment.check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.check

/-- info: 'Potentia.OwnerContact.NerveFragment.check_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.check_iff

/-- info: 'Potentia.OwnerContact.NerveFragment.contact_events' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.contact_events

/-- info: 'Potentia.OwnerContact.NerveFragment.contact_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.contact_return

/-- info: 'Potentia.OwnerContact.NerveFragment.moved_unavailable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.moved_unavailable

/-- info: 'Potentia.OwnerContact.NerveFragment.no_return_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.no_return_refused

/-- info: 'Potentia.OwnerContact.NerveFragment.trailing_statement_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.trailing_statement_refused

/-- info: 'Potentia.OwnerContact.NerveFragment.instDecidableEqTy' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.instDecidableEqTy

/-- info: 'Potentia.OwnerContact.NerveFragment.instDecidableEqField' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.instDecidableEqField

/-- info: 'Potentia.OwnerContact.NerveFragment.instDecidableEqOrigin' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.instDecidableEqOrigin

/-- info: 'Potentia.OwnerContact.NerveFragment.instDecidableEqCallee' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.instDecidableEqCallee

/-- info: 'Potentia.OwnerContact.NerveFragment.instDecidableEqEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.instDecidableEqEvent

/-- info: 'Potentia.OwnerContact.NerveFragment.instDecidableEqObservation' does not depend on any axioms -/
#guard_msgs in
#print axioms Potentia.OwnerContact.NerveFragment.instDecidableEqObservation
