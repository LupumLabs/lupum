import Minerva.Affect.DependentCode.ScheduledOccurrences

/-! Finite reusable source schemas and first-order coordinate routing. -/

namespace Minerva.Affect.DependentCode.SharedSource

variable {width : Nat}

structure Ordinal where
  descriptor : Tri
  child : Nat
  deriving DecidableEq, Repr

structure Seed where
  root : Tri
  ordinal : Ordinal
  deriving DecidableEq, Repr

def initialContext : Context := [⟨.ordinal, .root⟩]

inductive Decl where
  | ordinalRoot
  | bitsAt (ordinalLevel : Nat)
  deriving DecidableEq, Repr

def Decl.family : Decl → Family
  | .ordinalRoot => .ordinal
  | .bitsAt _ => .bits

def Decl.origin : Decl → Expr
  | .ordinalRoot => .root
  | .bitsAt level => .pack .ordinal .root (.field level)

def Decl.field (declaration : Decl) : FieldDecl :=
  ⟨declaration.family, declaration.origin⟩

inductive Term where
  | ordinalZero
  | ordinalLast
  | ordinalField (level : Nat)
  | bitsFill (ordinalLevel : Nat) (bit : Bool)
  | bitsPattern (ordinalLevel : Nat) (head rest : Bool)
  deriving DecidableEq, Repr

def Term.expression : Term → Expr
  | .ordinalZero => .ordinalZero .root
  | .ordinalLast => .ordinalLast .root
  | .ordinalField level => .field level
  | .bitsFill level bit => .bitsFill (.pack .ordinal .root (.field level)) (.bit bit)
  | .bitsPattern level head rest =>
      .bitsPattern (.pack .ordinal .root (.field level)) (.bit head) (.bit rest)

inductive Node where
  | empty
  | emit (release slot : Nat)
  | choice (left right : Nat)
  | gate (release child : Nat)
  | captured (entries : List Nat)
  deriving DecidableEq, Repr

structure Capture where
  release : Nat
  child : Nat
  deriving DecidableEq, Repr

structure Level where
  declaration : Decl
  emissions : List Term
  nodes : List Node
  captures : List Capture
  base : Nat
  deriving DecidableEq, Repr

inductive Menu where
  | original
  | headAssoc
  | swapCapturedPair
  deriving DecidableEq, Repr

inductive SiteTag where
  | left
  | right
  | gate
  | capture (index : Nat)
  | emit
  deriving DecidableEq, Repr

structure SiteKey where
  plan : Nat
  word : List SiteTag
  deriving DecidableEq, Repr

structure SiteCase where
  key : SiteKey
  next : Nat
  deriving DecidableEq, Repr

inductive RouteKind where
  | closed (next : Nat)
  | select (priorCall : Nat) (cases : List SiteCase) (otherwise : Nat)
  deriving DecidableEq, Repr

structure Route where
  ownerCall : Nat
  kind : RouteKind
  deriving DecidableEq, Repr

inductive PlanKind where
  | done
  | call (menu : Menu) (routes : List Nat)
  deriving DecidableEq, Repr

structure Plan where
  level : Nat
  kind : PlanKind
  deriving DecidableEq, Repr

structure Source where
  scope : Nat
  seed : Seed
  levels : List Level
  plans : List Plan
  routes : List Route
  rootPlan : Nat
  deriving DecidableEq, Repr

def Source.contextAt (source : Source) (level : Nat) : Context :=
  initialContext ++ ((source.levels.take level).map fun entry => entry.declaration.field)

def Route.eval (route : Route) (history : List SiteKey) : Nat :=
  match route.kind with
  | .closed next => next
  | .select prior cases otherwise =>
      match history[prior]? with
      | none => otherwise
      | some key =>
          match cases.find? (fun arm => decide (arm.key = key)) with
          | none => otherwise
          | some arm => arm.next

/-- A derived rendering retains emission slots while erasing to existing code. -/
inductive Shape (width : Nat) where
  | empty
  | emit (release : Nat) (slot : Fin width)
  | choice (left right : Shape width)
  | gate (release : Nat) (child : Shape width)
  | captured (children : List (Nat × Shape width))

def Shape.code (terms : List Term) : Shape terms.length → Scheduled.Code
  | .empty => .empty
  | .emit release slot => .emit release (terms.get slot).expression
  | .choice left right => .choice (left.code terms) (right.code terms)
  | .gate release child => .gate release (child.code terms)
  | .captured children =>
      .joinCaptured (children.map fun child => (child.1, child.2.code terms))
termination_by shape => sizeOf shape
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have outer : sizeOf child < sizeOf children := List.sizeOf_lt_of_mem (by assumption)
      have inner : sizeOf child.2 < sizeOf child := by cases child; simp; omega
      omega

def Shape.reassociate : Shape width → Shape width
  | .choice (.choice first second) third => .choice first (.choice second third)
  | shape => shape

def Shape.swapPair : Shape width → Shape width
  | .captured [first, second] => .captured [second, first]
  | shape => shape

def Shape.present (shape : Shape width) : Menu → Shape width
  | .original => shape
  | .headAssoc => shape.reassociate
  | .swapCapturedPair => shape.swapPair

def Shape.parse (shape : Shape width) (word : List SiteTag) : Option (Fin width) :=
  match shape, word with
  | .emit _ slot, [.emit] => some slot
  | .choice first _, .left :: rest => first.parse rest
  | .choice _ second, .right :: rest => second.parse rest
  | .gate _ child, .gate :: rest => child.parse rest
  | .captured children, .capture index :: rest =>
      match children[index]? with
      | none => none
      | some child => child.2.parse rest
  | _, _ => none
termination_by word.length

def Level.unfold (level : Level) : Nat → Nat → Shape level.emissions.length
  | 0, _ => .empty
  | fuel + 1, index =>
      match level.nodes[index]? with
      | none => .empty
      | some .empty => .empty
      | some (.emit release slot) =>
          if bound : slot < level.emissions.length then .emit release ⟨slot, bound⟩ else .empty
      | some (.choice first second) =>
          .choice (level.unfold fuel first) (level.unfold fuel second)
      | some (.gate release child) => .gate release (level.unfold fuel child)
      | some (.captured entries) =>
          .captured (entries.map fun index =>
            match level.captures[index]? with
            | none => (0, .empty)
            | some child => (child.release, level.unfold fuel child.child))

def Level.shape (level : Level) : Shape level.emissions.length :=
  level.unfold level.nodes.length level.base

def Level.actualShape (level : Level) (menu : Menu) : Shape level.emissions.length :=
  level.shape.present menu

def Level.baseCode (level : Level) : Scheduled.Code := level.shape.code level.emissions

def Level.actualCode (level : Level) (menu : Menu) : Scheduled.Code :=
  (level.actualShape menu).code level.emissions

def Source.planAt (source : Source) (expected index : Nat) : Prop :=
  ∃ plan, source.plans[index]? = some plan ∧ plan.level = expected

def Node.cells : Node → Nat
  | .captured entries => 1 + entries.length
  | _ => 1

def Level.cells (level : Level) : Nat :=
  1 + level.emissions.length + (level.nodes.map Node.cells).sum + level.captures.length

def Route.cells (route : Route) : Nat :=
  match route.kind with
  | .closed _ => 1
  | .select _ cases _ => 1 + (cases.map fun arm => 1 + arm.key.word.length).sum

def Plan.cells (plan : Plan) : Nat :=
  match plan.kind with
  | .done => 1
  | .call _ routes => 1 + routes.length

def Source.cells (source : Source) : Nat :=
  1 + (source.levels.map Level.cells).sum + (source.plans.map Plan.cells).sum +
    (source.routes.map Route.cells).sum

end Minerva.Affect.DependentCode.SharedSource

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Ordinal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Ordinal

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Seed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Seed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.initialContext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.initialContext

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Decl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Decl

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Decl.family' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Decl.family

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Decl.origin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Decl.origin

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Decl.field' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Decl.field

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Term' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Term

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Term.expression' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Term.expression

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Node' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Node

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Capture' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Capture

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Menu' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Menu

/-- info: 'Minerva.Affect.DependentCode.SharedSource.SiteTag' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.SiteTag

/-- info: 'Minerva.Affect.DependentCode.SharedSource.SiteKey' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.SiteKey

/-- info: 'Minerva.Affect.DependentCode.SharedSource.SiteCase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.SiteCase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.RouteKind' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.RouteKind

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Route' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Route

/-- info: 'Minerva.Affect.DependentCode.SharedSource.PlanKind' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PlanKind

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Plan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Plan

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.contextAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.contextAt

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Route.eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Route.eval

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.code

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.reassociate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.reassociate

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.swapPair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.swapPair

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.present' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.present

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.parse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.parse

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.unfold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.unfold

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.shape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.actualShape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.actualShape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.baseCode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.baseCode

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.actualCode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.actualCode

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.planAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.planAt

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Node.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Node.cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Route.cells' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Route.cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Plan.cells' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Plan.cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.cells
