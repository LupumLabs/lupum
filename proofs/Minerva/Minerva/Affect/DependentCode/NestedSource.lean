import Minerva.Affect.DependentCode.ScheduledSource

/-! Finite lexical calls extend their continuation's context with one whole packet.
The spine is syntax; dependent origins and captured values remain expressions.
These logical calls do not assert additional native producer executions. -/

namespace Minerva.Affect.DependentCode.Nested

inductive Code where
  | done
  | call (family : Family) (origin : Expr) (producer : Scheduled.Code) (continuation : Code)

def Code.depth : Code → Nat
  | .done => 0
  | .call _ _ _ continuation => continuation.depth + 1

/-- Every declaration is retained, in lexical call order. -/
def Code.finalContext (ctx : Context) : Code → Context
  | .done => ctx
  | .call family origin _ continuation => continuation.finalContext (ctx ++ [⟨family, origin⟩])

/-- A call derives its extended context from its admitted origin before forming the body. -/
inductive Formed : Context → Code → Type where
  | done {ctx : Context} : Formed ctx .done
  | call {ctx : Context} {family : Family} {origin : Expr}
      {producer : Scheduled.Code} {continuation : Code}
      (originTyping : Has ctx origin (.read family.domain))
      (source : Scheduled.Formed ctx family origin producer)
      (body : Formed (ctx ++ [⟨family, origin⟩]) continuation) :
      Formed ctx (.call family origin producer continuation)

structure Program (ctx : Context) where
  raw : Code
  context : CtxOK ctx
  formed : Formed ctx raw

/-- Prefix formation, including the final context, is derived from constructors. -/
def Formed.finalContext {ctx : Context} {code : Code} (formed : Formed ctx code)
    (contextFormed : CtxOK ctx) : CtxOK (code.finalContext ctx) :=
  match formed with
  | .done => contextFormed
  | .call origin _ body => body.finalContext (.append contextFormed origin)

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Code' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.depth' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.depth

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.finalContext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.finalContext

/-- info: 'Minerva.Affect.DependentCode.Nested.Formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Formed

/-- info: 'Minerva.Affect.DependentCode.Nested.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Program

/-- info: 'Minerva.Affect.DependentCode.Nested.Formed.finalContext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Formed.finalContext
