import Lean

set_option autoImplicit false

/-!
Inventory the guard-only feedback leaf with Lean's top-level parser. Read its
declared import without loading it. The pinned toolchain supplies the entire
grammar of this leaf, including ordinary comments and command quotations.
-/

open Lean Lean.Parser

private def failAt {α : Type} (ctx : InputContext) (stx : Syntax) (message : String) : IO α := do
  let p := ctx.fileMap.toPosition (stx.getPos?.getD 0)
  throw <| IO.userError s!"{ctx.fileName}:{p.line}:{p.column + 1}: {message}"

private def checkParse (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    for msg in messages.toList do
      IO.eprintln (← msg.toString)
    throw <| IO.userError "could not parse feedback guard leaf"

private def canonicalName (s : String) : Bool :=
  (s.splitOn ".").all fun part =>
    !part.isEmpty && part.toList.all (fun c => c.isAlphanum || c == '_')

private def footprint (decl text : String) : Option String := do
  let words := (text.split Char.isWhitespace).filter (!·.isEmpty) |>.toList
  let flat := " ".toSlice.intercalate words
  let msg := (← flat.dropPrefix? "info: ").toString
  if msg == s!"'{decl}' does not depend on any axioms" then return msg
  let axioms ← msg.dropPrefix? s!"'{decl}' depends on axioms: ["
  let axioms ← axioms.dropSuffix? "]"
  guard ((axioms.toString.splitOn ", ").all canonicalName)
  return msg

private def guardRow (ctx : InputContext) (stx : Syntax) : IO String := do
  let `(command| $doc:docComment #guard_msgs in #print axioms $target:ident) := stx
    | failAt ctx stx "expected a documented top-level #guard_msgs in #print axioms with default options"
  let decl := target.getId.toString
  unless canonicalName decl do
    failAt ctx stx "expected a canonical printed declaration name"
  -- The default Markdown docComment atom contains the body and closing delimiter.
  let .atom _ body := doc.raw[1]
    | failAt ctx stx "invalid documentation on feedback guard"
  let some body := body.dropSuffix? "-/"
    | failAt ctx stx "unterminated feedback guard documentation"
  let some message := footprint decl body.toString
    | failAt ctx stx s!"expected a single axiom message about '{decl}'"
  return s!"{decl}\t{message}"

private def audit (env : Environment) (path : String) : IO Unit := do
  let ctx := mkInputContext (← IO.FS.readFile path) path
  let (header, start, messages) ← parseHeader ctx
  checkParse messages
  let `(Module.header| import $owner:ident) := header
    | failAt ctx header "expected the single feedback proof import"
  unless owner.getId == `Minerva.Verification.Vave.SequenceFeedback do
    failAt ctx header "unexpected feedback proof import"
  let mut state := start
  let mut rows := #[]
  repeat
    let (cmd, next, messages) := parseCommand ctx { env, options := {} } state {}
    checkParse messages
    if cmd.isOfKind ``Command.eoi then break
    rows := rows.push (← guardRow ctx cmd)
    state := next
  for row in rows do IO.println row

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: lean --run tests/feedback-guards.lean GUARD_LEAF"
  searchPathRef.set (← getBuiltinSearchPath (← findSysroot))
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  audit env path
