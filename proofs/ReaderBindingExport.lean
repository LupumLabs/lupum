/- Operational export of the pinned Lean declaration environment.
   Binder labels and expression metadata are ignored; indices and references
   preserve binding. This executable is not a kernel reification theorem. -/
import Lean

open Lean

private def nameParts : Name → List String
  | .anonymous => []
  | .str parent text => nameParts parent ++ ["s" ++ text]
  | .num parent index => nameParts parent ++ ["n" ++ toString index]

private def nameJson (name : Name) : Json := toJson (nameParts name)

private structure Encoding where
  atoms : Array Json := #[]
  remaining : Nat

private abbrev Encoder := StateT Encoding (Except String)

private def emit (tag : String) (value : Json) : Encoder Unit := do
  let state ← get
  if state.remaining == 0 then throw "declaration atom budget exhausted"
  set ({
    atoms := state.atoms.push (Json.arr #[toJson tag, value])
    remaining := state.remaining - 1
  } : Encoding)

private def value (text : String) : Encoder Unit := emit "value" (toJson text)
private def number (n : Nat) : Encoder Unit := value (toString n)
private def flag (b : Bool) : Encoder Unit := value (if b then "true" else "false")
private def reference (name : Name) : Encoder Unit := emit "reference" (nameJson name)

private def names (items : List Name) : Encoder Unit := do
  number items.length
  items.forM reference

private def level (params : List Name) : Nat → Level → Encoder Unit
  | 0, _ => throw "universe depth budget exhausted"
  | fuel + 1, u =>
    match u with
    | .zero => value "level.zero"
    | .succ a => do value "level.succ"; level params fuel a
    | .max a b => do value "level.max"; level params fuel a; level params fuel b
    | .imax a b => do value "level.imax"; level params fuel a; level params fuel b
    | .param name => do
      let some position := params.idxOf? name
        | throw "unbound universe parameter"
      value "level.param"
      number position
    | .mvar _ => throw "unresolved universe metavariable"

private def binder (info : BinderInfo) : Encoder Unit := value (reprStr info)

private def expression (params : List Name) : Nat → Expr → Encoder Unit
  | 0, _ => throw "expression depth budget exhausted"
  | fuel + 1, e =>
    match e with
    | .bvar index => do value "bvar"; number index
    | .fvar _ => throw "free variable in declaration"
    | .mvar _ => throw "expression metavariable in declaration"
    | .sort u => do value "sort"; level params fuel u
    | .const name levels => do
      value "const"; reference name; number levels.length
      levels.forM (level params fuel)
    | .app f a => do value "app"; expression params fuel f; expression params fuel a
    | .lam _ domain body info => do
      value "lam"; binder info; expression params fuel domain; expression params fuel body
    | .forallE _ domain body info => do
      value "forall"; binder info; expression params fuel domain; expression params fuel body
    | .letE _ type assigned body nondependent => do
      value "let"; flag nondependent; expression params fuel type
      expression params fuel assigned; expression params fuel body
    | .lit (.natVal n) => do value "nat"; number n
    | .lit (.strVal text) => do value "string"; value text
    | .mdata _ body => expression params fuel body
    | .proj typeName index body => do
      value "proj"; reference typeName; number index; expression params fuel body

private def declaration (info : ConstantInfo) : Encoder Unit := do
  let params := info.levelParams
  let expr := expression params 1024
  number params.length
  expr info.type
  match info with
  | .defnInfo v =>
    value "definition"
    value (reprStr v.safety)
    match v.hints with
    | .opaque => value "opaque"
    | .abbrev => value "abbrev"
    | .regular height => do value "regular"; number height.toNat
    names v.all
    expr v.value
  | .thmInfo v => do value "theorem"; names v.all; expr v.value
  | .opaqueInfo v => do value "opaque"; flag v.isUnsafe; names v.all; expr v.value
  | .inductInfo v => do
    value "inductive"; number v.numParams; number v.numIndices
    names v.all; names v.ctors; number v.numNested
    flag v.isRec; flag v.isUnsafe; flag v.isReflexive
  | .ctorInfo v => do
    value "constructor"; reference v.induct; number v.cidx
    number v.numParams; number v.numFields; flag v.isUnsafe
  | .recInfo v => do
    value "recursor"; names v.all; number v.numParams; number v.numIndices
    number v.numMotives; number v.numMinors; flag v.k; flag v.isUnsafe
    number v.rules.length
    v.rules.forM fun rule => do reference rule.ctor; number rule.nfields; expr rule.rhs
  | .axiomInfo _ => throw "axiom in selected module"
  | .quotInfo _ => throw "quotient primitive in selected module"

def main (args : List String) : IO Unit := do
  let (root, modules, role) ← match args with
    | ["raw"] => pure (`Reader.Funs, #[`Reader.Types, `Reader.Funs], "raw")
    | ["baseline"] => pure (`ReaderComposition.BeforeFuns,
        #[`ReaderComposition.BeforeTypes, `ReaderComposition.BeforeFuns], "baseline")
    | _ => throw (IO.userError "usage: ReaderBindingExport.lean raw|baseline")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} 0
  let mut selected := #[]
  let mut counts := #[0, 0]
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name
      | throw (IO.userError "ownerless declaration in imported environment")
    let some owner := env.header.moduleNames[index.toNat]?
      | throw (IO.userError "invalid declaration owner")
    if let some position := modules.toList.idxOf? owner then
      counts := counts.modify position (· + 1)
      selected := selected.push (name, info, position)
  if counts != #[325, 34] then
    throw (IO.userError "Reader module declaration census differs from the pin")
  selected := selected.qsort (fun a b => a.1.toString < b.1.toString)
  if selected.isEmpty || selected.size > 1024 then
    throw (IO.userError "invalid selected declaration count")
  let mut remaining := 1000000
  let mut records := #[]
  for (name, info, owner) in selected do
    let encode := do value ("module." ++ toString owner); declaration info
    let (_, encoded) ← IO.ofExcept (encode.run { remaining })
    remaining := encoded.remaining
    records := records.push (Json.mkObj [("name", nameJson name), ("atoms", toJson encoded.atoms)])
  let result := Json.mkObj [("schema", toJson (1 : Nat)), ("role", toJson role),
    ("declarations", toJson records)]
  let text := result.compress
  if text.utf8ByteSize > 8 * 1024 * 1024 then
    throw (IO.userError "declaration export exceeds byte budget")
  IO.println text
