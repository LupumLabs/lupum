open Lean Elab Command

/-!
Transitive axioms recomputed from checked bodies with fresh recursion state
per target. Lean 4.31's own provider shares a memo table across a cyclic
family and can under-count an imported member; this one reads every
available body instead, and falls back to Lean's serialized closure only for
an imported declaration whose body is not available.
-/

namespace MerciProbe

private structure DiscoveryState where
  seen : NameSet := {}
  importedTerminals : NameSet := {}

private abbrev DiscoveryM := ReaderT Environment (StateM DiscoveryState)

private partial def discover (decl : Name) : DiscoveryM Unit := do
  if (← get).seen.contains decl then
    return
  modify fun state => { state with seen := state.seen.insert decl }
  let env ← read
  let walk (expr : Expr) : DiscoveryM Unit := expr.getUsedConstants.forM discover
  match env.checked.get.find? decl with
  | some (.axiomInfo value) =>
      if (env.getModuleIdxFor? decl).isSome then
        modify fun state => { state with importedTerminals := state.importedTerminals.insert decl }
      else
        walk value.type
  | some (.defnInfo value) => walk value.type *> walk value.value
  | some (.thmInfo value) => walk value.type *> walk value.value
  | some (.opaqueInfo value) => walk value.type *> walk value.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo value) => walk value.type
  | some (.recInfo value) => walk value.type
  | some (.inductInfo value) => walk value.type *> value.ctors.forM discover
  | none => pure ()

private structure CollectState where
  seen : NameMap (Array Name) := {}
  axioms : NameSet := {}

private abbrev CollectM := ReaderT Environment (StateM CollectState)

private def insertAll (into : NameSet) (decls : Array Name) : NameSet :=
  decls.foldl (init := into) fun acc decl => acc.insert decl

private partial def collect (imported : NameMap (Array Name)) (decl : Name) : CollectM Unit := do
  if let some axioms := imported.find? decl then
    modify fun state =>
      { state with axioms := insertAll state.axioms axioms, seen := state.seen.insert decl axioms }
    return
  if let some axioms := (← get).seen.find? decl then
    modify fun state => { state with axioms := insertAll state.axioms axioms }
    return
  let saved := (← get).axioms
  modify fun state => { state with axioms := {}, seen := state.seen.insert decl #[] }
  let env ← read
  let walk (expr : Expr) : CollectM Unit := expr.getUsedConstants.forM (collect imported)
  match env.checked.get.find? decl with
  | some (.axiomInfo value) =>
      modify fun state => { state with axioms := state.axioms.insert decl }
      walk value.type
  | some (.defnInfo value) => walk value.type *> walk value.value
  | some (.thmInfo value) => walk value.type *> walk value.value
  | some (.opaqueInfo value) => walk value.type *> walk value.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo value) => walk value.type
  | some (.recInfo value) => walk value.type
  | some (.inductInfo value) => walk value.type *> value.ctors.forM (collect imported)
  | none => pure ()
  let result := (← get).axioms.toArray.qsort Name.lt
  modify fun state =>
    { state with seen := state.seen.insert decl result, axioms := insertAll saved result }

def axiomsOf (target : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let terminals := ((discover target).run env |>.run {}).2.importedTerminals
  let imported ← terminals.toArray.foldlM (init := ({} : NameMap (Array Name))) fun acc decl => do
    return acc.insert decl (← Lean.collectAxioms decl)
  let state := ((collect imported target).run env |>.run {}).2
  let some axioms := state.seen.find? target
    | throwError m!"axiom provider did not visit '{target}'"
  return axioms

def report (target : Name) : CommandElabM Unit := do
  logInfo m!"'{target}' depends on axioms: {(← axiomsOf target).toList}"

/-- Every declaration of the checked modules that depends on `sorryAx`,
whether or not it is named as a theorem and whether or not Lean warned. -/
def sweep (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  for root in roots do
    let some position := env.getModuleIdx? root
      | throwError m!"module '{root}' is not imported"
    for decl in env.header.moduleData[position.toNat]!.constNames do
      if (← axiomsOf decl).contains ``sorryAx then
        logInfo m!"merci-unfinished '{decl}'"

-- Binders avoid `name` and `module`: Aeneas reserves both as tokens.
/-- Constants a declaration names directly: in its statement and, for a
definition, theorem, or opaque, its value. An inductive type also names its
constructors and a constructor its type, so reaching either reaches both. -/
private def usedBy (env : Environment) (decl : Name) : Array Name :=
  let (exprs, extra) : Array Expr × Array Name :=
    match env.checked.get.find? decl with
    | some (.axiomInfo value) => (#[value.type], #[])
    | some (.defnInfo value) => (#[value.type, value.value], #[])
    | some (.thmInfo value) => (#[value.type, value.value], #[])
    | some (.opaqueInfo value) => (#[value.type, value.value], #[])
    | some (.quotInfo value) => (#[value.type], #[])
    | some (.ctorInfo value) => (#[value.type], #[value.induct])
    | some (.recInfo value) => (#[value.type], #[])
    | some (.inductInfo value) => (#[value.type], value.ctors.toArray)
    | none => (#[], #[])
  let start := extra.foldl (init := ({} : NameSet)) fun acc constant => acc.insert constant
  let used := exprs.foldl (init := start) fun acc expr =>
    expr.getUsedConstants.foldl (init := acc) fun acc constant => acc.insert constant
  (used.erase decl).toArray.qsort Name.lt

/-- The declaration graph of the checked modules, one `merci-graph` line per
declaration: a JSON object with its name, its module, the declarations of
the checked modules it uses directly, and the other modules whose
declarations it uses directly. Every list is sorted, so the lines depend only
on the environment. -/
def graph (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut owner : NameMap Name := {}
  for root in roots do
    let some position := env.getModuleIdx? root
      | throwError m!"module '{root}' is not imported"
    for decl in env.header.moduleData[position.toNat]!.constNames do
      owner := owner.insert decl root
  let decls := (owner.toList.map (·.1)).toArray.qsort Name.lt
  for decl in decls do
    let used := usedBy env decl
    let uses := used.filter owner.contains
    let modules := used.foldl (init := ({} : NameSet)) fun acc constant =>
      if owner.contains constant then acc
      else match env.getModuleIdxFor? constant with
        | some index => acc.insert env.header.moduleNames[index.toNat]!
        | none => acc
    let json := Json.mkObj [
      ("name", toJson decl),
      ("module", toJson (owner.find? decl).get!),
      ("uses", toJson uses),
      ("reaches", toJson (modules.toArray.qsort Name.lt))]
    logInfo m!"merci-graph {json.compress}"

end MerciProbe
