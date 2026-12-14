module

public import Lean

public section

open Lean

namespace AxiomPolicyFixtures.FreshProvider

private structure DiscoveryState where
  seen : NameSet := {}
  importedTerminals : NameSet := {}

private abbrev DiscoveryM := ReaderT Environment (StateM DiscoveryState)

private def runDiscovery (env : Environment) (action : DiscoveryM α) : α :=
  action.run env |>.run' {}

private partial def discover (name : Name) : DiscoveryM Unit := do
  let state ← get
  if state.seen.contains name then
    return
  modify fun state => { state with seen := state.seen.insert name }
  let env ← read
  let discoverExpr (expr : Expr) : DiscoveryM Unit :=
    expr.getUsedConstants.forM discover
  match env.checked.get.find? name with
  | some (.axiomInfo value) =>
      if (env.getModuleIdxFor? name).isSome then
        modify fun state =>
          { state with importedTerminals := state.importedTerminals.insert name }
      else
        discoverExpr value.type
  | some (.defnInfo value) =>
      discoverExpr value.type *> discoverExpr value.value
  | some (.thmInfo value) =>
      discoverExpr value.type *> discoverExpr value.value
  | some (.opaqueInfo value) =>
      discoverExpr value.type *> discoverExpr value.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo value) => discoverExpr value.type
  | some (.recInfo value) => discoverExpr value.type
  | some (.inductInfo value) =>
      discoverExpr value.type *> value.ctors.forM discover
  | none => pure ()

private def importedTerminals (env : Environment) (target : Name) : NameSet :=
  runDiscovery env do
    discover target
    return (← get).importedTerminals

private structure CollectState where
  seen : NameMap (Array Name) := {}
  axioms : NameSet := {}

private abbrev CollectM := ReaderT Environment (StateM CollectState)

private def runCollect (env : Environment) (action : CollectM α) : α :=
  action.run env |>.run' {}

private def insertArray (set : NameSet) (names : Array Name) : NameSet :=
  names.foldl (init := set) fun set name => set.insert name

private partial def collect
    (imported : NameMap (Array Name))
    (name : Name) : CollectM Unit := do
  if let some axioms := imported.find? name then
    modify fun state =>
      { state with
        axioms := insertArray state.axioms axioms
        seen := state.seen.insert name axioms }
    return
  let state ← get
  if let some axioms := state.seen.find? name then
    modify fun state => { state with axioms := insertArray state.axioms axioms }
    return
  let savedAxioms := state.axioms
  modify fun state =>
    { state with axioms := {}, seen := state.seen.insert name #[] }
  let env ← read
  let collectExpr (expr : Expr) : CollectM Unit :=
    expr.getUsedConstants.forM (collect imported)
  match env.checked.get.find? name with
  | some (.axiomInfo value) =>
      modify fun state => { state with axioms := state.axioms.insert name }
      collectExpr value.type
  | some (.defnInfo value) =>
      collectExpr value.type *> collectExpr value.value
  | some (.thmInfo value) =>
      collectExpr value.type *> collectExpr value.value
  | some (.opaqueInfo value) =>
      collectExpr value.type *> collectExpr value.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo value) => collectExpr value.type
  | some (.recInfo value) => collectExpr value.type
  | some (.inductInfo value) =>
      collectExpr value.type *> value.ctors.forM (collect imported)
  | none => pure ()
  let collected := (← get).axioms
  let result := collected.toArray.qsort Name.lt
  modify fun state =>
    { state with
      seen := state.seen.insert name result
      axioms := insertArray savedAxioms result }

private def collectWithImported
    (env : Environment)
    (imported : NameMap (Array Name))
    (target : Name) : Array Name :=
  runCollect env do
    collect imported target
    let some axioms := (← get).seen.find? target
      | panic! s!"axiom provider did not visit '{target}'"
    return axioms

/--
Recompute a declaration's transitive axioms without sharing recursion state
between targets. Imported declarations represented only as axioms reuse Lean's
serialized closure because their checked bodies are unavailable.
-/
def collectAxioms [Monad m] [MonadEnv m] (target : Name) : m (Array Name) := do
  let env ← getEnv
  let terminals := importedTerminals env target
  let imported ← terminals.toArray.foldlM (init := {}) fun closures name => do
    let axioms ← Lean.collectAxioms name
    return closures.insert name axioms
  return collectWithImported env imported target

end AxiomPolicyFixtures.FreshProvider
