import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionChecker
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Eval

/-!
# Kernel checkpoints for deletion certificate replay

The elaborator quotes proposed intermediate stacks. Proofs of the individual
transitions use kernel reflexivity and are composed in trace order.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

private theorem checked_cons {names : Nat} (targetAt : Nat → Option Nat) (radix : Nat)
    (weight : Fin names → ZMod 6) (before after : List ReplayState)
    (encoded : Nat) (rest : Trace)
    (step : replayChunk targetAt radix weight before encoded = some after)
    (tail : rest.foldlM (replayChunk targetAt radix weight) after = some []) :
    (encoded :: rest).foldlM (replayChunk targetAt radix weight) before = some [] := by
  simpa [List.foldlM_cons, step] using tail

private theorem check_quoted {names : Nat} (targetAt : Nat → Option Nat) (radix : Nat)
    (weight : Fin names → ZMod 6) (actual quoted : Trace)
    (same : actual = quoted)
    (proof : quoted.foldlM (replayChunk targetAt radix weight) (replayStart weight) = some []) :
    check targetAt radix weight actual = true := by
  subst actual
  exact check_of_finished_replay proof

open Lean Elab Tactic Meta in
private def quoteStates (states : List ReplayState) : Expr :=
  let stateType := mkConst ``ReplayState
  states.foldr (fun state suffix =>
    let node := mkApp2 (mkConst ``ReplayState.mk) (toExpr state.picked) (toExpr state.board)
    mkApp3 (mkConst ``List.cons [Level.zero]) stateType node suffix)
    (mkApp (mkConst ``List.nil [Level.zero]) stateType)

-- Compute tentative checkpoints to quote as literals. The kernel checks every
-- adjacent pair by reflexivity before the equalities are composed.
open Lean Elab Tactic Meta in
elab "checked_deletion_replay" : tactic => unsafe do
  closeMainGoalUsing `checked_deletion_replay fun goal _ => do
    let_expr Eq _ lhs _ := goal | throwError "expected equality for certificate replay"
    let_expr check names targetAt radix weight trace := lhs
      | throwError "expected a call to the certificate checker"
    let chunks ← evalExpr Trace (mkConst ``Trace) trace
    let stepCall := mkAppN (mkConst ``replayChunk) #[names, targetAt, radix, weight]
    let replayStep ← evalExpr (List ReplayState → Nat → Option (List ReplayState))
      (← inferType stepCall) stepCall
    let initial := mkApp2 (mkConst ``replayStart) names weight
    let stateType := mkApp (mkConst ``List [Level.zero]) (mkConst ``ReplayState)
    let initialState ← evalExpr (List ReplayState) stateType initial
    let someState := mkApp (mkConst ``Option.some [Level.zero]) stateType
    let mut states := initialState
    let mut before := initial
    let mut steps := #[]
    for chunk in chunks do
      let some next := replayStep states chunk
        | throwError "certificate replay rejected a chunk"
      let after := quoteStates next
      let call := mkApp2 stepCall before (toExpr chunk)
      let result := mkApp someState after
      let type ← mkEq call result
      let name ← withOptions (Lean.Elab.async.set · false) do
        mkAuxLemma [] type (← mkEqRefl result)
      steps := steps.push (chunk, before, after, mkConst name)
      before := after
      states := next
    unless states.isEmpty do
      throwError "certificate replay left pending branches"
    let mut suffix := toExpr ([] : Trace)
    let mut proof ← mkEqRefl (mkApp someState (quoteStates []))
    for (chunk, input, output, step) in steps.reverse do
      proof := mkAppN (mkConst ``checked_cons)
        #[names, targetAt, radix, weight, input, output, toExpr chunk, suffix, step, proof]
      suffix := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) (toExpr chunk) suffix
    return mkAppN (mkConst ``check_quoted)
      #[names, targetAt, radix, weight, trace, suffix, ← mkEqRefl suffix, proof]

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion
