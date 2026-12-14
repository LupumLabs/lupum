import Minerva.Verification.Belle.Layout
import Minerva.Verification.Belle.Source

/-! Successful production lowering into a valid existing prefix. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result WP
open belle_named_formula
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

theorem bind_success {α β : Type} (step : Result α) (next : α → Result β) (returned : β)
    (success : Bind.bind step next = ok returned) :
    ∃ value, step = ok value ∧ next value = ok returned := by
  cases step with
  | ok value => exact ⟨value, rfl, success⟩
  | fail error => cases success
  | div => cases success

theorem compiler_spend_returned (before after : belle.interpretation.Compiler)
    (returned : belle.interpretation.Compiler.spend before = ok (.Ok (), after)) :
    after.written = before.written ∧ after.budget.remaining.val + 1 = before.budget.remaining.val := by
  by_cases exhausted : before.budget.remaining = 0#usize
  · simp [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend, exhausted] at returned
  · have charged : 1 ≤ before.budget.remaining.val := by scalar_tac
    obtain ⟨rest, run, value, _⟩ := spec_imp_exists
      (Usize.sub_spec (x := before.budget.remaining) (y := 1#usize) charged)
    simp only [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
      exhausted, ite_false, run, bind_tc_ok] at returned
    have equal := (Prod.mk.inj (Result.ok.inj returned)).2
    subst after
    exact ⟨rfl, by scalar_tac⟩

theorem compiler_emit_exact (before : belle.interpretation.Compiler)
    (storage : Slice intuit.formula.Node) (node : intuit.formula.Node)
    (capacity : before.written.val < storage.val.length) :
    ∃ next, next.val = before.written.val + 1 ∧
      belle.interpretation.Compiler.emit before storage node =
        ok (before.written, { before with written := next }, storage.setAtNat before.written.val node) := by
  obtain ⟨next, run, value⟩ := spec_imp_exists
    (Usize.add_spec (x := before.written) (y := 1#usize) (by
      have := Slice.length_ineq storage
      scalar_tac))
  refine ⟨next, by simpa using value, ?_⟩
  simp only [belle.interpretation.Compiler.emit, Intuit.slice_update storage before.written node capacity,
    run, bind_tc_ok]

structure Emitted (atoms : Nat) (before after : Slice intuit.formula.Node)
    (initial final : belle.interpretation.Compiler) (root : Usize) (node : intuit.formula.Node)
    (previous : PrefixValid atoms before initial.written.val)
    (legal : Intuit.Formula.NodeValid atoms initial.written.val node) : Prop where
  rootEqual : root = initial.written
  written : final.written.val = initial.written.val + 1
  rootBound : root.val < final.written.val
  valid : PrefixValid atoms after final.written.val
  outside : Outside before after initial.written.val final.written.val
  semantic : meaning valid ⟨root.val, rootBound⟩ =
    (Intuit.Formula.instruction node legal).formula (meaning previous)
  budget : final.budget = initial.budget
  stored : after.val[initial.written.val]? = some node

theorem compiler_emit_returned {atoms : Nat} (initial final : belle.interpretation.Compiler)
    (before after : Slice intuit.formula.Node) (root : Usize) (node : intuit.formula.Node)
    (previous : PrefixValid atoms before initial.written.val)
    (legal : Intuit.Formula.NodeValid atoms initial.written.val node)
    (capacity : initial.written.val < before.val.length)
    (returned : belle.interpretation.Compiler.emit initial before node = ok (root, final, after)) :
    Emitted atoms before after initial final root node previous legal := by
  obtain ⟨next, nextValue, run⟩ := compiler_emit_exact initial before node capacity
  have equal := Result.ok.inj (run.symm.trans returned)
  have rootEq := (Prod.mk.inj equal).1
  have stateEq := (Prod.mk.inj ((Prod.mk.inj equal).2)).1
  have storageEq := (Prod.mk.inj ((Prod.mk.inj equal).2)).2
  subst root final after
  have valid := prefix_valid_update before previous node legal capacity
  have validNext : PrefixValid atoms (before.setAtNat initial.written.val node) next.val := by
    simpa only [nextValue] using valid
  refine ⟨rfl, nextValue, by simp [nextValue], validNext, ?_, ?_, rfl, ?_⟩
  · simpa only [nextValue] using outside_update before initial.written.val node
  · exact (meaning_congr valid validNext nextValue.symm (Fin.last initial.written.val)
      ⟨initial.written.val, by simp [nextValue]⟩ rfl).symm.trans
      (meaning_update_last before previous node legal capacity)
  · simp [Slice.setAtNat, capacity]

structure Lowered (atoms : Nat) (before after : Slice intuit.formula.Node)
    (initial final : belle.interpretation.Compiler) (root : Usize) (nodeCount work : Nat)
    (target : Minerva.Issy.Formula (Fin atoms)) : Prop where
  written : final.written.val = initial.written.val + nodeCount
  lastRoot : root.val + 1 = final.written.val
  rootBound : root.val < final.written.val
  valid : PrefixValid atoms after final.written.val
  outside : Outside before after initial.written.val final.written.val
  semantic : meaning valid ⟨root.val, rootBound⟩ = Minerva.Integration.IssyIntuit.embed target
  charged : final.budget.remaining.val + work = initial.budget.remaining.val
  layout : Postorder after initial.written.val target final.written.val

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.bind_success' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.bind_success
/-- info: 'Minerva.Verification.Belle.NamedFormula.compiler_spend_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.compiler_spend_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.compiler_emit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.compiler_emit_exact
/-- info: 'Minerva.Verification.Belle.NamedFormula.compiler_emit_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.compiler_emit_returned
