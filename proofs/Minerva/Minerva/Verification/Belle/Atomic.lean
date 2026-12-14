import Minerva.Verification.Belle.Compiler
import Minerva.Verification.Belle.Lookup

/-! Atomic lowering derives its positional meaning from the actual lookup result. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result WP
open belle_named_formula
open MinervaOrder.Intuitionistic MinervaOrder.Intuitionistic.Finite

theorem compiler_atom_found (before after : belle.interpretation.Compiler)
    (names : Slice Str) (text : Str) (position : Usize)
    (returned : belle.interpretation.Compiler.atom before names text = ok (.Found position, after)) :
    after.written = before.written ∧ position.val < names.val.length ∧
      names.val[position.val]? = some text ∧
      after.budget.remaining.val + position.val + 1 = before.budget.remaining.val := by
  obtain ⟨result, rest, run, outcome⟩ := atom_position_exact names text 0#usize
    (Slice.len names) before.budget.remaining (by simp) (by simp)
  simp only [belle.interpretation.Compiler.atom, run, bind_tc_ok] at returned
  have equal := Result.ok.inj returned
  have resultEq := (Prod.mk.inj equal).1
  have stateEq := (Prod.mk.inj equal).2
  cases resultEq
  subst after
  obtain ⟨_, bound, same, work⟩ := outcome.2
  exact ⟨rfl, by simpa using bound, same, by simpa [Nat.add_assoc] using work⟩

theorem error_bind_no_success {E T U : Type} (producer : Result E) (rest : E → U)
    (root : T) (returned : U) :
    (do let error ← producer; ok (core.result.Result.Err error, rest error)) ≠
      ok ((core.result.Result.Ok root : core.result.Result T E), returned) := by
  cases producer <;> simp

theorem atom_lower_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (text : String) (nodes depth : Usize) (names : Slice Str)
    (position : Fin names.val.length) (before after : Slice intuit.formula.Node)
    (initial final : belle.interpretation.Compiler) (root : Usize) (role : belle.interpretation.Role)
    (unique : names.val.Nodup) (admitted : Admitted (.mk (.Atom text) nodes depth))
    (fidelity : primitives.deref text = ok names.val[position.val])
    (previous : PrefixValid names.val.length before initial.written.val)
    (capacity : initial.written.val + nodes.val ≤ before.val.length)
    (returned : belle.formula.Formula.lower (.mk (.Atom text) nodes depth) names before initial role =
      ok (.Ok root, after, final)) :
    Lowered names.val.length before after initial final root nodes.val (position.val + 2) (.atom position) := by
  have nodeCount := admitted_atom_nodes text nodes depth admitted
  rw [belle.formula.Formula.lower] at returned
  obtain ⟨⟨status, started⟩, spentRun, rest⟩ := bind_success _ _ _ returned
  cases status with
  | Err error => exact False.elim (error_bind_no_success _ _ _ _ rest)
  | Ok token =>
    cases token
    have spent := compiler_spend_returned initial started spentRun
    simp only [belle.formula.Formula.node, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,
      fidelity, bind_tc_ok] at rest
    obtain ⟨⟨lookup, found⟩, foundRun, finished⟩ := bind_success _ _ _ rest
    cases lookup with
    | Unknown => exact False.elim (error_bind_no_success _ _ _ _ finished)
    | Refused => exact False.elim (error_bind_no_success _ _ _ _ finished)
    | Found actualPosition =>
      obtain ⟨sameWritten, atomBound, sameName, atomWork⟩ :=
        compiler_atom_found started found names names.val[position.val] actualPosition foundRun
      have sameEntry : names.val[actualPosition.val] = names.val[position.val] := by
        rw [List.getElem?_eq_getElem atomBound] at sameName
        exact Option.some.inj sameName
      have positional := vocabulary_position_unique names unique ⟨actualPosition.val, atomBound⟩ position sameEntry
      have positionValue : actualPosition.val = position.val := congrArg Fin.val positional
      have initialWritten : found.written = initial.written := sameWritten.trans spent.1
      have foundPrevious : PrefixValid names.val.length before found.written.val := by
        simpa only [initialWritten] using previous
      have legal : Intuit.Formula.NodeValid names.val.length found.written.val (.Atom actualPosition) := atomBound
      have emitCapacity : found.written.val < before.val.length := by
        rw [initialWritten]
        rw [nodeCount] at capacity
        have counted : initial.written.val + 1 ≤ before.val.length := by simpa using capacity
        omega
      obtain ⟨⟨emittedRoot, emittedCompiler, emittedStorage⟩, emitRun, finalReturn⟩ :=
        bind_success _ _ _ finished
      have equal := Result.ok.inj finalReturn
      have rootEq := core.result.Result.Ok.inj (Prod.mk.inj equal).1
      have storageEq := (Prod.mk.inj ((Prod.mk.inj equal).2)).1
      have compilerEq := (Prod.mk.inj ((Prod.mk.inj equal).2)).2
      subst emittedRoot emittedStorage emittedCompiler
      have emitted := compiler_emit_returned found final before after root (.Atom actualPosition)
        foundPrevious legal emitCapacity emitRun
      refine ⟨?_, ?_, emitted.rootBound, emitted.valid, ?_, ?_, ?_, ?_⟩
      · rw [emitted.written, initialWritten, nodeCount]
        simp
      · rw [emitted.rootEqual, emitted.written]
      · simpa only [initialWritten] using emitted.outside
      · simpa only [Intuit.Formula.instruction, Instruction.formula,
          Minerva.Integration.IssyIntuit.embed, positional] using emitted.semantic
      · rw [emitted.budget]
        omega
      · have layout : Postorder after found.written.val (.atom position) (found.written.val + 1) :=
          .atom actualPosition positionValue emitted.stored
        simpa only [initialWritten, emitted.written] using layout

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.error_bind_no_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.error_bind_no_success
/-- info: 'Minerva.Verification.Belle.NamedFormula.compiler_atom_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.compiler_atom_found
/-- info: 'Minerva.Verification.Belle.NamedFormula.atom_lower_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.atom_lower_returned
